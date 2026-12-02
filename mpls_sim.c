/*
 * mpls_sim.c - A small MPLS data-plane simulator in C
 * ---------------------------------------------------
 * Topology (each box is a separate process, links are UDP sockets on 127.0.0.1):
 *
 *   SENDER --IP--> R1 (Ingress LER) --MPLS--> R2 (LSR) --MPLS--> R3 (LSR, PHP) --MPLS/IP--> R4 (Egress LER) --IP--> RX
 *
 * What it demonstrates
 *   1. 32-bit MPLS shim header: Label(20) | TC(3) | S(1) | TTL(8)
 *   2. FEC -> label binding at the ingress (FTN table): PUSH
 *   3. Label lookup in the LFIB at transit routers:     SWAP
 *   4. Penultimate Hop Popping (PHP) at R3:              POP
 *   5. Label stack of depth 2 (transport label + VPN label), like an MPLS L3VPN
 *   6. MPLS TTL handling and drop on expiry
 *   7. Drop of traffic that matches no FEC
 *
 * NOTE: Label distribution (LDP/RSVP-TE) is SIMULATED by static tables plus
 *       narration. Everything in the forwarding path is real logic.
 *
 * Build: gcc -Wall -O2 -o mpls_sim mpls_sim.c
 * Run:   ./mpls_sim
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <sys/select.h>
#include <sys/wait.h>

#define MAX_PKT   1500
#define MAX_STACK 4
#define BASE_PORT 6000
#define T_IP      0x00      /* like EtherType 0x0800 */
#define T_MPLS    0x01      /* like EtherType 0x8847 */

enum { SENDER = 0, R1, R2, R3, R4, RX, NODES };
static const char *NAME[NODES] = { "SENDER", "R1-Ingress", "R2-LSR", "R3-LSR(PHP)", "R4-Egress", "RX-Host" };

/* ---------- shim header helpers ---------- */
#define SHIM(label, tc, s, ttl) (((uint32_t)(label) << 12) | ((uint32_t)(tc) << 9) | ((uint32_t)(s) << 8) | (uint32_t)(ttl))
#define SHIM_LABEL(v) ((v) >> 12)
#define SHIM_TTL(v)   ((v) & 0xFF)

/* ---------- packet model ---------- */
typedef struct {
    uint32_t src, dst;
    uint8_t  ttl, proto;
    uint16_t len;
} __attribute__((packed)) wire_ip_t;

typedef struct {
    int      is_mpls;
    int      depth;                 /* number of labels, shim[0] is the TOP of stack */
    uint32_t shim[MAX_STACK];
    uint32_t src, dst;              /* host byte order */
    uint8_t  ttl;
    char     data[256];
    int      dlen;
} pkt_t;

static int ser(const pkt_t *p, uint8_t *buf) {
    int o = 0;
    buf[o++] = p->is_mpls ? T_MPLS : T_IP;
    if (p->is_mpls)
        for (int i = 0; i < p->depth; i++) {
            uint32_t v = p->shim[i] & ~(1u << 8);
            if (i == p->depth - 1) v |= (1u << 8);          /* S bit = bottom of stack */
            uint32_t n = htonl(v);
            memcpy(buf + o, &n, 4); o += 4;
        }
    wire_ip_t w = { htonl(p->src), htonl(p->dst), p->ttl, 0, htons((uint16_t)p->dlen) };
    memcpy(buf + o, &w, sizeof w); o += sizeof w;
    memcpy(buf + o, p->data, p->dlen); o += p->dlen;
    return o;
}

static int deser(const uint8_t *buf, int n, pkt_t *p) {
    memset(p, 0, sizeof *p);
    int o = 0;
    if (n < 1) return -1;
    p->is_mpls = (buf[o++] == T_MPLS);
    if (p->is_mpls) {
        for (;;) {
            if (o + 4 > n || p->depth >= MAX_STACK) return -1;
            uint32_t v; memcpy(&v, buf + o, 4); o += 4;
            v = ntohl(v);
            p->shim[p->depth++] = v;
            if (v & (1u << 8)) break;                        /* S bit found */
        }
    }
    wire_ip_t w;
    if (o + (int)sizeof w > n) return -1;
    memcpy(&w, buf + o, sizeof w); o += sizeof w;
    p->src = ntohl(w.src); p->dst = ntohl(w.dst); p->ttl = w.ttl;
    p->dlen = ntohs(w.len);
    if (p->dlen > (int)sizeof p->data || o + p->dlen > n) return -1;
    memcpy(p->data, buf + o, p->dlen);
    return 0;
}

static uint32_t ip4(const char *s) { struct in_addr a; inet_pton(AF_INET, s, &a); return ntohl(a.s_addr); }
static const char *ipstr(uint32_t h, char *out) { struct in_addr a = { htonl(h) }; inet_ntop(AF_INET, &a, out, 16); return out; }

static void stack_str(const pkt_t *p, char *out) {
    out[0] = 0;
    if (!p->is_mpls) { strcpy(out, "(no labels - plain IP)"); return; }
    for (int i = 0; i < p->depth; i++) {
        char t[48];
        snprintf(t, sizeof t, "[L=%u TTL=%u]%s", SHIM_LABEL(p->shim[i]), SHIM_TTL(p->shim[i]), i == p->depth - 1 ? " <-bottom" : " ");
        strcat(out, t);
    }
}

#define LOG(id, ...) do { printf("  [%-11s] ", NAME[id]); printf(__VA_ARGS__); printf("\n"); fflush(stdout); } while (0)

/* ---------- forwarding tables (what LDP would have built) ---------- */
enum { OP_SWAP, OP_POP };

typedef struct { int node; uint32_t in_label; int op; uint32_t out_label; int next; const char *note; } lfib_t;
typedef struct { int node; uint32_t prefix; int plen; int nlabels; uint32_t labels[MAX_STACK]; int next; const char *note; } ftn_t;

/* LFIB: incoming label -> operation */
static const lfib_t LFIB[] = {
    { R2, 100,  OP_SWAP, 200, R3, "LSP-A transit" },
    { R3, 200,  OP_POP,  0,   R4, "Penultimate Hop Popping (PHP)" },
    { R4, 2001, OP_POP,  0,   RX, "VPN label -> VRF CUSTOMER-A, deliver" },
};

/* FTN: FEC (destination prefix) -> label stack to push (labels[0] = top) */
static const ftn_t FTN[] = {
    { R1, 0x0A020000, 16, 1, { 100 },       R2, "FEC 10.2.0.0/16 -> LSP-A" },
    { R1, 0x0A030000, 16, 2, { 100, 2001 }, R2, "FEC 10.3.0.0/16 -> LSP-A + VPN label (L3VPN)" },
};

static void ldp_narration(void) {
    printf("\n=== Control plane (simulated LDP label distribution) ===\n");
    printf("  R4 -> R3 : FEC 10.0.0.0/8 : implicit-null (PHP requested)  [R3 uses out-label 3 => POP]\n");
    printf("  R3 -> R2 : label mapping for LSP-A  = 200\n");
    printf("  R2 -> R1 : label mapping for LSP-A  = 100\n");
    printf("  R4 (MP-BGP) -> R1 : VPN route 10.3.0.0/16 uses VPN label 2001\n");
    printf("  Result: R1 FTN, R2/R3/R4 LFIB programmed (see tables in source)\n\n");
    printf("=== Data plane ===\n");
}

/* ---------- socket helpers ---------- */
static int socks[NODES];

static void send_to(int from, int to, const pkt_t *p) {
    uint8_t buf[MAX_PKT];
    int n = ser(p, buf);
    struct sockaddr_in a = { 0 };
    a.sin_family = AF_INET; a.sin_port = htons(BASE_PORT + to);
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    sendto(socks[from], buf, n, 0, (struct sockaddr *)&a, sizeof a);
}

/* ---------- router logic ---------- */
static void router(int id) {
    uint8_t buf[MAX_PKT];
    for (;;) {
        fd_set r; FD_ZERO(&r); FD_SET(socks[id], &r);
        struct timeval tv = { 4, 0 };
        if (select(socks[id] + 1, &r, NULL, NULL, &tv) <= 0) break;     /* idle -> exit */
        int n = recv(socks[id], buf, sizeof buf, 0);
        pkt_t p; char s[160], a[16], b[16];
        if (n <= 0 || deser(buf, n, &p) < 0) { LOG(id, "malformed frame, dropped"); continue; }

        /* ---- case 1: unlabeled IP packet ---- */
        if (!p.is_mpls) {
            const ftn_t *f = NULL;
            for (size_t i = 0; i < sizeof FTN / sizeof *FTN; i++) {
                uint32_t mask = FTN[i].plen ? ~0u << (32 - FTN[i].plen) : 0;
                if (FTN[i].node == id && (p.dst & mask) == FTN[i].prefix) { f = &FTN[i]; break; }
            }
            if (f) {                                                    /* INGRESS: classify into FEC and PUSH */
                if (p.ttl <= 1) { LOG(id, "IP TTL expired, dropped"); continue; }
                uint8_t t = p.ttl - 1;
                p.is_mpls = 1; p.depth = f->nlabels;
                for (int i = 0; i < f->nlabels; i++) p.shim[i] = SHIM(f->labels[i], 0, 0, t);
                stack_str(&p, s);
                LOG(id, "IP %s -> %s matches %s", ipstr(p.src, a), ipstr(p.dst, b), f->note);
                LOG(id, "PUSH %d label(s): %s", f->nlabels, s);
                send_to(id, f->next, &p);
            } else if (id == R4) {                                      /* EGRESS: normal IP forwarding after PHP */
                LOG(id, "plain IP arrived (label already popped by R3) -> IP lookup, forward to host");
                p.ttl--; send_to(id, RX, &p);
            } else {
                LOG(id, "No FEC / no route for %s -> DROP", ipstr(p.dst, a));
            }
            continue;
        }

        /* ---- case 2: labeled packet -> LFIB lookup on the TOP label ---- */
        stack_str(&p, s);
        LOG(id, "recv MPLS %s", s);
        uint32_t top = SHIM_LABEL(p.shim[0]); uint8_t ttl = SHIM_TTL(p.shim[0]);
        if (ttl <= 1) { LOG(id, "MPLS TTL expired (a real LSR would send ICMP time-exceeded) -> DROP"); continue; }
        const lfib_t *e = NULL;
        for (size_t i = 0; i < sizeof LFIB / sizeof *LFIB; i++)
            if (LFIB[i].node == id && LFIB[i].in_label == top) { e = &LFIB[i]; break; }
        if (!e) { LOG(id, "label %u not in LFIB -> DROP", top); continue; }

        if (e->op == OP_SWAP) {
            p.shim[0] = SHIM(e->out_label, 0, 0, ttl - 1);
            LOG(id, "LFIB: %u -> SWAP to %u (%s)", top, e->out_label, e->note);
        } else {                                                        /* POP */
            for (int i = 1; i < p.depth; i++) p.shim[i - 1] = p.shim[i];
            p.depth--;
            if (p.depth > 0) p.shim[0] = SHIM(SHIM_LABEL(p.shim[0]), 0, 0, ttl - 1);
            else { p.is_mpls = 0; p.ttl = ttl - 1; }
            stack_str(&p, s);
            LOG(id, "LFIB: %u -> POP (%s)", top, e->note);
            LOG(id, "now: %s", s);
        }
        send_to(id, e->next, &p);
    }
}

static void host_rx(void) {
    uint8_t buf[MAX_PKT];
    for (;;) {
        fd_set r; FD_ZERO(&r); FD_SET(socks[RX], &r);
        struct timeval tv = { 4, 0 };
        if (select(socks[RX] + 1, &r, NULL, NULL, &tv) <= 0) break;
        int n = recv(socks[RX], buf, sizeof buf, 0);
        pkt_t p; char a[16], b[16];
        if (n <= 0 || deser(buf, n, &p) < 0) continue;
        LOG(RX, "DELIVERED %s -> %s  ttl=%u  data=\"%.*s\"%s", ipstr(p.src, a), ipstr(p.dst, b), p.ttl, p.dlen, p.data,
            p.is_mpls ? "  (still labeled?!)" : "");
    }
}

/* ---------- sender (runs in the parent) ---------- */
static void sender(const char *dst, uint8_t ttl, const char *msg, const char *title) {
    pkt_t p = { 0 };
    p.src = ip4("192.168.1.10"); p.dst = ip4(dst); p.ttl = ttl;
    p.dlen = (int)strlen(msg); memcpy(p.data, msg, p.dlen);
    printf("\n--- %s ---\n", title); fflush(stdout);
    send_to(SENDER, R1, &p);
    usleep(500 * 1000);
}

int main(void) {
    setvbuf(stdout, NULL, _IOLBF, 0);

    /* Create + bind every socket BEFORE forking so no packet can be lost at start-up */
    for (int i = 0; i < NODES; i++) {
        socks[i] = socket(AF_INET, SOCK_DGRAM, 0);
        int one = 1; setsockopt(socks[i], SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
        struct sockaddr_in a = { 0 };
        a.sin_family = AF_INET; a.sin_port = htons(BASE_PORT + i);
        a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        if (bind(socks[i], (struct sockaddr *)&a, sizeof a) < 0) { perror("bind (port in use?)"); return 1; }
    }

    ldp_narration();

    for (int id = R1; id <= RX; id++) {
        if (fork() == 0) {
            if (id == RX) host_rx(); else router(id);
            _exit(0);
        }
    }

    sender("10.2.0.5",   64, "Hello over a plain LSP",       "Test 1: plain LSP (label stack depth 1, PHP at R3)");
    sender("10.3.0.9",   64, "Customer-A VPN payload",       "Test 2: L3VPN (label stack depth 2: transport + VPN)");
    sender("10.2.0.7",    3, "I will die in the core",       "Test 3: TTL=3 -> expires inside the MPLS core");
    sender("172.16.0.1", 64, "nobody knows this destination","Test 4: no FEC match at ingress");

    while (wait(NULL) > 0) ;
    printf("\nSimulation finished.\n");
    return 0;
}
