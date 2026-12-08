/* Runs REFERENCE, a function of functions.c, and DECOMPILED on the same arguments, made from
   KINDS, one letter an argument; RETURNS is how many bytes of the result count. */
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef uint64_t (*fn4)(uint64_t, uint64_t, uint64_t, uint64_t);

static uint64_t rng;
static uint64_t next(void) {
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return rng;
}
static int64_t range(int64_t lo, int64_t hi) { return lo + (int64_t)(next() % (uint64_t)(hi - lo + 1)); }

enum { BUF = 512 };

struct frame {
    uint64_t args[4];
    unsigned char *bufs[4];
    int compare[4];
    char last_text[64];
};

static void fill_text(char *p, int digits) {
    int len = (int)range(0, 31);
    for (int i = 0; i < len; i++) {
        if (digits) {
            static const char d[] = "0123456789 -+x";
            p[i] = i < 3 ? d[range(0, 13)] : d[range(0, 9)];
        } else {
            static const char a[] = "abcdeXYZ ;:019zA";
            p[i] = a[range(0, 15)];
        }
    }
    p[len] = 0;
    if (digits && len > 9) p[9] = 0;
}

static void build(struct frame *f, const char *kinds, uint64_t seed) {
    rng = seed * 0x9e3779b97f4a7c15ull + 1;
    for (int k = 0; k < 4; k++) {
        f->args[k] = 0;
        f->bufs[k] = 0;
        f->compare[k] = 0;
    }
    for (int k = 0; kinds[k]; k++) {
        int64_t v = 0;
        unsigned char *b = 0;
        switch (kinds[k]) {
        case 'i': v = range(0, 3) == 0 ? range(-5, 5) : range(-100000, 100000); break;
        case 'I': v = range(0, 2) == 0 ? range(2147483000LL, 2147483647LL) * (range(0, 1) ? 1 : -1) : range(-1000, 1000); break;
        case 'u': v = (uint32_t)next(); if (range(0, 3) == 0) v = range(0, 40); break;
        case 'l': v = range(-1000000000000LL, 1000000000000LL); break;
        case 'L': v = (int64_t)next(); break;
        case 'n': v = range(0, 16); break;
        case 'r': v = range(0, 40); break;
        case 'k': v = range(0, 3); break;
        case 'f': v = range(0, 90); break;
        case 's': v = range(-2, 10); break;
        case 'm': v = range(0, 5) == 0 ? range(-3, 0) : range(1, 2147483647LL); break;
        case 'e': v = range(-2, 1000); break;
        case 'c': { static const char a[] = "abcdeXYZ ;:019zA"; v = a[range(0, 15)]; } break;
        case 'b': v = range(0, 255); break;
        case 'z': v = range(0, 32); break;
        case 'q': v = range(0, 4); break;
        case 'y': v = range(1, 32); break;
        case 'A': case 'S': case 'O': case 'T': case 'X': case 'D': case 'B': case 'P': case 'R': case 'N': case 'W':
            b = calloc(1, BUF);
            f->compare[k] = kinds[k] != 'N';
            break;
        }
        if (b) {
            switch (kinds[k]) {
            case 'A':
                for (int i = 0; i < 16; i++) ((int *)b)[i] = (int)range(-1000, 1000);
                break;
            case 'S': {
                int x = (int)range(-50, 0);
                for (int i = 0; i < 16; i++) ((int *)b)[i] = x += (int)range(1, 7);
            } break;
            case 'T':
                fill_text((char *)b, 0);
                strcpy(f->last_text, (char *)b);
                break;
            case 'X':
                strcpy((char *)b, f->last_text);
                if (range(0, 1)) {
                    int len = (int)strlen((char *)b);
                    int at = (int)range(0, len);
                    b[at] = (unsigned char)range(1, 255);
                    if (at == len) b[at + 1] = 0;
                }
                break;
            case 'D': fill_text((char *)b, 1); break;
            case 'B':
                for (int i = 0; i < BUF; i++) b[i] = (unsigned char)next();
                break;
            case 'P': ((int *)b)[0] = (int)next(); ((int *)b)[1] = (int)next(); break;
            case 'R':
                for (int i = 0; i < 16; i++) {
                    unsigned char *r = b + 16 * i;
                    *(int *)r = (int)next();
                    *(short *)(r + 4) = (short)range(0, 3);
                    r[6] = (unsigned char)next();
                    *(long *)(r + 8) = (long)range(-1000000, 1000000);
                }
                break;
            case 'N': {
                struct node *n = (struct node *)b;
                int len = (int)range(0, 16);
                for (int i = 0; i < len; i++) {
                    n[i].value = (int)range(-1000, 1000);
                    n[i].next = i + 1 < len ? &n[i + 1] : 0;
                }
                if (len == 0) b = 0;
                f->bufs[k] = (unsigned char *)n;
            } break;
            }
            f->bufs[k] = f->bufs[k] ? f->bufs[k] : b;
            v = (int64_t)(uintptr_t)b;
        }
        f->args[k] = (uint64_t)v;
    }
}

static uint64_t mask(int ret, uint64_t v) {
    switch (ret) {
    case 1: return v & 0xff;
    case 4: return v & 0xffffffffu;
    case 8: return v;
    default: return 0;
    }
}

static int run(fn4 reference, fn4 decompiled, int returns, const char *kinds) {
    alarm(20);
    for (uint64_t c = 0; c < 300; c++) {
        struct frame a, b;
        build(&a, kinds, c);
        build(&b, kinds, c);
        uint64_t ra = mask(returns, reference(a.args[0], a.args[1], a.args[2], a.args[3]));
        uint64_t rb = mask(returns, decompiled(b.args[0], b.args[1], b.args[2], b.args[3]));
        if (ra != rb) return 1;
        for (int k = 0; k < 4; k++)
            if (a.compare[k] && memcmp(a.bufs[k], b.bufs[k], BUF) != 0) return 1;
    }
    return 0;
}
