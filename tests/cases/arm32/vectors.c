/* Loops a compiler turns into Advanced SIMD code, and copies of structures it moves through
 * vector registers. */

void add_words(int *out, const int *a, const int *b, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] + b[i] * 3 - (a[i] >> 2);
}

void scale_halves(short *out, const short *a, short k, int n) {
    for (int i = 0; i < n; i++) out[i] = (short)(a[i] * k + out[i]);
}

void mask_bytes(unsigned char *out, const unsigned char *a, const unsigned char *b, int n) {
    for (int i = 0; i < n; i++) out[i] = (unsigned char)(((a[i] & b[i]) | (a[i] ^ 0x5a)) & ~b[i]);
}

void select_max(int *out, const int *a, const int *b, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] > b[i] ? a[i] : b[i];
}

void select_min_unsigned(unsigned short *out, const unsigned short *a, const unsigned short *b, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] < b[i] ? a[i] : b[i];
}

void absolute(int *out, const int *a, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] < 0 ? -a[i] : a[i];
}

void negate_bytes(signed char *out, const signed char *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (signed char)-a[i];
}

void average_bytes(unsigned char *out, const unsigned char *a, const unsigned char *b, int n) {
    for (int i = 0; i < n; i++) out[i] = (unsigned char)((a[i] + b[i] + 1) >> 1);
}

void halve_sum(short *out, const short *a, const short *b, int n) {
    for (int i = 0; i < n; i++) out[i] = (short)((a[i] + b[i]) >> 1);
}

void saturate_add(unsigned char *out, const unsigned char *a, const unsigned char *b, int n) {
    for (int i = 0; i < n; i++) {
        unsigned s = a[i] + b[i];
        out[i] = (unsigned char)(s > 255 ? 255 : s);
    }
}

void clamp_words(short *out, const int *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (short)(a[i] > 32767 ? 32767 : a[i] < -32768 ? -32768 : a[i]);
}

void difference(unsigned char *out, const unsigned char *a, const unsigned char *b, int n) {
    for (int i = 0; i < n; i++) out[i] = (unsigned char)(a[i] > b[i] ? a[i] - b[i] : b[i] - a[i]);
}

void widen_bytes(unsigned short *out, const unsigned char *a, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i];
}

void widen_signed(int *out, const short *a, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i];
}

void narrow_words(unsigned short *out, const unsigned int *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (unsigned short)a[i];
}

void high_halves(unsigned short *out, const unsigned int *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (unsigned short)(a[i] >> 16);
}

void shift_right(unsigned int *out, const unsigned int *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (a[i] >> 3) + (a[i] << 5);
}

void shift_accumulate(int *out, const int *a, int n) {
    for (int i = 0; i < n; i++) out[i] += a[i] >> 7;
}

void shift_by(unsigned *out, const unsigned *a, const unsigned *b, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] << (b[i] & 31);
}

void insert_bits(unsigned *out, const unsigned *a, const unsigned *b, int n) {
    for (int i = 0; i < n; i++) out[i] = (a[i] << 8) | (b[i] & 0xff);
}

int sum_words(const int *a, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) s += a[i];
    return s;
}

unsigned sum_bytes(const unsigned char *a, int n) {
    unsigned s = 0;
    for (int i = 0; i < n; i++) s += a[i];
    return s;
}

int dot(const short *a, const short *b, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) s += a[i] * b[i];
    return s;
}

int max_words(const int *a, int n) {
    int m = a[0];
    for (int i = 1; i < n; i++) m = a[i] > m ? a[i] : m;
    return m;
}

int count_equal(const int *a, const int *b, int n) {
    int c = 0;
    for (int i = 0; i < n; i++) c += a[i] == b[i];
    return c;
}

void compare_masks(int *out, const int *a, const int *b, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] >= b[i] ? -1 : 0;
}

void test_bits(unsigned *out, const unsigned *a, const unsigned *b, int n) {
    for (int i = 0; i < n; i++) out[i] = (a[i] & b[i]) != 0 ? ~0u : 0;
}

void blend(unsigned *out, const unsigned *a, const unsigned *b, const unsigned *m, int n) {
    for (int i = 0; i < n; i++) out[i] = (a[i] & m[i]) | (b[i] & ~m[i]);
}

void count_bits(unsigned char *out, const unsigned char *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (unsigned char)__builtin_popcount(a[i]);
}

void leading_zeros(unsigned *out, const unsigned *a, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] ? (unsigned)__builtin_clz(a[i]) : 32;
}

void reverse_words(int *out, const int *a, int n) {
    for (int i = 0; i < n; i++) out[i] = a[n - 1 - i];
}

void swap_bytes(unsigned *out, const unsigned *a, int n) {
    for (int i = 0; i < n; i++) out[i] = __builtin_bswap32(a[i]);
}

void interleave(int *out, const int *a, const int *b, int n) {
    for (int i = 0; i < n; i++) {
        out[2 * i] = a[i];
        out[2 * i + 1] = b[i];
    }
}

void deinterleave(int *even, int *odd, const int *a, int n) {
    for (int i = 0; i < n; i++) {
        even[i] = a[2 * i];
        odd[i] = a[2 * i + 1];
    }
}

void gather_rgb(unsigned char *gray, const unsigned char *rgb, int n) {
    for (int i = 0; i < n; i++) gray[i] = (unsigned char)((rgb[3 * i] + rgb[3 * i + 1] * 2 + rgb[3 * i + 2]) >> 2);
}

void fill_words(int *out, int value, int n) {
    for (int i = 0; i < n; i++) out[i] = value;
}

void widening_multiply(int *out, const short *a, const short *b, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] * b[i];
}

long long sum_longs(const long long *a, int n) {
    long long s = 0;
    for (int i = 0; i < n; i++) s += a[i];
    return s;
}

void to_float(float *out, const int *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (float)a[i];
}

void from_float(int *out, const float *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (int)a[i];
}

void fixed_point(float *out, const int *a, int n) {
    for (int i = 0; i < n; i++) out[i] = (float)a[i] / 65536.0f;
}

void saxpy(float *out, const float *a, const float *b, float k, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] * k + b[i] - out[i];
}

void float_max(float *out, const float *a, const float *b, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] > b[i] ? a[i] : b[i];
}

void float_abs(float *out, const float *a, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] < 0 ? -a[i] : a[i];
}

float float_sum(const float *a, int n) {
    float s = 0;
    for (int i = 0; i < n; i++) s += a[i];
    return s;
}

void float_equal(int *out, const float *a, const float *b, int n) {
    for (int i = 0; i < n; i++) out[i] = a[i] == b[i];
}

struct block {
    int words[8];
};

void copy_block(struct block *out, const struct block *in) {
    *out = *in;
}
