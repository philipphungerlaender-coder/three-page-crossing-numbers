// genaue Pruefung in 64-Bit-Zahlen: M (w_s + w_t - sum g g) (3 C - 7) - P >= 0 fuer alle Paare (0, f), (d, h), d = 0..4
#include <cstdint>
#include <vector>
#include <cstring>
#include <algorithm>
typedef int64_t I;
extern "C" void pruef8(int nd, const I* K1, const I* K2, const I* C, int nr, const int* reps, const int* msk, const I* w, int ng, const I* g, I M, I* aus, int* wo, I* minW, I schw, long mx, long* nn, int* ld, int* lf, int* lh, I* lv) {
    const int n3 = 6561; std::vector<I> q0(256), q1(256), q2(256), W(n3), row(n3); long cnt = 0; *minW = INT64_MAX;
    for (int d = 0; d < nd; d++) { aus[4 * d] = INT64_MAX; aus[4 * d + 1] = aus[4 * d + 2] = 0; aus[4 * d + 3] = INT64_MAX; }
    std::vector<I> c0(256), c1(256), c2(256);
    for (int i = 0; i < nr; i++) {
        int f = reps[i]; for (int h = 0; h < n3; h++) W[h] = w[f] + w[h];
        for (int k = 0; k < ng; k++) { I a = g[(long)f * ng + k]; if (a) for (int h = 0; h < n3; h++) W[h] -= a * g[(long)h * ng + k]; }
        for (int h = 0; h < n3; h++) if (W[h] < *minW) *minW = W[h];
        int s0 = msk[3 * f], s1 = msk[3 * f + 1], s2 = msk[3 * f + 2];
        for (int d = 0; d < nd; d++) {
            const I *a = K1 + (long)d * 65536, *b = K2 + (long)d * 65536, *c = C + (long)d * 65536;
            for (int T = 0; T < 256; T++) { q0[T] = a[s0 * 256 + T] + b[s1 * 256 + T] + b[s2 * 256 + T]; q1[T] = a[s1 * 256 + T] + b[s0 * 256 + T] + b[s2 * 256 + T]; q2[T] = a[s2 * 256 + T] + b[s0 * 256 + T] + b[s1 * 256 + T]; }
            for (int h = 0; h < n3; h++) {
                int t0 = msk[3 * h], t1 = msk[3 * h + 1], t2 = msk[3 * h + 2]; I cr = c[s0 * 256 + t0] + c[s1 * 256 + t1] + c[s2 * 256 + t2];
                I D = M * W[h] * (3 * cr - 7) - q0[t0] - q1[t1] - q2[t2];
                if (D < aus[4 * d]) { aus[4 * d] = D; wo[2 * d] = f; wo[2 * d + 1] = h; }
                if (D == 0) aus[4 * d + 1]++; else { if (D < 0) aus[4 * d + 2]++; else if (D < aus[4 * d + 3]) aus[4 * d + 3] = D; }
                if (D != 0 && D < schw) { if (cnt < mx) { ld[cnt] = d; lf[cnt] = f; lh[cnt] = h; lv[cnt] = D; } cnt++; }
            }
        }
    }
    *nn = cnt;
}
