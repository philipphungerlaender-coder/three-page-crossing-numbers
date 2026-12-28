// L-BFGS fuer die Straffunktion der lokalen Zertifikate (Paarliste)
#include <vector>
#include <cstring>
#include <cmath>
#include <cstdlib>
#include <algorithm>
typedef double v8 __attribute__((vector_size(64), aligned(64)));
typedef double u8 __attribute__((vector_size(64), aligned(8)));
static inline double hs(v8 s) { double t = 0; for (int i = 0; i < 8; i++) t += s[i]; return t; }
static inline double dot8(const double *a, const double *b, int D8) { v8 s0 = {0}, s1 = {0}; int k = 0; const v8 *x = (const v8 *)a, *y = (const v8 *)b; for (; k + 1 < D8; k += 2) { s0 += x[k] * y[k]; s1 += x[k + 1] * y[k + 1]; } if (k < D8) s0 += x[k] * y[k]; return hs(s0 + s1); }
static inline void axpy8(double *a, const double *b, double g, int D8) { v8 *x = (v8 *)a; const v8 *y = (const v8 *)b; for (int k = 0; k < D8; k++) x[k] += g * y[k]; }
static double dotn(const double *a, const double *b, long n) { u8 s0 = {0}, s1 = {0}, s2 = {0}, s3 = {0}; long k = 0; for (; k + 32 <= n; k += 32) { s0 += *(const u8 *)(a + k) * *(const u8 *)(b + k); s1 += *(const u8 *)(a + k + 8) * *(const u8 *)(b + k + 8); s2 += *(const u8 *)(a + k + 16) * *(const u8 *)(b + k + 16); s3 += *(const u8 *)(a + k + 24) * *(const u8 *)(b + k + 24); } v8 s = s0 + s1 + s2 + s3; double t = hs(s); for (; k < n; k++) t += a[k] * b[k]; return t; }
static void axpyn(double *a, const double *b, double g, long n) { for (long k = 0; k < n; k++) a[k] += g * b[k]; }
struct P {
    int nP; const double *PA, *Pk; std::vector<double> La, dL;
    int N, r, nc, nl, D8, D; double n1, v, rand; const double *th; const double *C0, *w, *At, *k; long np; const int *I, *J; const double *C, *b; double *Gk, *qs; double *R, *dR; std::vector<double> h, q; long nz;
    void init() { D8 = (r + nc + 7) / 8; D = 8 * D8; R = (double *)aligned_alloc(64, (size_t)N * D * 8); dR = (double *)aligned_alloc(64, (size_t)N * D * 8); memset(R, 0, (size_t)N * D * 8); h.resize(N); q.resize(N); nz = (long)N * r + r + nl + nc + (long)nP * N; La.resize((size_t)nP * N + 1); dL.resize((size_t)nP * N + 1); }
    ~P() { free(R); free(dR); }
    double f(const double *z, double *gr) {
        const double *U = z, *u0 = z + (long)N * r, *p = u0 + r + nl; const double *g = u0 + r; double kap[8], kth = 0, e = 0, uu = 0; for (int l = 0; l < nl; l++) { kap[l] = g[l] * g[l]; kth += kap[l] * th[l]; } std::vector<double> nk(nc);
        for (int c = 0; c < nc; c++) { double nu = p[c] * p[c]; e += nu * k[c] * (k[c] + 1); nk[c] = nu * (2 * k[c] + 1); } for (int c = 0; c < r; c++) uu += u0[c] * u0[c];
        double be = (0.5 * uu + 0.5 * e + v + kth) / n1; const double *mu = p + nc; for (long i = 0; i < (long)nP * N; i++) La[i] = mu[i] * mu[i];
        for (int s = 0; s < N; s++) { double *x = R + (long)s * D; const double *a = At + (long)s * nc; memcpy(x, U + (long)s * r, r * 8); double d = 0, l = 0, kw = 0; for (int c = 0; c < nl; c++) kw += kap[c] * w[(long)s * nl + c]; for (int c = 0; c < nc; c++) { x[r + c] = a[c] * p[c]; d += a[c] * nk[c]; } for (int c = 0; c < r; c++) l += x[c] * u0[c]; h[s] = (be + l - 0.5 * d + 0.5 * dot8(x, x, D8) - C0[s] - kw) / (n1 - 1); for (int l = 0; l < nP; l++) h[s] += La[(long)s * nP + l] * (PA[(long)s * nP + l] - Pk[l]) / (n1 - 1); }
        double F = 0; std::fill(q.begin(), q.end(), 0.0); std::fill(dL.begin(), dL.end(), 0.0); memset(dR, 0, (size_t)N * D * 8);
        for (long i_ = 0; i_ < np; i_++) { int i = I[i_], j = J[i_]; double *ri = R + (long)i * D, *rj = R + (long)j * D; double pr = 0; for (int l = 0; l < nP; l++) pr += PA[(long)i * nP + l] * La[(long)j * nP + l] + La[(long)i * nP + l] * PA[(long)j * nP + l]; double x = rand + b[i_] - (C[i_] - h[i] - h[j] - dot8(ri, rj, D8) - pr); if (x <= 0) { Gk[i_] = 0; continue; } double G = 2 * x; Gk[i_] = G; if (i == j) { F += x * x; q[i] += G; for (int l = 0; l < nP; l++) dL[(long)i * nP + l] += G * PA[(long)i * nP + l]; axpy8(dR + (long)i * D, ri, G, D8); } else { F += 2 * x * x; q[i] += G; q[j] += G; for (int l = 0; l < nP; l++) { dL[(long)i * nP + l] += G * PA[(long)j * nP + l]; dL[(long)j * nP + l] += G * PA[(long)i * nP + l]; } axpy8(dR + (long)i * D, rj, G, D8); axpy8(dR + (long)j * D, ri, G, D8); } }
        double Q = 0, qw[8] = {0}; for (int s = 0; s < N; s++) { q[s] *= 2 / (n1 - 1); Q += q[s]; for (int l = 0; l < nl; l++) qw[l] += q[s] * w[(long)s * nl + l]; qs[s] = q[s]; }
        double *gu0 = gr + (long)N * r, *gp = gu0 + r + nl; for (int c = 0; c < r; c++) gu0[c] = Q / n1 * u0[c]; for (int l = 0; l < nl; l++) gu0[r + l] = 2 * g[l] * (Q / n1 * th[l] - qw[l]); for (int c = 0; c < nc; c++) gp[c] = p[c] * k[c] * (k[c] + 1) * Q / n1;
        for (int s = 0; s < N; s++) { const double *x = R + (long)s * D, *y = dR + (long)s * D, *a = At + (long)s * nc; double *o = gr + (long)s * r; double qq = q[s]; for (int c = 0; c < r; c++) { o[c] = 2 * y[c] + qq * x[c] + qq * u0[c]; gu0[c] += qq * x[c]; } for (int c = 0; c < nc; c++) gp[c] += a[c] * (2 * y[r + c] + qq * x[r + c] - p[c] * (2 * k[c] + 1) * qq); }
        double *gm = gp + nc; for (int s = 0; s < N; s++) for (int l = 0; l < nP; l++) { long i = (long)s * nP + l; gm[i] = 2 * mu[i] * (2 * dL[i] + q[s] * (PA[i] - Pk[l])); }
        return F;
    }
};
struct LB { std::vector<double> g, gn, xn, d, S, Y, rho, al; };
static int lbf(P &p, LB &B_, double *z, int it, int M, double *aus) {
    long n = p.nz; if ((long)B_.g.size() != n) { B_.g.resize(n); B_.gn.resize(n); B_.xn.resize(n); B_.d.resize(n); B_.S.resize((size_t)M * n); B_.Y.resize((size_t)M * n); B_.rho.resize(M); B_.al.resize(M); }
    auto &g = B_.g; auto &gn = B_.gn; auto &xn = B_.xn; auto &d = B_.d; auto &S = B_.S; auto &Y = B_.Y; auto &rho = B_.rho; auto &al = B_.al; int cnt = 0, kopf = 0; double f = p.f(z, g.data()), f0 = f; int kk = 0, ev = 1;
    auto lm = [&]() { double m = 0; for (long i = 0; i < n; i++) m = std::max(m, std::fabs(g[i])); return m; };
    while (kk < it) {
        kk++; for (long i = 0; i < n; i++) d[i] = -g[i];
        if (cnt) {
            for (int j = 0; j < cnt; j++) { int i = (kopf - 1 - j + 2 * M) % M; al[i] = rho[i] * dotn(&S[(size_t)i * n], d.data(), n); axpyn(d.data(), &Y[(size_t)i * n], -al[i], n); }
            int l = (kopf - 1 + M) % M; double sc = dotn(&S[(size_t)l * n], &Y[(size_t)l * n], n) / dotn(&Y[(size_t)l * n], &Y[(size_t)l * n], n); for (long i = 0; i < n; i++) d[i] *= sc;
            for (int j = cnt - 1; j >= 0; j--) { int i = (kopf - 1 - j + 2 * M) % M; double be = rho[i] * dotn(&Y[(size_t)i * n], d.data(), n); axpyn(d.data(), &S[(size_t)i * n], al[i] - be, n); }
        } else { double m = 1e-2 / std::max(1e-12, lm()); for (long i = 0; i < n; i++) d[i] *= m; }
        double gd = dotn(g.data(), d.data(), n);
        if (gd >= 0) { cnt = 0; kopf = 0; double m = 1e-2 / std::max(1e-12, lm()); for (long i = 0; i < n; i++) d[i] = -g[i] * m; gd = dotn(g.data(), d.data(), n); }
        double t = 1, fn = 0; bool ok = false; for (int j = 0; j < 25; j++) { for (long i = 0; i < n; i++) xn[i] = z[i] + t * d[i]; fn = p.f(xn.data(), gn.data()); ev++; if (fn <= f + 1e-4 * t * gd) { ok = true; break; } t *= 0.5; }
        if (!ok) { if (!cnt) break; cnt = 0; kopf = 0; continue; }
        double *a = &S[(size_t)kopf * n], *y = &Y[(size_t)kopf * n]; for (long i = 0; i < n; i++) { a[i] = xn[i] - z[i]; y[i] = gn[i] - g[i]; } double ab = dotn(a, y, n); if (ab > 1e-10 * dotn(y, y, n)) { rho[kopf] = 1 / ab; kopf = (kopf + 1) % M; cnt = std::min(cnt + 1, M); }
        bool fertig = f - fn < 1e-9 * f; memcpy(z, xn.data(), n * 8); std::swap(g, gn); f = fn; if (f == 0 || fertig) break;
    }
    aus[0] = p.f(z, g.data()); aus[1] = f0; aus[2] += ev; return kk;
}

// mm Aktualisierungen der Multiplikatoren auf der festen Paarliste; bricht ab, sobald der kleinste Schlupf der Liste > gut ist. aus: Strafe, Strafe vorher, Auswertungen, kleinster Schlupf, Zahl der Aktualisierungen
extern "C" int lokn(int N, int r, int nc, int nl, int nP, const double *PA, const double *Pk, double n1, const double *th, double v, double rand, const double *C0, const double *w, const double *At, const double *k, long np, const int *I, const int *J, const double *C, double *b, double *Gk, double *qs, double *z, int it, int M, int mm, double gut, double *aus) {
    P p; p.nP = nP; p.PA = PA; p.Pk = Pk; p.N = N; p.r = r; p.nc = nc; p.nl = nl; p.n1 = n1; p.th = th; p.v = v; p.rand = rand; p.C0 = C0; p.w = w; p.At = At; p.k = k; p.np = np; p.I = I; p.J = J; p.C = C; p.b = b; p.Gk = Gk; p.qs = qs; p.init(); LB L; int kk = 0; aus[2] = 0;
    for (int m = 0; m < mm; m++) {
        kk = lbf(p, L, z, it, M, aus); double mi = 1e9;   // danach stehen R und h zum Punkt z
        std::vector<double> sl(np); for (long i_ = 0; i_ < np; i_++) { int i = I[i_], j = J[i_]; double pr = 0; for (int l = 0; l < nP; l++) pr += PA[(long)i * nP + l] * p.La[(long)j * nP + l] + p.La[(long)i * nP + l] * PA[(long)j * nP + l]; sl[i_] = C[i_] - p.h[i] - p.h[j] - pr - dot8(p.R + (long)i * p.D, p.R + (long)j * p.D, p.D8); mi = std::min(mi, sl[i_]); }
        aus[3] = mi; aus[4] = m + 1; if (mi > gut || m == mm - 1) break;
        for (long i_ = 0; i_ < np; i_++) b[i_] = std::max(rand + b[i_] - sl[i_], 0.0);
    }
    return kk;
}

extern "C" double lokf1(int N, int r, int nc, int nl, int nP, const double *PA, const double *Pk, double n1, const double *th, double v, double rand, const double *C0, const double *w, const double *At, const double *k, long np, const int *I, const int *J, const double *C, double *b, double *Gk, double *qs, double *z, double *g) {
    P p; p.nP = nP; p.PA = PA; p.Pk = Pk; p.N = N; p.r = r; p.nc = nc; p.nl = nl; p.n1 = n1; p.th = th; p.v = v; p.rand = rand; p.C0 = C0; p.w = w; p.At = At; p.k = k; p.np = np; p.I = I; p.J = J; p.C = C; p.b = b; p.Gk = Gk; p.qs = qs; p.init(); return p.f(z, g); }
