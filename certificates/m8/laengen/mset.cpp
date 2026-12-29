// Zertifikate fuer Mengen von Typen, fuer mehrere Laengen n zugleich: c(s,t) >= <u_s,u_t> + h_s^n + h_t^n fuer alle Paare (auch s = t), h_s^n = (be_n + <u0_n,u_s> + |u_s|^2/2 - C0_s) / (n1 - 1), be_n = (v_n + |u0_n|^2/2) / n1.
// Dann hat jede Liste aus n1 Typen der Menge (samt der Wurzel, falls C0 gegeben ist) mindestens v_n Kreuzungen. Gesucht mit L-BFGS auf der Summe der Quadrate der Verletzungen, mit Multiplikatoren je Paar und Laenge.
#include <vector>
#include <cstring>
#include <cmath>
#include <cstdlib>
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <chrono>
typedef float v16 __attribute__((vector_size(64), aligned(64)));
static double jetzt() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static inline float hsum(v16 s) { float t = 0; for (int i = 0; i < 16; i++) t += s[i]; return t; }
static double dotn(const double *a, const double *b, long n) { double t = 0;
#pragma omp simd reduction(+:t)
    for (long k = 0; k < n; k++) t += a[k] * b[k]; return t; }
static void axpyn(double *a, const double *b, double g, long n) { for (long k = 0; k < n; k++) a[k] += g * b[k]; }
struct M {
    int N, r, ns, D, D16; const uint8_t *C; std::vector<double> n1, v; const double *C0; double rand; float *R, *dR, *SoA; std::vector<float> h; std::vector<double> q; long nz; std::vector<int> I, J; std::vector<float> c, b; bool dicht; int NP; double F;
    void init() { D16 = (r + 15) / 16; D = 16 * D16; NP = (N + 15) / 16 * 16; R = (float *)aligned_alloc(64, (size_t)N * D * 4); dR = (float *)aligned_alloc(64, (size_t)N * D * 4); SoA = (float *)aligned_alloc(64, (size_t)NP * r * 4); memset(R, 0, (size_t)N * D * 4); memset(SoA, 0, (size_t)NP * r * 4); h.assign((size_t)ns * NP, 0); q.resize((size_t)ns * N); nz = (long)N * r + (long)ns * r; }
    ~M() { free(R); free(dR); free(SoA); }
    void punkt(const double *z) {
        const double *u0 = z + (long)N * r; for (int s = 0; s < N; s++) for (int k = 0; k < r; k++) { float x = (float)z[(long)s * r + k]; R[(long)s * D + k] = x; SoA[(long)k * NP + s] = x; }
        for (int j = 0; j < ns; j++) { double uu = 0; for (int k = 0; k < r; k++) uu += u0[j * r + k] * u0[j * r + k]; double be = (v[j] + 0.5 * uu) / n1[j]; for (int s = 0; s < N; s++) { double l = 0, e = 0; const double *x = z + (long)s * r; for (int k = 0; k < r; k++) { l += x[k] * u0[j * r + k]; e += x[k] * x[k]; } h[(size_t)j * NP + s] = (float)((be + l + 0.5 * e - (C0 ? C0[s] : 0)) / (n1[j] - 1)); } }
    }
    void zeile(int s, float *p) { int a = s / 16 * 16; memset(p + a, 0, (NP - a) * 4); for (int k = 0; k < r; k++) { const float *x = SoA + (long)k * NP; float y = x[s]; for (int t = a; t < NP; t++) p[t] += y * x[t]; } }
    double f(const double *z, double *gr) {
        punkt(z); std::fill(q.begin(), q.end(), 0.0); memset(dR, 0, (size_t)N * D * 4); F = 0;
        auto paar = [&](int i, int j, float gs) { v16 *a = (v16 *)(dR + (long)i * D), *b_ = (v16 *)(dR + (long)j * D); const v16 *x = (const v16 *)(R + (long)i * D), *y = (const v16 *)(R + (long)j * D); if (i == j) { for (int k = 0; k < D16; k++) a[k] += gs * x[k]; } else for (int k = 0; k < D16; k++) { a[k] += gs * y[k]; b_[k] += gs * x[k]; } };
        if (dicht) {
            std::vector<float> p(NP + 32), m(NP + 32); float *pp = p.data(), *mm = m.data(); 
            for (int s = 0; s < N; s++) {
                zeile(s, pp); const uint8_t *cs = C + (long)s * N; for (int t = s; t < N; t++) mm[t] = -9; for (int j = 0; j < ns; j++) { const float *hj = &h[(size_t)j * NP]; float a = hj[s]; for (int t = s; t < N; t++) { float y = a + hj[t]; mm[t] = mm[t] > y ? mm[t] : y; } }
                float ra = (float)rand; uint8_t any[16384]; for (int t = s; t < N; t++) any[t] = (ra - cs[t] + pp[t] + mm[t]) > 0;
                for (int t = s; t < N; t++) { if (!any[t]) { if (t + 8 <= N && *(const uint64_t *)(any + t) == 0) t += 7; continue; } float gs = 0; for (int j = 0; j < ns; j++) { float x = ra - cs[t] + pp[t] + h[(size_t)j * NP + s] + h[(size_t)j * NP + t]; if (x > 0) { float G = 2 * x; gs += G; F += (s == t ? 1.0 : 2.0) * x * x; q[(size_t)j * N + s] += G; if (t != s) q[(size_t)j * N + t] += G; } } if (gs > 0) paar(s, t, gs); }
            }
        } else { long np = I.size(); for (long e = 0; e < np; e++) {
                int i = I[e], j_ = J[e]; const v16 *x = (const v16 *)(R + (long)i * D), *y = (const v16 *)(R + (long)j_ * D); v16 s0 = x[0] * y[0]; for (int k = 1; k < D16; k++) s0 += x[k] * y[k]; float p = hsum(s0) + (float)rand - c[e]; float gs = 0; const float *be = &b[e * ns];
                for (int j = 0; j < ns; j++) { float xx = p + be[j] + h[(size_t)j * NP + i] + h[(size_t)j * NP + j_]; if (xx > 0) { float G = 2 * xx; gs += G; F += (i == j_ ? 1.0 : 2.0) * xx * xx; q[(size_t)j * N + i] += G; if (i != j_) q[(size_t)j * N + j_] += G; } } if (gs > 0) paar(i, j_, gs); } }
        const double *u0 = z + (long)N * r; double *gu = gr + (long)N * r; for (long k = 0; k < (long)N * r; k++) gr[k] = 0; for (int s = 0; s < N; s++) for (int k = 0; k < r; k++) gr[(long)s * r + k] = 2.0 * dR[(long)s * D + k];
        for (int j = 0; j < ns; j++) { double Q = 0; double f_ = 2 / (n1[j] - 1); std::vector<double> g0(r, 0.0); for (int s = 0; s < N; s++) { double qq = q[(size_t)j * N + s] * f_; if (qq == 0) continue; Q += qq; const double *x = z + (long)s * r; double *o = gr + (long)s * r; for (int k = 0; k < r; k++) { o[k] += qq * (x[k] + u0[j * r + k]); g0[k] += qq * x[k]; } } for (int k = 0; k < r; k++) gu[j * r + k] = g0[k] + Q / n1[j] * u0[j * r + k]; }
        return F;
    }
    // alle Paare durchgehen: kleinster Schlupf je Laenge; neue Liste aller Paare mit Schlupf < breit oder mit Multiplikator, Multiplikatoren erhoehen
    double liste(const double *z, float breit, bool mult, std::vector<double> &mi, long &verl) {
        punkt(z); std::vector<int> I2, J2; std::vector<float> c2, b2; std::vector<float> p(NP + 32), mm(NP + 32); size_t e = 0; mi.assign(ns, 9e9); verl = 0; bool alt = !dicht && I.size() > 0;
        for (int s = 0; s < N; s++) {
            zeile(s, p.data()); const uint8_t *cs = C + (long)s * N; for (int t = s; t < N; t++) mm[t] = 9e9; for (int j = 0; j < ns; j++) { const float *hj = &h[(size_t)j * NP]; float a = hj[s], mj = 9e9; for (int t = s; t < N; t++) { float y = cs[t] - p[t] - a - hj[t]; mj = mj < y ? mj : y; mm[t] = mm[t] < y ? mm[t] : y; } mi[j] = std::min(mi[j], (double)mj); }
            for (int t = s; t < N; t++) { bool da = alt && e < I.size() && I[e] == s && J[e] == t; if (mm[t] < 0) verl++; bool nimm = mm[t] < breit; if (da && !nimm && mult) for (int j = 0; j < ns; j++) nimm |= b[e * ns + j] > 0;
                if (nimm) { I2.push_back(s); J2.push_back(t); c2.push_back(cs[t]); for (int j = 0; j < ns; j++) { float S = cs[t] - p[t] - h[(size_t)j * NP + s] - h[(size_t)j * NP + t]; float bb = da ? b[e * ns + j] : 0; b2.push_back(mult ? std::max((float)rand + bb - S, 0.0f) : 0.0f); } } if (da) e++; }
        }
        I.swap(I2); J.swap(J2); c.swap(c2); b.swap(b2); double m_ = 9e9; for (double x : mi) m_ = std::min(m_, x); return m_;
    }
    double mult() { double mi = 9e9; for (size_t e = 0; e < I.size(); e++) { int i = I[e], j_ = J[e]; const v16 *x = (const v16 *)(R + (long)i * D), *y = (const v16 *)(R + (long)j_ * D); v16 s0 = x[0] * y[0]; for (int k = 1; k < D16; k++) s0 += x[k] * y[k]; float p = c[e] - hsum(s0); for (int j = 0; j < ns; j++) { float S = p - h[(size_t)j * NP + i] - h[(size_t)j * NP + j_]; mi = std::min(mi, (double)S); b[e * ns + j] = std::max((float)rand + b[e * ns + j] - S, 0.0f); } } return mi; }
};
struct LB { std::vector<double> g, gn, xn, d, S, Y, rho, al; };
static int lbf(M &p, LB &B_, double *z, int it, int MM, double tend) {
    long n = p.nz; if ((long)B_.g.size() != n) { B_.g.resize(n); B_.gn.resize(n); B_.xn.resize(n); B_.d.resize(n); B_.S.resize((size_t)MM * n); B_.Y.resize((size_t)MM * n); B_.rho.resize(MM); B_.al.resize(MM); }
    auto &g = B_.g; auto &gn = B_.gn; auto &xn = B_.xn; auto &d = B_.d; auto &S = B_.S; auto &Y = B_.Y; auto &rho = B_.rho; auto &al = B_.al; int cnt = 0, kopf = 0; double f = p.f(z, g.data()); int kk = 0;
    auto lm = [&]() { double m = 0; for (long i = 0; i < n; i++) m = std::max(m, std::fabs(g[i])); return m; };
    while (kk < it && f > 0) {
        kk++; if (jetzt() > tend) break; for (long i = 0; i < n; i++) d[i] = -g[i];
        if (cnt) {
            for (int j = 0; j < cnt; j++) { int i = (kopf - 1 - j + 2 * MM) % MM; al[i] = rho[i] * dotn(&S[(size_t)i * n], d.data(), n); axpyn(d.data(), &Y[(size_t)i * n], -al[i], n); }
            int l = (kopf - 1 + MM) % MM; double sc = dotn(&S[(size_t)l * n], &Y[(size_t)l * n], n) / dotn(&Y[(size_t)l * n], &Y[(size_t)l * n], n); for (long i = 0; i < n; i++) d[i] *= sc;
            for (int j = cnt - 1; j >= 0; j--) { int i = (kopf - 1 - j + 2 * MM) % MM; double be = rho[i] * dotn(&Y[(size_t)i * n], d.data(), n); axpyn(d.data(), &S[(size_t)i * n], al[i] - be, n); }
        } else { double m = 1e-2 / std::max(1e-12, lm()); for (long i = 0; i < n; i++) d[i] *= m; }
        double gd = dotn(g.data(), d.data(), n);
        if (gd >= 0) { cnt = 0; kopf = 0; double m = 1e-2 / std::max(1e-12, lm()); for (long i = 0; i < n; i++) d[i] = -g[i] * m; gd = dotn(g.data(), d.data(), n); }
        double t = 1, fn = 0; bool ok = false; for (int j = 0; j < 25; j++) { for (long i = 0; i < n; i++) xn[i] = z[i] + t * d[i]; fn = p.f(xn.data(), gn.data()); if (fn <= f + 1e-4 * t * gd) { ok = true; break; } t *= 0.5; }
        if (!ok) { if (!cnt) break; cnt = 0; kopf = 0; continue; }
        double *a = &S[(size_t)kopf * n], *y = &Y[(size_t)kopf * n]; for (long i = 0; i < n; i++) { a[i] = xn[i] - z[i]; y[i] = gn[i] - g[i]; } double ab = dotn(a, y, n); if (ab > 1e-10 * dotn(y, y, n)) { rho[kopf] = 1 / ab; kopf = (kopf + 1) % MM; cnt = std::min(cnt + 1, MM); }
        bool fertig = f - fn < 1e-7 * f; memcpy(z, xn.data(), n * 8); std::swap(g, gn); f = fn; if (fertig) break;
    }
    p.f(z, g.data()); return kk;
}
// mi: kleinster Schlupf je Laenge; Rueckgabe: 1, wenn alle > gut
extern "C" int msolve(int N, int r, int ns, const double *n1, const double *v, const uint8_t *C, const double *C0, double *z, double rand, double gut, double zeit, int warm, int laut, double *mi_, int geduld) {
    M p; p.N = N; p.r = r; p.ns = ns; p.n1.assign(n1, n1 + ns); p.v.assign(v, v + ns); p.C = C; p.C0 = C0; p.rand = rand; p.init(); LB L; double t0 = jetzt(), tend = t0 + zeit; std::vector<double> mi; long verl; std::vector<double> best(z, z + p.nz); double bm = -9e9;
    auto melde = [&](const char *w, int k, double m) { if (laut) { printf("   %s %d: kleinster Schlupf", w, k); for (double x : mi) printf(" %.5f", x); printf(", verletzt %ld, Liste %zu, F %.3g, %.1f s\n", verl, p.I.size(), p.F, jetzt() - t0); fflush(stdout); } if (m > bm) { bm = m; best.assign(z, z + p.nz); for (int j = 0; j < ns; j++) mi_[j] = mi[j]; } };
    p.dicht = true; for (int k = 0; k < (warm ? 1 : 2); k++) lbf(p, L, z, warm ? 40 : 100, 20, tend); double m = p.liste(z, 0.15f, false, mi, verl); p.dicht = false; melde("dicht", 0, m); std::vector<double> ver;
    for (int au = 0; m <= gut && jetzt() < tend; au++) {
        for (int k = 0; k < 4; k++) { lbf(p, L, z, 100, 20, tend); if (jetzt() > tend) break; if (k < 3) { double a = p.mult(); if (a > rand * 0.5) break; } }
        bool mu = !(au == 2 || au == 8); m = p.liste(z, 0.15f, mu, mi, verl); melde("Runde", au, m);
        ver.push_back(bm); if (geduld && au >= geduld && bm < -3e-4 && bm < 0.75 * ver[au - geduld]) break;   // kein Fortschritt mehr
    }
    memcpy(z, best.data(), p.nz * 8); return bm > gut;
}
