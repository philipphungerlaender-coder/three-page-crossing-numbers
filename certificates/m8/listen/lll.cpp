// LLL fuer eine Gram-Matrix G (d x d); T: Zeilen sind die reduzierten Vektoren in der alten Basis
#include <vector>
#include <cmath>
#include <algorithm>
extern "C" int lll(int d, double *G, long *T, double delta) {
    typedef long double R; std::vector<R> g(d * d), mu(d * d, 0), B(d, 0), r(d * d, 0); for (int i = 0; i < d * d; i++) g[i] = G[i];
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) T[i * d + j] = i == j;
    auto gs = [&](int k) { for (int j = 0; j <= k; j++) { R s = g[k * d + j]; for (int l = 0; l < j; l++) s -= mu[j * d + l] * r[k * d + l]; r[k * d + j] = s; if (j < k) mu[k * d + j] = B[j] > 0 ? s / B[j] : 0; else B[k] = std::max(s, (R)1e-14L); } };
    auto sub = [&](int k, int l, long q) { for (int j = 0; j < d; j++) T[k * d + j] -= q * T[l * d + j]; for (int j = 0; j < d; j++) if (j != k) { g[k * d + j] -= q * g[l * d + j]; g[j * d + k] = g[k * d + j]; } g[k * d + k] -= q * (g[l * d + k] + g[k * d + l]) ; };
    int k = 1, it = 0; gs(0); gs(1);
    while (k < d && it < 200000) {
        it++; gs(k);
        for (int l = k - 1; l >= 0; l--) { long q = lroundl(mu[k * d + l]); if (q) { // b_k -= q b_l
                R gkk = g[k * d + k], gkl = g[k * d + l], gll = g[l * d + l]; for (int j = 0; j < d; j++) T[k * d + j] -= q * T[l * d + j]; for (int j = 0; j < d; j++) if (j != k) { g[k * d + j] -= q * g[l * d + j]; g[j * d + k] = g[k * d + j]; } g[k * d + k] = gkk - 2 * q * gkl + (R)q * q * gll; for (int j = 0; j < l; j++) mu[k * d + j] -= q * mu[l * d + j]; mu[k * d + l] -= q; } }
        gs(k);
        if (B[k] >= (delta - mu[k * d + k - 1] * mu[k * d + k - 1]) * B[k - 1]) k++;
        else { for (int j = 0; j < d; j++) std::swap(T[k * d + j], T[(k - 1) * d + j]); for (int j = 0; j < d; j++) std::swap(g[k * d + j], g[(k - 1) * d + j]); for (int j = 0; j < d; j++) std::swap(g[j * d + k], g[j * d + k - 1]); gs(k - 1); k = std::max(k - 1, 1); }
    }
    for (int i = 0; i < d * d; i++) G[i] = (double)g[i]; return it;
}
