// Gewicht je Paar (erstes, zweites Element): Zahl der Multimengen der Suche. Aufruf: datei(bin) b2 b3 ... ; Ausgabe: t0 t1 zahl
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int N, D; vector<int> C; int B[40]; int s[40]; long z;
void rek(int n, int cost, const vector<int>& deg) { if (n == D) return; int b = B[n + 1]; int e[40]; for (int i = 0; i < n; i++) e[i] = deg[s[i]] - C[s[i] * N + s[i]];
  for (int t = 0; t < N; t++) { int d = deg[t]; if (cost + d > b) continue; bool ok = true; for (int i = 0; i < n; i++) { int x = e[i] + C[s[i] * N + t]; if (x > d || (x == d && s[i] > t)) { ok = false; break; } } if (!ok) continue; z++;
    if (n + 1 < D) { vector<int> g(deg); for (int u = 0; u < N; u++) g[u] += C[t * N + u]; s[n] = t; rek(n + 1, cost + d, g); } } }
int main(int c, char** v) { FILE* f = fopen(v[1], "rb"); if (!fread(&N, 4, 1, f)) return 1; C.resize(N * N); if (!fread(C.data(), 4, N * N, f)) return 1; D = c - 1; for (int k = 2; k <= D; k++) B[k] = atoi(v[k]);
  for (int t = 0; t < N; t++) for (int u = t; u < N; u++) { int d = C[t * N + u]; if (d > B[2]) continue; s[0] = t; s[1] = u; vector<int> g(N); for (int i = 0; i < N; i++) g[i] = C[t * N + i] + C[u * N + i]; z = 1; if (D > 2) rek(2, d, g); printf("%d %d %ld\n", t, u, z); } }
