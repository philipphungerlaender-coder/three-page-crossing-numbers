// Zahl der Schritte der Suche je Paar (erstes, zweites Element), nur zum Aufteilen in gleich grosse Teile. Eingabe: N und die Matrix, danach die Schranken fuer 2, 3, ..., 7 Elemente
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int N, D; vector<vector<int>> C; int B[40]; long kand; int s[40];
void rek(int n, int cost, const vector<int>& prev, int dj, const vector<int>& deg) {
    if (n == D) return; int b = B[n + 1]; int e[40]; for (int i = 0; i < n; i++) e[i] = deg[s[i]] - C[s[i]][s[i]];
    for (int t = 0; t < N; t++) { int d = deg[t]; if (cost + d > b || prev[t] < dj) continue; kand++; bool ok = true; for (int i = 0; i < n; i++) { int x = e[i] + C[s[i]][t]; if (x > d || (x == d && s[i] > t)) { ok = false; break; } } if (!ok) continue;
        if (n + 1 < D) { vector<int> g(deg); for (int u = 0; u < N; u++) g[u] += C[t][u]; s[n] = t; rek(n + 1, cost + d, deg, d, g); } }
}
int main(int c, char** v) {
    FILE* f = fopen(v[1], "r"); if (fscanf(f, "%d", &N) != 1) return 1; C.assign(N, vector<int>(N)); for (auto& z : C) for (int& x : z) if (fscanf(f, "%d", &x) != 1) return 1; fclose(f);
    D = c - 1; for (int k = 2; k <= D; k++) B[k] = atoi(v[k]);
    for (int a = 0; a < N; a++) for (int t = 0; t < N; t++) { kand = 1; int d = C[a][t]; if (d <= B[2] && !(d == d && a > t)) { vector<int> g(C[a]); for (int u = 0; u < N; u++) g[u] += C[t][u]; s[0] = a; s[1] = t; rek(2, d, C[a], d, g); } printf("%d %d %ld\n", a, t, kand); }
}
