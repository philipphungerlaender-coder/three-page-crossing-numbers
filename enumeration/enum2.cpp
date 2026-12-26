// Vollstaendige Aufzaehlung aller Typ-Multimengen (B-Knoten) mit Kosten <= tau_n, bis auf Symmetrie.
// Kostenmatrix C (Minimum beider Reihenfolgen in derselben Luecke) und Gruppe G werden aus Dateien gelesen.
// Mittelungsargument: Hat eine Multimenge der Groesse n+1 Kosten <= tau, so enthaelt sie eine Teilmenge der
// Groesse n mit Kosten <= floor(tau*(n-1)/(n+1)). Erweitert man also alle Mengen der Groesse n mit Kosten
// <= tau_n um jeden Typ, findet man alle der Groesse n+1 mit Kosten <= tau_{n+1}.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <chrono>
#include <array>
#include <thread>
#include <mutex>
#include <string>
using namespace std;
typedef uint16_t u16;
const int MAXN = 128;
struct St { u16 a[MAXN]; };
int N, NG; vector<uint8_t> C; vector<u16> G;
int main(int argc, char** argv) {
  // enum N NG ziel_n ziel_tau
  N = atoi(argv[1]); NG = atoi(argv[2]); int zn = atoi(argv[3]); int zt = atoi(argv[4]);
  C.resize((size_t)N * N); G.resize((size_t)NG * N);
  FILE* f = fopen((string(argv[5])+"_C.bin").c_str(), "rb"); if (fread(C.data(), 1, C.size(), f) != C.size()) return 1; fclose(f);
  f = fopen((string(argv[5])+"_G.bin").c_str(), "rb"); if (fread(G.data(), 2, G.size(), f) != G.size()) return 1; fclose(f);
  vector<int> tau(zn + 1); tau[zn] = zt;
  for (int n = zn - 1; n >= 1; n--) tau[n] = tau[n + 1] * (n - 1) / (n + 1);
  printf("Schranken tau:"); for (int n = 1; n <= zn; n++) printf(" %d:%d", n, tau[n]); printf("\n");
  // Start: Bahnvertreter der Typen
  vector<vector<u16>> cur; // jede Zustandsliste flach
  vector<u16> flach; int n = 1;
  for (int t = 0; t < N; t++) { bool rep = true; for (int g = 0; g < NG; g++) if (G[(size_t)g * N + t] < t) { rep = false; break; } if (rep) flach.push_back(t); }
  printf("n=1: %zu Bahnen\n", flach.size());
  int nt = 2;
  for (n = 1; n < zn; n++) {
    auto t0 = chrono::steady_clock::now();
    size_t anz = flach.size() / n; int m = n + 1;
    vector<vector<u16>> teil(nt); vector<size_t> kand(nt, 0);
    auto arbeit = [&](int id) {
      vector<int> g(N); vector<u16>& out = teil[id]; u16 v[MAXN], best[MAXN], w[MAXN];
      size_t seit = 0;
      auto kompakt = [&]() {
        size_t k = out.size() / m; if (!k) return;
        vector<array<u16, MAXN>> z(k); for (size_t i = 0; i < k; i++) { z[i].fill(0); memcpy(z[i].data(), &out[i * m], 2 * m); }
        sort(z.begin(), z.end()); z.erase(unique(z.begin(), z.end()), z.end());
        out.resize(z.size() * m); for (size_t i = 0; i < z.size(); i++) memcpy(&out[i * m], z[i].data(), 2 * m);
        seit = out.size();
      };
      for (size_t s = id; s < anz; s += nt) {
        const u16* a = &flach[s * n]; int c = 0;
        fill(g.begin(), g.end(), 0);
        for (int i = 0; i < n; i++) { const uint8_t* r = &C[(size_t)a[i] * N]; for (int t = 0; t < N; t++) g[t] += r[t]; for (int j = 0; j < i; j++) c += r[a[j]]; }
        for (int t = 0; t < N; t++) if (c + g[t] <= tau[m]) {
          kand[id]++;
          memcpy(v, a, 2 * n); v[n] = t; bool first = true;
          for (int q = 0; q < NG; q++) {
            const u16* p = &G[(size_t)q * N];
            for (int i = 0; i < m; i++) { u16 x = p[v[i]]; int j = i; while (j > 0 && w[j - 1] > x) { w[j] = w[j - 1]; j--; } w[j] = x; }
            if (first || lexicographical_compare(w, w + m, best, best + m)) { memcpy(best, w, 2 * m); first = false; }
          }
          out.insert(out.end(), best, best + m);
        }
        if (out.size() - seit > (size_t)60000000) kompakt();
      }
      kompakt();
    };
    vector<thread> th; for (int i = 0; i < nt; i++) th.emplace_back(arbeit, i); for (auto& x : th) x.join();
    // zusammenfuehren
    vector<array<u16, MAXN>> z; size_t kges = 0;
    for (int i = 0; i < nt; i++) { kges += kand[i]; size_t k = teil[i].size() / m; size_t o = z.size(); z.resize(o + k); for (size_t j = 0; j < k; j++) { z[o + j].fill(0); memcpy(z[o + j].data(), &teil[i][j * m], 2 * m); } vector<u16>().swap(teil[i]); }
    sort(z.begin(), z.end()); z.erase(unique(z.begin(), z.end()), z.end());
    flach.resize(z.size() * m); vector<size_t> vert(tau[m] + 1, 0);
    for (size_t i = 0; i < z.size(); i++) { memcpy(&flach[i * m], z[i].data(), 2 * m); int c = 0; for (int x = 0; x < m; x++) for (int y = 0; y < x; y++) c += C[(size_t)z[i][x] * N + z[i][y]]; vert[c]++; }
    double sek = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("n=%d: %zu Klassen mit Kosten <= %d (Kandidaten %zu, %.1f s)  Verteilung:", m, z.size(), tau[m], kges, sek);
    for (int c = 0; c <= tau[m]; c++) if (vert[c]) printf(" %d:%zu", c, vert[c]); printf("\n"); fflush(stdout);
    string name = string(argv[5]) + "_klassen_" + to_string(m) + ".bin"; if (m == zn) { FILE* o = fopen(name.c_str(), "wb"); fwrite(flach.data(), 2, flach.size(), o); fclose(o); }
    if (z.empty()) { printf("ERGEBNIS: keine Menge der Groesse %d mit Kosten <= %d, also auch keine der Groesse %d mit Kosten <= %d\n", m, tau[m], zn, zt); return 0; }
  }
  printf("ERGEBNIS: es gibt %zu Klassen der Groesse %d mit Kosten <= %d\n", flach.size() / zn, zn, zt);
}
