// Values of nu_3(K_{6,n}) for n = 2, ..., nmax: complete enumeration of all multisets of n types with cost at most (n-1)(n-2)/2, up to symmetry.
//
// Averaging: if a multiset of size n+1 has cost <= n(n-1)/2, then removing the element with the largest cost leaves a multiset of size n with cost
// <= floor( n(n-1)/2 * (n-1)/(n+1) ) = (n-1)(n-2)/2. So all multisets of size n+1 with cost <= n(n-1)/2 are found by adding one type to the
// multisets of size n with cost <= (n-1)(n-2)/2. The construction of de Klerk, Pasechnik and Salazar has cost 3 floor((n-1)(n-2)/6) <= (n-1)(n-2)/2,
// so the least cost in the list for n is the least cost of all multisets of size n.
//
// Good triple: three different types with pairwise cost 0 such that every type has cost at least 3 with them. If a multiset T of size n contains a good triple X,
// then cost(T) >= cost(T - X) + 3(n-3), and 3(n-3) = V(n) - V(n-3) for V(n) = 3 floor((n-1)(n-2)/6). If all multisets in the list for one n contain a good triple,
// then by averaging the same holds for all larger n, and the least cost is V(n) for all larger n if it is V(n) for the three sizes before (Proposition in Section 9).
// The program counts the multisets without a good triple.
//
// Multisets are stored as sorted lists of pairs (type, multiplicity). Input: matrix of costs C and symmetry group G as in enum2.cpp, written by exakt.py.
// Call: enum3 N |G| nmax prefix
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <chrono>
#include <thread>
#include <array>
using namespace std;
typedef uint16_t u16; typedef uint32_t u32;
typedef vector<u32> Ms;                       // entries type * 65536 + multiplicity, sorted
int main(int argc, char** argv) {
  int N = atoi(argv[1]), NG = atoi(argv[2]), nmax = atoi(argv[3]); string pre = argv[4]; int nt = argc > 5 ? atoi(argv[5]) : 2;
  vector<uint8_t> C((size_t)N * N); vector<u16> G((size_t)NG * N);
  FILE* f = fopen((pre + "_C.bin").c_str(), "rb"); if (!f || fread(C.data(), 1, C.size(), f) != C.size()) return 1; fclose(f);
  f = fopen((pre + "_G.bin").c_str(), "rb"); if (!f || fread(G.data(), 2, G.size(), f) != G.size()) return 1; fclose(f);
  for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) if (C[(size_t)a * N + b] != C[(size_t)b * N + a]) return 2;
  // the group must preserve the costs and be closed under composition (it is enough that every element is a cost-preserving permutation: representatives stay valid)
  for (int q = 0; q < NG; q++) { const u16* p = &G[(size_t)q * N]; vector<char> seen(N, 0); for (int a = 0; a < N; a++) { if (p[a] >= N || seen[p[a]]) return 3; seen[p[a]] = 1; }
    for (int a = 0; a < N; a += 1) for (int b = 0; b < N; b++) if (C[(size_t)p[a] * N + p[b]] != C[(size_t)a * N + b]) return 4; }
  auto CC = [&](int a, int b) { return C[(size_t)a * N + b]; }; map<array<int, 3>, bool> memo;
  auto good = [&](int a, int b, int c) { array<int, 3> k = {a, b, c}; auto it = memo.find(k); if (it != memo.end()) return it->second; bool g = true; for (int s = 0; s < N && g; s++) if (CC(a, s) + CC(b, s) + CC(c, s) < 3) g = false; memo[k] = g; return g; };
  vector<Ms> cur; for (int t = 0; t < N; t++) { bool rep = true; for (int q = 0; q < NG; q++) if (G[(size_t)q * N + t] < t) { rep = false; break; } if (rep) cur.push_back({(u32)t << 16 | 1}); }
  printf("n=1: %zu classes of types\n", cur.size()); auto T0 = chrono::steady_clock::now();
  for (int n = 1; n < nmax; n++) {
    int m = n + 1; long bound = (long)(m - 1) * (m - 2) / 2; vector<vector<Ms>> part(nt); vector<map<long, size_t>> dist(nt); vector<size_t> cand(nt, 0);
    auto work = [&](int id) {
      vector<int> g(N); vector<Ms>& out = part[id]; size_t last = 0; Ms v, w, best;
      for (size_t s = id; s < cur.size(); s += nt) {
        const Ms& a = cur[s]; fill(g.begin(), g.end(), 0); long c2 = 0;
        for (u32 x : a) { int t = x >> 16, k = x & 65535; const uint8_t* r = &C[(size_t)t * N]; for (int i = 0; i < N; i++) g[i] += k * r[i]; }
        for (u32 x : a) { int t = x >> 16, k = x & 65535; c2 += (long)k * (g[t] - C[(size_t)t * N + t]); }
        long c = c2 / 2;
        for (int t = 0; t < N; t++) if (c + g[t] <= bound) {
          cand[id]++; v = a; size_t i = 0; while (i < v.size() && (int)(v[i] >> 16) < t) i++;
          if (i < v.size() && (int)(v[i] >> 16) == t) v[i]++; else v.insert(v.begin() + i, (u32)t << 16 | 1);
          bool first = true; w.resize(v.size());
          for (int q = 0; q < NG; q++) {
            const u16* p = &G[(size_t)q * N];
            for (size_t j = 0; j < v.size(); j++) { u32 x = (u32)p[v[j] >> 16] << 16 | (v[j] & 65535); size_t l = j; while (l > 0 && w[l - 1] > x) { w[l] = w[l - 1]; l--; } w[l] = x; }
            if (first || w < best) { best = w; first = false; }
          }
          out.push_back(best);
          if (out.size() > last + 2000000) { sort(out.begin(), out.end()); out.erase(unique(out.begin(), out.end()), out.end()); last = out.size(); }
        }
      }
      sort(out.begin(), out.end()); out.erase(unique(out.begin(), out.end()), out.end());
    };
    vector<thread> th; for (int i = 0; i < nt; i++) th.emplace_back(work, i); for (auto& t : th) t.join();
    vector<Ms> nx; for (auto& p : part) { nx.insert(nx.end(), p.begin(), p.end()); vector<Ms>().swap(p); } sort(nx.begin(), nx.end()); nx.erase(unique(nx.begin(), nx.end()), nx.end());
    size_t ohne = 0; for (const Ms& a : nx) { bool has = false; int k = a.size(); for (int i = 0; i < k && !has; i++) for (int j = i + 1; j < k && !has; j++) if (CC(a[i] >> 16, a[j] >> 16) == 0) for (int l = j + 1; l < k && !has; l++)
      if (CC(a[i] >> 16, a[l] >> 16) == 0 && CC(a[j] >> 16, a[l] >> 16) == 0 && good(a[i] >> 16, a[j] >> 16, a[l] >> 16)) has = true; ohne += !has; }
    map<long, size_t> d; size_t dt = 0; for (const Ms& a : nx) { long c2 = 0; int k = 0; for (u32 x : a) { k += x & 65535; for (u32 y : a) c2 += (long)(x & 65535) * (y & 65535) * C[(size_t)(x >> 16) * N + (y >> 16)]; c2 -= (long)(x & 65535) * C[(size_t)(x >> 16) * N + (x >> 16)]; } if (k != m) return 5; d[c2 / 2]++; dt = max(dt, a.size()); }
    size_t cd = 0; for (size_t x : cand) cd += x; long kps = 3L * ((long)(m - 1) * (m - 2) / 6);
    printf("n=%d least cost %ld construction %ld difference %ld | classes with cost <= %ld: %zu, without good triple: %zu, by cost:", m, d.begin()->first, kps, kps - d.begin()->first, bound, nx.size(), ohne); for (auto& x : d) printf(" %ld:%zu", x.first, x.second);
    printf(" | most different types %zu, candidates %zu, %.0f s\n", dt, cd, chrono::duration<double>(chrono::steady_clock::now() - T0).count()); fflush(stdout); cur.swap(nx);
  }
}
