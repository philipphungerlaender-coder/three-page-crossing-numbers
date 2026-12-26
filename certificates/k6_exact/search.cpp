// Runs the two searches of BookCrossing/K6/Exact/Search.lean outside of Lean, with the same rules and the same order.
// Input:  costs.bin (4374 x 4374 bytes), ranks.bin (4374 x uint16)
// Output: sets.txt   the sets with energy -1 at which the first search stops, with the number of sets in the second search
//         costs1.txt rank, first element, second element, estimated time of the kernel in ms
// g++ -O3 -march=native -o search search.cpp
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;

const int N = 4374, RANKS = 70;
typedef bitset<N> Set;
typedef vector<int> List;
static uint8_t C[N][N];
static uint16_t rnk[N];
Set treated;  // types with smaller rank
double ms = 0;
long sets1 = 0, steps1 = 0, sets2 = 0, steps2 = 0;
int largest1 = 0, largest2 = 0, digit = 0;
map<List, long> stops;

void fail(const char* s) { printf("search fails: %s\n", s); exit(1); }
int least(int n) {  // least possible energy
  return n <= 2 ? 1 : n == 3 ? 0 : n <= 6 ? -1 : n <= 8 ? 0 : n <= 11 ? -1 : n <= 18 ? 0 : n % 3 ? 1 : 0;
}

// all types have cost at least 3 with a, b, c together
bool good(int a, int b, int c) {
  static unordered_map<uint64_t, bool> memo;
  int v[3] = {a, b, c};
  sort(v, v + 3);
  uint64_t key = ((uint64_t)v[0] * N + v[1]) * N + v[2];
  auto it = memo.find(key);
  if (it != memo.end()) return it->second;
  bool g = true;
  for (int s = 0; s < N && g; s++) g = C[a][s] + C[b][s] + C[c][s] >= 3;
  return memo[key] = g;
}

// the elements of S (last one first) can be added to {s} such that the energy stays at most 1; e = energy + 1
bool reorder(const List& S, int s) {
  List rest(S.rbegin(), S.rend()), cur = {s};
  int e = 2, k = 1;
  while (!rest.empty()) {
    size_t i = 0;
    int x = 0;
    for (; i < rest.size(); i++) {
      x = e + 1;
      for (int t : cur) x += C[t][rest[i]];
      ms += 0.04;
      if (x <= k + 2) break;
    }
    if (i == rest.size() || x < k) return false;
    cur.push_back(rest[i]);
    e = x - k++;
    List next(rest.rend() - i, rest.rend());
    next.insert(next.end(), rest.begin() + i + 1, rest.end());
    rest = next;
    ms += 0.05;
  }
  return true;
}

// removing elements of greatest cost leads to a set with negative energy
bool negative_subset(List S, const uint16_t* g, int energy) {
  reverse(S.begin(), S.end());
  vector<int> c(S.size());
  for (size_t i = 0; i < S.size(); i++) c[i] = g[S[i]] - C[S[i]][S[i]];
  while (S.size() > 1) {
    size_t i = max_element(c.begin(), c.end()) - c.begin();
    int t = S[i];
    energy += (int)S.size() - 2 - c[i];
    ms += 0.05 * S.size();
    // the elements in front of t are put back in reversed order, as in Lean
    List S2, c2;
    for (size_t q = i; q-- > 0;) S2.push_back(S[q]), c2.push_back(c[q] - C[t][S[q]]);
    for (size_t q = i + 1; q < S.size(); q++) S2.push_back(S[q]), c2.push_back(c[q] - C[t][S[q]]);
    S = S2, c = c2;
    if (energy < 0) return true;
  }
  return false;
}

// first search: children of S; g sum of rows, e = energy + 1, acc: types that were not yet treated here
void first(List& S, const uint16_t* g, int e, Set acc, bool top, int root) {
  int j = S.size();
  sets1++;
  largest1 = max(largest1, j);
  Set cand;
  for (int s = 0; s < N; s++) cand[s] = g[s] <= j + 1 - e;
  Set W = cand & acc;
  acc |= ~cand;
  vector<uint16_t> h(N);
  for (int phase = 0; phase < 2; phase++) {
    Set V = phase == 0 ? W & treated : W & ~treated;
    for (int s = V._Find_first(); s < N; s = V._Find_next(s)) {
      if (top) ms = 0.3;
      steps1++;
      ms += 0.08;
      int e2 = e + 1 + g[s] - j;
      if (e2 < 0) fail("energy below -1");
      bool done = phase == 0 && !top && reorder(S, s);
      if (!done) {
        ms += 0.1;
        Set W2 = acc;
        for (int i = 0; i < N; i++) {
          h[i] = g[i] + C[s][i];
          digit = max(digit, (int)h[i]);
          if (h[i] > j + 2 - e2) W2[i] = 0;
        }
        done = W2.none() && e2 == 2;
      }
      if (!done) {
        ms += 0.02 * j;
        for (int a = j - 1; a >= 0 && !done; a--)
          if (!C[S[a]][s])
            for (int b = a - 1; b >= 0 && !done; b--)
              if (!C[S[b]][s]) {
                ms += 0.03;
                if (!C[S[a]][S[b]]) ms += 0.04, done = good(S[a], S[b], s);
              }
      }
      if (!done && j >= 4)
        for (int t : S) {
          ms += 0.03;
          if (h[t] - C[t][t] >= e2 + j - 1) done = true;
        }
      if (!done) {
        S.push_back(s);
        if (e2 == 0) {
          ms += 8;
          List P = S;
          sort(P.begin(), P.end());
          stops[P]++;
        } else {
          bool stop = false;
          if (e2 == 1) {  // energy 0
            if (j < 2) fail("size");
            if (j > 8) {
              stop = negative_subset(S, h.data(), 0);
              if (!stop) fail("no negative subset");
            } else if (j % 3 != 2) ms += 0.8;
          }
          if (!stop) {
            vector<uint16_t> h2 = h;
            first(S, h2.data(), e2, acc, false, root);
          }
        }
        S.pop_back();
      }
      acc[s] = 0;
      if (top) {
        static FILE* f = fopen("costs1.txt", "w");
        fprintf(f, "%d %d %d %.2f\n", rnk[root], root, s, ms);
        fflush(f);
      }
    }
  }
}

// second search: sets that contain P (the first k elements of S)
void second(List& S, int k, const uint16_t* g, int e, int d) {
  int j = S.size();
  sets2++;
  largest2 = max(largest2, j);
  if (e - 1 < least(j)) fail("energy too small");
  vector<uint16_t> h(N);
  for (int s = 0; s < N; s++) {
    digit = max(digit, (int)g[s]);
    if (g[s] < d || g[s] > j + 1 - e) continue;
    steps2++;
    bool ok = true;
    for (int i = k; i < j && ok; i++) {
      int t = S[i], c = g[t] + C[s][t] - C[t][t];
      ok = c < g[s] || (c == g[s] && t <= s);
    }
    if (!ok) continue;
    int e2 = e + 1 + g[s] - j;
    if (e2 < 0 || g[s] == 0) fail("second search");
    for (int i = 0; i < N; i++) h[i] = g[i] + C[s][i];
    S.push_back(s);
    vector<uint16_t> h2 = h;
    second(S, k, h2.data(), e2, g[s]);
    S.pop_back();
  }
}

template <class T> void load(const char* name, T* data, size_t n) {
  FILE* f = fopen(name, "rb");
  if (!f || fread(data, sizeof(T), n, f) != n) { printf("cannot read %s\n", name); exit(1); }
  fclose(f);
}

int main() {
  load("costs.bin", &C[0][0], (size_t)N * N);
  load("ranks.bin", rnk, N);
  for (int r = 0; r < RANKS; r++) {
    int x = 0;
    while (rnk[x] != r) x++;
    vector<uint16_t> g(C[x], C[x] + N);
    Set zero, acc;
    for (int s = 0; s < N; s++) zero[s] = !C[x][s];
    acc.set();
    acc &= ~(zero & treated);  // these pairs were treated with the other element first
    List S = {x};
    first(S, g.data(), 2, acc, true, x);
    for (int t = 0; t < N; t++)
      if (rnk[t] == r) treated[t] = 1;
  }
  FILE* f = fopen("sets.txt", "w");
  for (auto& [P, count] : stops) {
    List S = P;
    vector<uint16_t> g(N);
    for (int t : P)
      for (int s = 0; s < N; s++) g[s] += C[t][s];
    long before = sets2;
    second(S, P.size(), g.data(), 0, 0);
    fprintf(f, "%ld", sets2 - before);
    for (int t : P) fprintf(f, " %d", t);
    fprintf(f, "\n");
  }
  fclose(f);
  printf("first search:  %ld sets, %ld steps, largest set %d, %zu sets with energy -1\n", sets1, steps1, largest1, stops.size());
  printf("second search: %ld sets, %ld steps, largest set %d\n", sets2, steps2, largest2);
  printf("largest digit: %d\n", digit);
}
