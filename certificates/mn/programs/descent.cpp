// Small changes of integer matrices V_b such that the equations  sum of C * (V_b V_b^T)_pq = right-hand side  hold with a small error, used by rounding.py: coordinate descent for the weighted sum of squares.
//   g++ -O3 -march=native -shared -fPIC descent.cpp -o descent.so
#include <cstdint>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
// nb blocks; block b has k[b] rows and r[b] columns and starts at ov[b] in v (values) and dv (changes so far, at most `limit` in absolute value).
// The entries (equation K, column index Q, coefficient C) of row p of block b have the numbers ptr[ptr0[b] + p] to ptr[ptr0[b] + p + 1] - 1. rest: right-hand side minus left-hand side of the nT equations, w: weights
extern "C" double descent(int64_t nb, const int64_t* k, const int64_t* r, const int64_t* ov, int64_t* v, int64_t* dv, const int64_t* ptr0, const int64_t* ptr, const int32_t* K, const int32_t* Q, const int64_t* C,
                          const double* w, int64_t nT, int64_t* rest, int64_t limit, int64_t rounds, int64_t seed) {
  std::mt19937_64 rng(seed); std::vector<std::pair<int32_t, int32_t>> L;
  for (int64_t b = 0; b < nb; b++) for (int64_t p = 0; p < k[b]; p++) { int64_t a = ptr0[b] + p; if (ptr[a + 1] > ptr[a]) L.push_back({(int32_t)b, (int32_t)p}); }
  std::vector<double> d(nT, 0.0), e(nT, 0.0); std::vector<int32_t> touched; double f = 0; for (int64_t i = 0; i < nT; i++) f += w[i]*(double)rest[i]*(double)rest[i];
  for (int64_t rd = 0; rd < rounds; rd++) { std::shuffle(L.begin(), L.end(), rng); int64_t changes = 0;
    for (auto& bp : L) { int64_t b = bp.first, p = bp.second, a = ptr0[b] + p, R = r[b]; int64_t *vb = v + ov[b], *db = dv + ov[b];
      for (int64_t j = 0; j < R; j++) { touched.clear();
        // changing this entry by m changes equation i by m d[i] + m^2 e[i]
        for (int64_t t = ptr[a]; t < ptr[a + 1]; t++) { int32_t i = K[t]; if (d[i] == 0.0 && e[i] == 0.0) touched.push_back(i);
          if (Q[t] == p) { d[i] += 2.0*C[t]*vb[p*R + j]; e[i] += C[t]; } else d[i] += (double)C[t]*vb[Q[t]*R + j];
          if (d[i] == 0.0 && e[i] == 0.0) e[i] = 1e-300; }
        auto change = [&](int32_t i, int64_t m) { return m*d[i] + (double)m*m*(std::fabs(e[i]) < 0.5 ? 0.0 : e[i]); };
        double A = 0, B = 0; for (int32_t i : touched) { A += w[i]*d[i]*d[i]; B += w[i]*d[i]*(double)rest[i]; }
        if (A > 0) { int64_t m = (int64_t)std::llround(B/A), old = db[p*R + j]; m = std::max(-limit - old, std::min(limit - old, m));
          if (m != 0) { double g = 0; for (int32_t i : touched) { double q = rest[i] - change(i, m); g += w[i]*(q*q - (double)rest[i]*rest[i]); }
            if (g < 0) { for (int32_t i : touched) rest[i] -= (int64_t)std::llround(change(i, m)); vb[p*R + j] += m; db[p*R + j] += m; f += g; changes++; } } }
        for (int32_t i : touched) { d[i] = 0; e[i] = 0; } } }
    if (changes == 0) break; }
  return f;
}
