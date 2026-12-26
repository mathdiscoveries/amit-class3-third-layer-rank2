// Finite computation in Theorem N13 (p = 2, h = 4), Section R13.10 of
// appendix.md. It enumerates every algebra left by Lemmas N13a and N13b and
// searches each one for the splitting required by Lemma N3.
//
// Build:  c++ -O2 -std=c++17 -o h4p2 h4p2.cpp      (GCC or Clang, 64-bit)
// Run:    ./h4p2                     (no input; one thread; well under a minute)
//
// The program compares every count with the expected value in `expected` and
// `expected_size` below, which are the counts printed in the appendix. Exit
// status 0 and a last line "PASS" mean that every count agrees and that every
// algebra has a splitting. Any difference prints a MISMATCH line, then "FAIL",
// and the exit status is 1.
//
// The program is not formally verified. The Lean proof does not use it.
//
// Notation: W = F_2^3 (bit masks), D = F_2^2, and an element of M_{2x3}(F_2)
// is a 6-bit mask r0 | r1 << 3.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <map>
#include <set>
#include <vector>
using namespace std;
typedef uint64_t u64;
static int par(unsigned x) { return __builtin_popcount(x) & 1; }
static int act(int g, int w) { return par(g & 7 & w) | par((g >> 3) & w) << 1; }
struct Sub { vector<int> b; u64 mask; };

static vector<Sub> subspaces(int n) {            // all subspaces of F_2^n
  set<u64> seen; vector<Sub> out;
  out.push_back({{}, 1}); seen.insert(1);
  for (size_t i = 0; i < out.size(); i++)
    for (int v = 1; v < (1 << n); v++) {
      if (out[i].mask >> v & 1) continue;
      u64 m = out[i].mask, k = m;
      for (int x = 0; x < (1 << n); x++) if (m >> x & 1) k |= 1ULL << (x ^ v);
      if (seen.insert(k).second) {
        Sub s = out[i]; s.b.push_back(v); s.mask = k; out.push_back(s);
      }
    }
  return out;
}
static int rk(vector<u64> r) {
  int k = 0;
  for (int c = 0; c < 64; c++) {
    int p = -1;
    for (size_t i = k; i < r.size(); i++) if (r[i] >> c & 1) { p = i; break; }
    if (p < 0) continue;
    swap(r[k], r[p]);
    for (size_t i = 0; i < r.size(); i++)
      if ((int)i != k && (r[i] >> c & 1)) r[i] ^= r[k];
    k++;
  }
  return k;
}
static vector<u64> nullspace(vector<u64> r, int nv) {
  vector<int> piv; int k = 0;
  for (int c = 0; c < nv; c++) {
    int p = -1;
    for (size_t i = k; i < r.size(); i++) if (r[i] >> c & 1) { p = i; break; }
    if (p < 0) continue;
    swap(r[k], r[p]);
    for (size_t i = 0; i < r.size(); i++)
      if ((int)i != k && (r[i] >> c & 1)) r[i] ^= r[k];
    piv.push_back(c); k++;
  }
  vector<u64> out;
  for (int c = 0; c < nv; c++) {
    if (find(piv.begin(), piv.end(), c) != piv.end()) continue;
    u64 v = 1ULL << c;
    for (int i = 0; i < k; i++) if (r[i] >> c & 1) v |= 1ULL << piv[i];
    out.push_back(v);
  }
  return out;
}
static int mul(int g, const int *binv) {         // g * B^{-1}, rows times B^{-1}
  int out = 0;
  for (int r = 0; r < 2; r++) {
    int row = g >> (3 * r) & 7, o = 0;
    for (int i = 0; i < 3; i++) if (row >> i & 1) o ^= binv[i];
    out |= o << (3 * r);
  }
  return out;
}

// Expected counts. A row is one orbit and one value of kappa = dim K.
struct Row { int orbit, mo, kappa, jac; long algebras; };
static const int expected_four = 651, expected_admissible = 623;
static const vector<int> expected_size = {63, 126, 252, 14, 168};
static const vector<Row> expected = {
  {0, 2, 0, 10, 864}, {0, 2, 1, 12, 2832}, {0, 2, 2, 14, 5760},
  {1, 2, 0, 10, 844}, {1, 2, 1, 12, 2784}, {1, 2, 2, 14, 5760},
  {2, 1, 0, 10, 896}, {2, 1, 1, 11, 944},
  {3, 2, 0, 10, 884}, {3, 2, 1, 12, 2880}, {3, 2, 2, 14, 5760},
  {4, 0, 0, 10, 932},
};
static const long expected_total = 31140;
static int bad = 0;
static void check(const char *what, long got, long want) {
  if (got == want) return;
  bad++;
  printf("MISMATCH %s: found %ld, expected %ld\n", what, got, want);
}

int main() {
  vector<Sub> all = subspaces(6), us;
  int four = 0;
  for (auto &s : all) if (s.b.size() == 4) {
    four++;
    int ker = 7; bool ok = true;
    for (int chi = 1; chi < 4; chi++) {
      vector<u64> r;
      for (int g : s.b) {
        int v = 0;
        if (chi & 1) v ^= g & 7;
        if (chi & 2) v ^= g >> 3;
        r.push_back(v);
      }
      if (rk(r) < 2) ok = false;
    }
    bool common = false;
    for (int w = 1; w <= ker; w++) {
      bool z = true;
      for (int g : s.b) if (act(g, w)) z = false;
      if (z) common = true;
    }
    if (ok && !common) us.push_back(s);
  }
  printf("four-dimensional %d, admissible %zu\n", four, us.size());
  check("four-dimensional subspaces", four, expected_four);
  check("admissible subspaces", us.size(), expected_admissible);
  // orbits under GL_2 x GL_3
  map<u64, int> idx; for (size_t i = 0; i < us.size(); i++) idx[us[i].mask] = i;
  vector<int> orb(us.size(), -1); vector<int> reps;
  vector<array<int, 3>> gl3;
  for (int a = 1; a < 8; a++) for (int b = 1; b < 8; b++) for (int c = 1; c < 8; c++)
    if (rk({(u64)a, (u64)b, (u64)c}) == 3) gl3.push_back({a, b, c});
  for (size_t i = 0; i < us.size(); i++) {
    if (orb[i] >= 0) continue;
    int id = reps.size(); reps.push_back(i); int size = 0;
    for (auto &B : gl3) for (int a = 1; a < 4; a++) for (int b = 1; b < 4; b++) {
      if (a == b) continue;
      u64 m = 1; vector<int> im;
      for (int g : us[i].b) {
        int h = mul(g, B.data()), r0 = h & 7, r1 = h >> 3;
        int n0 = (a & 1 ? r0 : 0) ^ (a & 2 ? r1 : 0);
        int n1 = (b & 1 ? r0 : 0) ^ (b & 2 ? r1 : 0);
        im.push_back(n0 | n1 << 3);
      }
      for (int v : im) { u64 k = m; for (int x = 0; x < 64; x++) if (m >> x & 1) k |= 1ULL << (x ^ v); m = k; }
      int j = idx.at(m);
      if (orb[j] < 0) { orb[j] = id; size++; }
    }
    printf("orbit %d size %d\n", id, size);
    check("orbit size", size, id < (int)expected_size.size() ? expected_size[id] : -1);
  }
  check("number of orbits", reps.size(), expected_size.size());
  long total = 0, split = 0; size_t row = 0;
  for (size_t o = 0; o < reps.size(); o++) {
    const vector<int> &U = us[reps[o]].b;
    // m_o from its definition: b in Hom(V_0, W), 12 unknowns
    vector<u64> eq;
    for (int a = 0; a < 4; a++) for (int c = a + 1; c < 4; c++) for (int r = 0; r < 2; r++) {
      u64 e = 0;
      for (int k = 0; k < 3; k++) {
        if (U[a] >> (3 * r + k) & 1) e ^= 1ULL << (3 * c + k);
        if (U[c] >> (3 * r + k) & 1) e ^= 1ULL << (3 * a + k);
      }
      eq.push_back(e);
    }
    int mo = 12 - rk(eq);
    for (int kap = 0; kap <= mo; kap++) {
      int n = 4 + kap; vector<int> G(n, 0);
      for (int i = 0; i < 4; i++) G[i] = U[i];
      int id[6][6], np = 0;
      for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) id[i][j] = id[j][i] = np++;
      vector<u64> E;
      for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int l = j + 1; l < n; l++)
        for (int r = 0; r < 2; r++) {
          u64 e = 0;
          for (int k = 0; k < 3; k++) {
            if (G[l] >> (3 * r + k) & 1) e ^= 1ULL << (3 * id[i][j] + k);
            if (G[i] >> (3 * r + k) & 1) e ^= 1ULL << (3 * id[j][l] + k);
            if (G[j] >> (3 * r + k) & 1) e ^= 1ULL << (3 * id[i][l] + k);
          }
          E.push_back(e);
        }
      vector<u64> N = nullspace(E, 3 * np);
      vector<Sub> sub = subspaces(n);
      long cnt = 0, good = 0; u64 cur = 0;
      vector<int> Gv(1 << n, 0);
      for (int v = 0; v < (1 << n); v++) for (int i = 0; i < n; i++) if (v >> i & 1) Gv[v] ^= G[i];
      vector<vector<uint8_t>> B(1 << n, vector<uint8_t>(1 << n));
      for (u64 t = 0; t < (1ULL << N.size()); t++) {
        if (t) cur ^= N[__builtin_ctzll(t)];     // Gray code
        int bas[6][6] = {};
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) bas[i][j] = bas[j][i] = cur >> (3 * id[i][j]) & 7;
        vector<u64> im;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) im.push_back(bas[i][j]);
        if (rk(im) < 3) continue;
        for (int x = 0; x < (1 << n); x++) for (int y = 0; y < (1 << n); y++) {
          int v = 0;
          for (int i = 0; i < n; i++) if (x >> i & 1) for (int j = 0; j < n; j++) if (y >> j & 1) v ^= bas[i][j];
          B[x][y] = v;
        }
        bool k0 = false;
        for (int x = 1; x < (1 << n); x++) {
          if (Gv[x]) continue;
          bool z = true;
          for (int y = 0; y < (1 << n); y++) if (B[x][y]) z = false;
          if (z) k0 = true;
        }
        if (k0) continue;
        cnt++;
        vector<int> T, S;
        for (size_t q = 0; q < sub.size(); q++) {
          int img = 0; const vector<int> &b = sub[q].b;   // bit set of values
          for (size_t i = 0; i < b.size(); i++) for (size_t j = i + 1; j < b.size(); j++)
            for (int c : b) img |= 1 << act(Gv[c], B[b[i]][b[j]]);
          img &= ~1;
          if (!img) T.push_back(q);
          if (!(img & (img - 1))) S.push_back(q);
        }
        bool ok = false;
        for (int s : S) { for (int q : T)
            if (sub[s].b.size() + sub[q].b.size() == (size_t)n && (sub[s].mask & sub[q].mask) == 1) { ok = true; break; }
          if (ok) break; }
        good += ok;
      }
      printf("orbit %zu m_o %d kappa %d dim Jac %zu split %ld / %ld\n", o, mo, kap, N.size(), good, cnt);
      const Row want = row < expected.size() ? expected[row] : Row{-1, -1, -1, -1, -1};
      row++;
      check("orbit", o, want.orbit);
      check("m_o", mo, want.mo);
      check("kappa", kap, want.kappa);
      check("dim Jac", N.size(), want.jac);
      check("algebras", cnt, want.algebras);
      check("algebras with a splitting", good, want.algebras);
      total += cnt; split += good;
    }
  }
  printf("total split %ld / %ld\n", split, total);
  check("number of rows", row, expected.size());
  check("total algebras", total, expected_total);
  check("total with a splitting", split, expected_total);
  if (bad) printf("FAIL: %d mismatches\n", bad); else printf("PASS\n");
  return bad ? 1 : 0;
}
