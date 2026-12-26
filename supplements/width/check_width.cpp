// Adaptive OR testing on 26 items, with exactly 8 defective.
// C++20. No input files, precomputed bounds, or random choices.
// For the seven upper checks, true proves solvability.
// For the lower check, false proves impossibility.
// A local search limit is resolved against the desired answer in both modes.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <utility>
#include <vector>

using namespace std;
using Mask = uint32_t;
using Rows = vector<Mask>;
using Word = uint64_t;
constexpr int N = 26;
constexpr int width = 3;
bool upper = false;
long long large_states = 0, small_states = 0, cutoffs = 0, pairs = 0;

Mask low(Mask x) { return x & -x; }

// Each column names the candidates that contain one item. Testing up to
// three items forms the union of up to three columns. The two small caches
// store full masks. A collision can only evict an entry.
struct Small {
    Word cols[N] = {};
    int remaining = 350;
    Word failed[7][32] = {};

    bool solve(Word m, int h) {
        int z = popcount(m);
        if (z <= h + 1) return true;
        if (z > (1 << h)) return false;
        if (h == 2) {
            // Four candidates. A 2 + 2 split is necessary and sufficient.
            Word single = 0;
            for (Word c : cols) {
                Word b = c & m;
                if (popcount(b) == 2) return true;
                if (popcount(b) == 1) {
                    if (single && single != b) return true;
                    single = b;
                }
            }
            return false;
        }
        Word& loss = failed[h][(m * 0x9e3779b97f4a7c15ULL) >> 59];
        if (loss == m) return false;
        if (--remaining < 0) return !upper;
        int half = 1 << (h - 1), k = 0;
        Word a[N];
        for (Word c : cols) {
            c &= m;
            if (c && c != m && popcount(c) <= half && find(a,a+k,c) == a+k)
                a[k++] = c;
        }
        Word tried[64] = {};
        auto visit = [&](auto&& self, Word x, int start, int left) -> bool {
            for (int i = start; i < k; ++i) {
                if (remaining < 0) return !upper;
                Word y = x | a[i];
                int j = popcount(y);
                if (y == x || j > half) continue;
                Word& was = tried[(y * 0x9e3779b97f4a7c15ULL) >> 58];
                if (z - j <= half && was != y) {
                    was = y;
                    if (j * 2 >= z) {
                        // Failure on the positive side also rules out
                        // all larger unions containing this one.
                        if (!solve(y,h-1)) continue;
                        if (solve(m ^ y,h-1)) return true;
                    } else if (solve(m ^ y,h-1) && solve(y,h-1)) return true;
                }
                if (left > 1 && j < half && self(self,y,i+1,left-1)) return true;
            }
            return false;
        };
        if (visit(visit,0,0,width)) return true;
        loss = m;
        return false;
    }
};

struct Bounds { int lo = -1, hi = 99; };
map<Rows,Bounds> table;

// An ordering of the pools is chosen for speed. The key preserves all
// incidence columns with their multiplicities, including the zero column.
// It may miss isomorphisms but cannot identify nonisomorphic states.
Rows signature(Rows edges, Mask u, int d, Rows& cells) {
    array<Mask,N> inc{};
    vector<pair<Mask,Mask>> rank;
    for (Mask x : edges) {
        Mask a = 0;
        for (Mask y : edges) a += (popcount(y) == 2 ? 1 : 128) * popcount(y & x);
        rank.emplace_back(a,x);
    }
    sort(rank.begin(),rank.end());
    for (int i = 0; i < int(edges.size()); ++i) edges[i] = rank[i].second;
    for (unsigned i = 0; i < edges.size(); ++i)
        for (Mask b = edges[i]; b; b &= b-1) inc[countr_zero(b)] |= 1u << i;
    Rows sorted;
    for (Mask b = u; b; b &= b-1)
        sorted.push_back((inc[countr_zero(b)] << 5) | countr_zero(b));
    sort(sorted.begin(),sorted.end());
    Rows key = {Mask(d)};
    for (int i = 0; i < int(sorted.size());) {
        int j = i;
        Mask cell = 0;
        while (j < int(sorted.size()) && (sorted[j] >> 5) == (sorted[i] >> 5))
            cell |= 1u << (sorted[j++] & 31);
        cells.push_back(cell);
        key.push_back((sorted[i] & ~31u) + Mask(j-i));
        i = j;
    }
    return key;
}

Rows subset(const Rows& f, Mask q, bool positive) {
    Rows r;
    r.reserve(f.size());
    for (Mask x : f) if (bool(x & q) == positive) r.push_back(x);
    return r;
}

bool solve(const Rows& f, Rows p, int h) {
    int z = int(f.size());
    if (z <= h + 1) return true;  // A distinguishing singleton eliminates a candidate.
    if (z > (1 << h)) return false;
    Mask u = 0, definite = ~Mask(0);
    for (Mask x : f) { u |= x; definite &= x; }
    u ^= definite;
    int n = popcount(u), d = popcount(f.front() & u);
    if (h >= n-1 || h >= (n+3*d)/2-1) return true;  // Singleton or pair testing.

    // Remove fixed coordinates and redundant positive pools.
    for (Mask& x : p) x = (x & definite) ? 0 : x & u;
    sort(p.begin(),p.end());
    Rows e;
    for (Mask x : p)
        if (x && none_of(e.begin(),e.end(),[&](Mask y){ return (x & y) == y; }))
            e.push_back(x);
    for (Mask x : e) {
        if (popcount(x) == 2 && none_of(e.begin(),e.end(),
                [&](Mask y){ return y != x && (x & y); })) {
            // Isolated positive pair. Charge one test and retain the
            // branch in which the first member is defective.
            ++pairs;
            return solve(subset(f,low(x),true),e,h-1);
        }
    }
    Rows cells;
    auto& memo = table[signature(e,u,d,cells)];
    if (h <= memo.lo) return false;
    if (h >= memo.hi) return true;
    if (h <= 6) {
        Small s;
        ++small_states;
        for (int i = 0; i < z; ++i)
            for (Mask b = f[i]; b; b &= b-1)
                s.cols[countr_zero(b)] |= Word(1) << i;
        bool ans = s.solve(~Word(0) >> (64-z),h);
        cutoffs += s.remaining < 0;
        (ans ? memo.hi : memo.lo) = h;
        return ans;
    }

    ++large_states;
    int half = 1 << (h-1);
    vector<array<int,4>> tests;
    // Take a prefix of each class. Truncate pools at n-h items since
    // the resulting negative branch can finish with singleton tests.
    auto enumerate = [&](auto&& self, int start, Mask q, int count) -> void {
        for (int i = start; i < int(cells.size()); ++i) {
            Mask r = q;
            int k = count;
            for (Mask a = cells[i]; a && k < width && k < n-h; a &= a-1) {
                r |= low(a);
                ++k;
                int no = 0;
                for (Mask x : f) no += !(x & r);
                if (no < max(1,z-half)) break;
                if (no <= half && no < z)
                    tests.push_back({abs(z-2*no),k,int(r),no});
                self(self,i+1,r,k);
            }
        }
    };
    enumerate(enumerate,0,0,0);
    sort(tests.begin(),tests.end());

    // A failed negative branch excludes subsets. A failed positive
    // branch excludes supersets. In each case the failed family persists.
    Rows fail0, fail1;
    for (auto [gap,k,mask,no] : tests) {
        Mask q = Mask(mask);
        if (any_of(fail0.begin(),fail0.end(),[&](Mask t){return (q & t) == q;}))
            continue;
        if (any_of(fail1.begin(),fail1.end(),[&](Mask t){return (q & t) == t;}))
            continue;
        auto child = [&](bool positive) {
            Rows next = e;
            if (positive) next.push_back(q);
            if (solve(subset(f,q,positive),next,h-1)) return true;
            (positive ? fail1 : fail0).push_back(q);
            return false;
        };
        bool pos = 200 * no < 77 * z;  // Search order only.
        if (child(pos) && child(!pos)) {
            memo.hi = h;
            return true;
        }
    }
    memo.lo = h;
    return false;
}

void generate(Rows& f, Mask u, Mask fixed, int d) {
    if (!d) { f.push_back(fixed); return; }
    for (; popcount(u) >= d; u &= u-1)
        generate(f,u ^ low(u),fixed | low(u),d-1);
}

void stats() {
    printf("large=%lld small=%lld cutoff=%lld isolated=%lld\n",
           large_states,small_states,cutoffs,pairs);
}

int main() {
    Rows all;
    generate(all,(1u << N)-1,0,8);
    if (all.size() != 1562275) return 2;
    upper = true;
    Rows f = all, p;
    // Five disjoint triples and one disjoint quadruple. A negative
    // answer ends this opening and leaves a problem of width three.
    for (int k = 0; k <= 6; ++k) {
        Mask q = k < 5 ? (7u << (3*k)) : (15u << 15);
        Rows cases = k == 6 ? f : subset(f,q,false);
        int h = 22 - min(k,5);
        if (!solve(cases,p,h)) { puts("Upper bound inconclusive"); return 1; }
        printf("k=%d candidates=%zu height=%d OK\n",k,cases.size(),h);
        if (k != 6) { p.push_back(q); f = subset(f,q,true); }
    }
    stats();
    table.clear();
    large_states = small_states = cutoffs = pairs = 0;
    upper = false;
    if (solve(all,{},23)) { puts("Lower bound inconclusive"); return 1; }
    stats();
    puts("Height 23 on (26,8) with pool size at most four requires and admits one four-item node.");
}
