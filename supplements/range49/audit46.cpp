// Independent replay of the 46-item certificate. C++17 with __int128.
// Usage: audit46 proof46.cert [targets.txt]
// Without targets, prove the full root directly after validating every hint.
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Rows = vector<Mask>;
using IDs = vector<int>;
using Int = int64_t;
using Wide = __int128;
constexpr int D = 15, N = 46;
constexpr Int unit = Int(1) << 30;
using Poly = array<Int, D + 1>;
using Weights = array<Wide, D + 1>;
using Table = array<Weights, D + 1>;
constexpr Mask all(int n) {
    return (Mask(1) << n) - 1;
}
int bits(Mask x) {
    return __builtin_popcountll(x);
}
Mask low(Mask x) {
    return x & -x;
}
void require(bool ok, const char *msg) {
    if (!ok)
        throw runtime_error(msg);
}
template <class A> auto get(const A &a, int j) {
    return j < 0 ? 0 : a[j];
}
struct Hash {
    template <class T> size_t operator()(const vector<T> &key) const {
        uint64_t v = key.size();
        for (auto x : key)
            v ^= x + 0x9e3779b97f4a7c15ULL + (v << 6) + (v >> 2);
        return v;
    }
};
Poly C[N + 1], triples[D + 1];
Poly times(const Poly &a, const Poly &b, int d = D) {
    Poly z{};
    for (int i = 0; i <= d; ++i)
        if (a[i])
            for (int j = 0; j <= d - i; ++j)
                z[i + j] += a[i] * b[j];
    return z;
}
Int parity(const Poly &a, int d) {
    Int v = 0;
    for (; d >= 0; d -= 2)
        v += a[d];
    return v;
}
Wide dot(const Poly &a, const Weights &b, int d) {
    Wide v = 0;
    for (int i = 0; i <= d; ++i)
        v += a[i] * b[d - i];
    return v;
}
Weights product(const Weights &a, const Weights &b, int d) {
    Weights z{};
    for (int i = 0; i <= d; ++i)
        if (a[i])
            for (int j = 0; j <= d - i; ++j)
                z[i + j] += a[i] * b[j];
    for (Wide &v : z)
        v /= unit;
    return z;
}

// These prices are inputs only. All checks below apply separately to each row.
static constexpr int directSchedules[][15] = {
    {0, 13, 7, 6, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4},
    {0, 13, 7, 6, 6, 6, 14, 12, 26, 26, 26, 26, 26, 26, 26},
    {0, 13, 9, 9, 12, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20},
    {1, 13, 15, 13, 22, 16, 22, 22, 22, 22, 22, 22, 22, 22, 22},
    {0, 13, 6, 5, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3},
    {0, 13, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5},
    {0, 13, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5},
    {0, 13, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6},
    {0, 13, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5},
    {0, 13, 6, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4},
    {0, 13, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4},
    {0, 13, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4},
    {0, 13, 5, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3},
    {0, 13, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3},
    {0, 13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4},
    {0, 13, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3},
    {0, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3},
    {0, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2},
    {0, 13, 8, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6},
    {0, 13, 8, 8, 8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10},
    {0, 13, 8, 8, 10, 14, 18, 18, 18, 18, 18, 18, 18, 18, 18},
    {0, 13, 9, 8, 10, 15, 20, 25, 30, 30, 30, 30, 30, 30, 30},
    {0, 13, 10, 10, 13, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24},
    {0, 13, 12, 13, 18, 24, 27, 27, 27, 27, 27, 27, 27, 27, 27},
    {0, 13, 14, 16, 20, 28, 32, 32, 32, 32, 32, 32, 32, 32, 32},
    {0, 13, 16, 19, 25, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32},
    {0, 13, 20, 20, 31, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38},
    {0, 13, 23, 28, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34},
    {0, 13, 33, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {0, 13, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {0, 10, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6},
    {0, 10, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5},
    {0, 10, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4},
    {0, 8, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5},
    {0, 8, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4},
    {0, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4},
    {1, 13, 12, 18, 25, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30},
    {2, 13, 12, 16, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26},
    {3, 13, 15, 23, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34},
    {4, 13, 20, 25, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31},
    {5, 13, 22, 30, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {6, 13, 24, 34, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {8, 13, 29, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {10, 13, 30, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13},
    {13, 16, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20},
    {13, 20, 27, 34, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {13, 24, 31, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {13, 27, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {13, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {14, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {1, 13, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {3, 13, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
    {6, 13, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40},
};
vector<Weights> prices[D + 1];
bool direct(const Poly &p, int k, int d, Wide limit) {
    for (const auto &row : prices[k])
        if (dot(p, row, d) > limit)
            return true;
    return false;
}
Table simple[4], star;
void init() {
    for (int i = 0; i <= N; ++i) {
        C[i][0] = 1;
        if (i)
            for (int j = 1; j <= D; ++j)
                C[i][j] = C[i - 1][j - 1] + C[i - 1][j];
    }
    triples[0][0] = 1;
    for (int k = 1; k <= D; k++)
        triples[k] = times(triples[k - 1], Poly{0, 3, 3, 1});
    for (const auto &schedule : directSchedules) {
        Table w{};
        for (int j = 0; j <= D; j += 2)
            w[0][j] = unit;
        for (int k = 1; k <= D; k++) {
            const int e = schedule[k - 1];
            require(0 <= e && e <= 40, "bad price");
            const auto &p = w[k - 1];
            auto &r = w[k];
            Weights x{}, y{}, cap{};
            for (int j = 0; j <= D; ++j) {
                Wide a = get(p, j - 1), b = get(p, j - 2), c = get(p, j - 3);
                x[j] = (40 + e) * (3 * a + 3 * b + c);
                y[j] = (40 + e) * (a + 2 * b + c) + (80 - 2 * e) * (a + b);
                cap[j] = 160 * (a + b);
                if (k >= 2) {
                    Wide cross = 0;
                    for (int l = 2; l <= 6; l++)
                        cross += get(w[k - 2], j - l) * Poly{0, 0, 5, 14, 14, 6, 1}[l];
                    cap[j] = min(cap[j], 80 * cross);
                }
                r[j] = min({x[j], cap[j], y[j] + get(x, j - 1) - 40 * get(r, j - 1)}) / 40;
            }
            // Verify the nonnegative fixed-point rows as feasible inequalities.
            // The carry inequality includes the previously rounded entry.
            for (int j = 0; j <= D; j++) {
                require(r[j] >= 0 && 40 * r[j] <= x[j] && 40 * r[j] <= cap[j],
                        "invalid direct bound");
                require(40 * (r[j] + get(r, j - 1)) <= y[j] + get(x, j - 1), "invalid carry");
                Int raw = parity(triples[k], j);
                if (raw <= 2)
                    require(r[j] <= unit * Wide(raw), "invalid small-height bound");
            }
            auto &list = prices[k];
            if (find(list.begin(), list.end(), r) == list.end())
                list.push_back(r);
        }
    }
    int es[] = {0, 54, 75, 95};
    for (int q = 0; q < 4; q++) {
        int e = es[q];
        simple[q][0][0] = unit;
        for (int k = 1; k <= D; k++)
            for (int j = k; j <= min(D, 3 * k); j++) {
                const auto &prev = simple[q][k - 1];
                Wide a = get(prev, j - 1), b = get(prev, j - 2), c = get(prev, j - 3);
                Wide r = min((1000 + e) * (3 * a + 3 * b + c),
                             (3000 - e) * a + 4000 * b + (1000 + e) * c) /
                         1000;
                if (!e)
                    r = unit * Wide(triples[k][j]);
                simple[q][k][j] = (j == 3 * k ? unit : r);
            }
    }
    star[0][0] = unit;
    for (int k = 1; k <= D / 3; k++)
        for (int j = 3 * k; j <= min(D, 6 * k); j++) {
            const auto &prev = star[k - 1];
            Wide a = get(prev, j - 3), b = get(prev, j - 4), c = get(prev, j - 5),
                 d = get(prev, j - 6);
            Wide r = min({1333 * (7 * a + 12 * b + 6 * c + d),
                          6667 * a + 16000 * b + 9333 * c + 1333 * d,
                          8000 * a + 16000 * b + 8000 * c + 1333 * d}) /
                     1000;
            star[k][j] = (j == 6 * k ? unit : r);
        }
}

// Return the polynomial counting sets avoiding q and meeting each row.
// Branch on the first pool. Subtract assignments avoiding that entire pool.
Poly count_sets(const Rows &rows, int n, Mask q) {
    array<Int, N + 1> freq{};
    auto recurse = [&](auto &&go, size_t i, Mask left, int sign) -> void {
        if (i == rows.size()) {
            freq[bits(left)] += sign;
            return;
        }
        if (!(left & rows[i]))
            return;
        go(go, i + 1, left, sign);
        go(go, i + 1, left & ~rows[i], -sign);
    };
    recurse(recurse, 0, all(n) & ~q, 1);
    Poly p{};
    for (int j = 0; j <= min(n, D); j++) {
        Wide z = 0;
        for (int i = j; i <= n; i++)
            z += Wide(freq[i]) * C[i][j];
        require(0 <= z && z <= C[n][j], "bad polynomial");
        p[j] = Int(z);
    }
    return p;
}

// Relabel densely, without any canonical-order assumption.
Rows dense(const Rows &p) {
    Rows z(p.size());
    Mask u = 0;
    for (auto a : p)
        u |= a;
    for (Mask b = 1; u; u -= low(u), b *= 2)
        for (size_t i = 0; i < p.size(); i++)
            if (p[i] & low(u))
                z[i] |= b;
    sort(z.begin(), z.end());
    return z;
}
Mask support(const Rows &p) {
    Mask u = 0;
    for (auto a : p)
        u |= a;
    return u;
}
struct Component {
    Rows rows, cells;
    int n;
    Poly p;
    bool isStar = false, cycle = false, o = false;
    unordered_map<Mask, Poly> no;
    Component(Rows r) : rows(std::move(r)), n(bits(support(rows))), p(count_sets(rows, n, 0)) {
        require(support(rows) == all(n), "sparse component");
        map<Mask, Mask> blocks;
        for (int j = 0; j < n; j++) {
            Mask incidence = 0;
            for (size_t i = 0; i < rows.size(); i++)
                if ((rows[i] >> j) & 1)
                    incidence |= Mask(1) << i;
            blocks[incidence] |= Mask(1) << j;
        }
        for (auto x : blocks)
            cells.push_back(x.second);
        Rows pairs, threes;
        for (auto a : rows) {
            if (bits(a) == 2)
                pairs.push_back(a);
            if (bits(a) == 3)
                threes.push_back(a);
        }
        if (n == 6 && pairs.size() == 3 && threes.size() == 1 && rows.size() == 4 &&
            support(pairs) == all(6)) {
            isStar = all_of(pairs.begin(), pairs.end(),
                            [&](Mask u) { return bits(u & threes[0]) == 1; });
            if (isStar)
                require(p == Poly{0, 0, 0, 7, 12, 6, 1}, "bad star");
        }
        if (n == 4 && pairs.size() == 2 && threes.size() == 1 && rows.size() == 3) {
            Mask mid = pairs[0] & pairs[1];
            o = bits(mid) == 1 && mid == (all(4) ^ threes[0]);
            if (o)
                require(p == Poly{0, 0, 4, 4, 1}, "bad O");
        }
        if ((n & 1) && pairs.size() == size_t(n) && pairs.size() == rows.size()) {
            cycle = all_of(blocks.begin(), blocks.end(), [](auto v) { return bits(v.first) == 2; });
            if (cycle)
                for (int i = 0; i < n; i++) {
                    Poly neg = count_sets(rows, n, Mask(1) << i);
                    for (int j = 0; j <= min(n, D); j++)
                        require(n * (p[j] - neg[j]) == j * p[j], "nonuniform cycle");
                }
        }
    }
    const Poly &avoids(Mask q) {
        if (!q)
            return p;
        auto it = no.find(q);
        if (it == no.end())
            it = no.emplace(q, count_sets(rows, n, q)).first;
        return it->second;
    }
};
deque<Component> comps;
unordered_map<Rows, int, Hash> known;
unordered_map<IDs, IDs, Hash> byShape;

// A coarse invariant only narrows the list of candidates. The isomorphism
// test itself checks a bijection of rows and all the column multiplicities.
// Neighbourhood colours discard impossible matches. Even a collision of
// every colour still requires a successful full incidence comparison.
IDs colors(const Rows &p) {
    const int m = int(p.size());
    IDs c(m), z(m);
    for (int j = 0; j < m; j++)
        c[j] = bits(p[j]);
    for (int round = 0; round < 4; round++) {
        for (int i = 0; i < m; i++) {
            unsigned value = unsigned(c[i]) * 0x85ebca6bU;
            for (int j = 0; j < m; j++)
                if (i != j && (p[i] & p[j])) {
                    unsigned t = unsigned(c[j]) + 0x9e3779b9U * bits(p[i] & p[j]);
                    t = (t ^ (t >> 16)) * 0x7feb352dU;
                    value += t ^ (t >> 15);
                }
            z[i] = int(value & 0x7fffffff);
        }
        c.swap(z);
    }
    return c;
}
IDs invariant(const Rows &p) {
    IDs c = colors(p);
    sort(c.begin(), c.end());
    c.push_back(bits(support(p)));
    return c;
}
bool equiv(const Rows &a, const Rows &b) {
    if (a == b)
        return true;
    if (support(a) != support(b) || a.size() != b.size())
        return false;
    const int m = int(a.size()), n = bits(support(a));
    IDs ca = colors(a), cb = colors(b), order(m), mate(m);
    array<Mask, 26> choices{};
    for (int i = 0; i < m; i++) {
        order[i] = i;
        for (int j = 0; j < m; j++)
            if (ca[i] == cb[j] && bits(a[i]) == bits(b[j]))
                choices[i] |= Mask(1) << j;
        if (!choices[i])
            return false;
    }
    sort(order.begin(), order.end(),
         [&](int u, int v) { return bits(choices[u]) < bits(choices[v]); });
    auto match = [&](auto &&go, int i, Mask avail) -> bool {
        if (i == m) {
            array<unsigned, N> x{}, y{};
            for (int j = 0; j < m; j++) {
                for (Mask v = a[j]; v; v -= low(v))
                    x[__builtin_ctzll(v)] |= 1U << j;
                for (Mask v = b[mate[j]]; v; v -= low(v))
                    y[__builtin_ctzll(v)] |= 1U << j;
            }
            sort(x.begin(), x.begin() + n);
            sort(y.begin(), y.begin() + n);
            return x == y;
        }
        int u = order[i];
        for (Mask v = choices[u] & avail; v; v -= low(v)) {
            int j = __builtin_ctzll(v);
            bool ok = true;
            for (int k = 0; k < i; k++) {
                int r = order[k];
                if (bits(a[u] & a[r]) != bits(b[j] & b[mate[r]])) {
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            mate[u] = j;
            if (go(go, i + 1, avail ^ low(v)))
                return true;
        }
        return false;
    };
    return match(match, 0, all(m));
}
int component(Rows p) {
    require(!p.empty() && p.size() <= 26, "unsupported component");
    auto found = known.find(p);
    if (found != known.end())
        return found->second;
    auto &candidates = byShape[invariant(p)];
    int id = -1;
    for (int j : candidates)
        if (equiv(comps[j].rows, p)) {
            id = j;
            break;
        }
    if (id < 0) {
        id = int(comps.size());
        comps.emplace_back(p);
        candidates.push_back(id);
    }
    if (known.size() < 400000)
        known.emplace(std::move(p), id);
    return id;
}

struct State {
    int n, d, h, k;
    IDs rest;
    int free() const {
        int u = n - 3 * k;
        for (int id : rest)
            u -= comps[id].n;
        return u;
    }
    IDs key() const {
        IDs r = rest;
        r.push_back(n);
        r.push_back(d);
        r.push_back(k);
        return r;
    }
    Rows masks() const {
        Rows p;
        for (int j = 0; j < k; j++)
            p.push_back(Mask(7) << (3 * j));
        int shift = 3 * k;
        for (int id : rest) {
            for (auto x : comps[id].rows)
                p.push_back(x << shift);
            shift += comps[id].n;
        }
        return p;
    }
};
ostream &operator<<(ostream &out, const State &s) {
    out << s.n << " " << s.d << " " << s.h;
    for (auto p : s.masks())
        out << " " << p;
    return out;
}

// Add a fresh system of pools to independent components already in s.
// Forced singletons and disjoint positive pairs are both reductions by one
// in n and d. Only the latter also saves one test and needs a remaining good.
bool reduce(State &s, Rows pools, bool normalized = false) {
    if (s.n <= s.d || s.d < 0 || s.n > N || s.d > D)
        return false;
    sort(pools.begin(), pools.end());
    Rows kept;
    for (Mask p : pools) {
        if (!p)
            return false;
        if (none_of(kept.begin(), kept.end(), [&](Mask q) { return (q & p) == q; }))
            kept.push_back(p);
        else if (normalized)
            return false;
    }
    while (!kept.empty()) {
        Mask used = kept.back();
        kept.pop_back();
        Rows block{used};
        for (;;) {
            auto it = find_if(kept.begin(), kept.end(), [&](Mask q) { return q & used; });
            if (it == kept.end())
                break;
            used |= *it;
            block.push_back(*it);
            kept.erase(it);
        }
        int len = bits(used);
        if (len <= 2) {
            if (normalized)
                return false;
            --s.n;
            --s.d;
            s.h -= len - 1;
        } else if (len == 3 && block.size() == 1)
            ++s.k;
        else
            s.rest.push_back(component(dense(block)));
    }
    sort(s.rest.begin(), s.rest.end());
    require(s.free() >= 0, "too many items");
    return s.k <= s.d;
}

struct Counts {
    Poly ext;
    Poly exact;
    Int total;
    explicit Counts(const State &s) : ext(C[s.free()]) {
        for (int j : s.rest)
            ext = times(ext, comps[j].p, s.d);
        exact = times(ext, triples[s.k], s.d);
        total = parity(exact, s.d);
    }
};
bool other_bound(const State &s, Wide limit) {
    int stars = 0;
    Weights w{};
    w[0] = unit;
    Poly ordinary = C[s.free()];
    bool any = false;
    for (int id : s.rest) {
        const auto &c = comps[id];
        if (c.isStar) {
            ++stars;
            continue;
        }
        if (!c.o && !c.cycle) {
            ordinary = times(ordinary, c.p, s.d);
            continue;
        }
        any = true;
        Weights factor{};
        if (c.o)
            factor = Weights{0, 0, 4000, 4666, 1000};
        else
            for (int i = 0; i <= min(c.n, s.d); ++i)
                factor[i] = i == c.n ? 1 : 2 * i * c.p[i] / c.n;
        Weights v{};
        for (int j = 0; j <= s.d; ++j)
            for (int i = 0; i <= j; ++i)
                v[j] += factor[i] * w[j - i];
        if (c.o)
            for (Wide &z : v)
                z /= 1000;
        w = v;
    }
    if (!(any || stars || s.k) || 3 * stars > s.d)
        return false;
    if (stars)
        w = product(w, star[stars], s.d);
    for (int j = 2; j <= s.d; j++)
        ordinary[j] += ordinary[j - 2];
    for (int i = 0; i < (s.k ? 4 : 1); ++i)
        if (dot(ordinary, product(w, simple[i][s.k], s.d), s.d) > limit)
            return true;
    return false;
}
bool terminal(const State &s, const Counts &c) {
    if (!c.exact[s.d])
        return false;
    if (s.h < 0)
        return true;
    if (c.total > (Int(1) << s.h))
        return true;
    Wide limit = Wide(unit) << s.h;
    return direct(c.ext, s.k, s.d, limit) || other_bound(s, limit);
}

// Only proved states may enter this map. No certificate line is taken on faith.
unordered_map<IDs, int, Hash> proved;
bool reuse(const State &s) {
    auto it = proved.find(s.key());
    return it != proved.end() && it->second >= s.h;
}
void save(const State &s) {
    auto [it, newRow] = proved.emplace(s.key(), s.h);
    if (!newRow)
        it->second = max(it->second, s.h);
}
bool closed(const State &s) {
    return reuse(s) || terminal(s, Counts(s));
}
long long tested = 0, nontrivial = 0;
struct QueryCheck {
    const State &s;
    Counts c;
    Int half;
    Rows pools;
    Rows classes;
    vector<int> offsets;
    Rows certificates;

    QueryCheck(const State &node) : s(node), c(node), half(Int(1) << (s.h - 1)), pools(s.masks()) {
        // Apart from the isolated triples we perform NO component exchange.
        int offset = 3 * s.k;
        for (int id : s.rest) {
            offsets.push_back(offset);
            for (Mask v : comps[id].cells)
                classes.push_back(v << offset);
            offset += comps[id].n;
        }
        if (offset < s.n)
            classes.push_back(all(s.n) ^ all(offset));
    }
    // The negative branch always uses the full test. A positive witness
    // may use any subset of it. Adding a singleton is the defective pin.
    bool refute(Mask q) {
        State neg{s.n - bits(q), s.d, s.h - 1, 0, {}};
        Rows tmp = pools;
        for (auto &r : tmp)
            r &= ~q;
        if (reduce(neg, std::move(tmp)) && closed(neg))
            return true;
        auto try_hit = [&](Mask hit) {
            require(hit && (q & hit) == hit, "invalid positive restriction");
            State pos{s.n, s.d, s.h - 1, 0, {}};
            Rows r = pools;
            r.push_back(hit);
            if (!reduce(pos, std::move(r)) || !closed(pos))
                return false;
            certificates.push_back(hit);
            return true;
        };
        int length = bits(q);
        if (length <= 6 && try_hit(q))
            return true;
        if (length >= 2)
            for (Mask a = q; a; a -= low(a))
                if (try_hit(low(a)))
                    return true;
        if (length >= 3)
            for (Mask a = q; a; a -= low(a))
                for (Mask b = a - low(a); b; b -= low(b))
                    if (try_hit(low(a) | low(b)))
                        return true;
        if (length >= 4)
            for (Mask a = q; a; a -= low(a))
                for (Mask b = a - low(a); b; b -= low(b))
                    for (Mask v = b - low(b); v; v -= low(v))
                        if (try_hit(low(a) | low(b) | low(v)))
                            return true;
        Mask free = q & ~all(s.n - s.free()), hit = 0;
        for (int i = 1; i <= 6 && free && i < length; i++, free -= low(free)) {
            hit |= low(free);
            if (i >= 4 && try_hit(hit))
                return true;
        }
        return false;
    }
    // A true return discards all supersets of q. A negative-branch bound
    // alone never discards supersets.
    bool prune(Mask q, int touched, const Poly &kneg) {
        ++tested;
        for (Mask r : certificates)
            if ((q & r) == r)
                return true;
        int d = s.d, u = s.k - touched;
        Poly neg = C[s.free() - bits(q >> (s.n - s.free()))];
        for (size_t i = 0; i < s.rest.size(); i++) {
            auto &model = comps[s.rest[i]];
            neg = times(neg, model.avoids((q >> offsets[i]) & all(model.n)), d);
        }
        neg = times(neg, kneg, d);
        Poly whole = times(neg, triples[u], d);
        Int no = parity(whole, d);
        require(0 <= no && no <= c.total && whole[d] <= c.exact[d], "bad branch counts");
        if (!whole[d] || c.total - no > half)
            return true;
        if (whole[d] == c.exact[d])
            return false;
        if (u) {
            Poly pos = times(c.ext, triples[touched], d);
            for (int j = 0; j <= d; j++) {
                pos[j] -= neg[j];
                require(pos[j] >= 0, "negative positive count");
            }
            if (direct(pos, u, d, Wide(unit) * half))
                return true;
            if (no <= half && direct(neg, u, d, Wide(unit) * half))
                return false;
        }
        if (no <= half) {
            nontrivial++;
            if (!refute(q)) {
                cerr << "Uncovered query " << q << " in " << s << "\n";
                throw runtime_error("missing proof of a branch");
            }
        }
        return false;
    }
    void enumerate(Mask q, size_t start, int touched, const Poly &neg) {
        for (size_t j = start; j < classes.size(); ++j) {
            Mask test = q;
            for (Mask v = classes[j]; v; v -= low(v)) {
                test |= low(v);
                if (prune(test, touched, neg))
                    break;
                enumerate(test, j + 1, touched, neg);
            }
        }
    }
    void check() {
        // For k identical triples enumerate all numbers of one- and two-item
        // hits separately. Hitting an entire triple is uninformative.
        for (int b = 0; b <= s.k; b++)
            for (int a = 0; a + b <= s.k; a++) {
                Mask q = 0;
                Poly neg{1};
                for (int j = 0; j < a + b; j++) {
                    q |= Mask(j < b ? 3 : 1) << (3 * j);
                    neg = times(neg, j < b ? Poly{0, 1} : Poly{0, 2, 1});
                }
                if (q && prune(q, a + b, neg))
                    continue;
                enumerate(q, 0, a + b, neg);
            }
    }
};
vector<State> load(const string &path) {
    ifstream input(path);
    require(input.good(), "cannot open certificate");
    vector<State> out;
    string line;
    while (getline(input, line)) {
        Rows v;
        const char *p = line.data(), *end = p + line.size();
        while (p < end) {
            Mask z = 0;
            auto res = from_chars(p, end, z);
            require(res.ec == errc{}, "expected unsigned decimal integer");
            p = res.ptr;
            v.push_back(z);
            if (p != end) {
                require(*p == ' ' && p + 1 < end, "invalid separator");
                ++p;
            }
        }
        require(v.size() >= 3 && v[0] <= N && v[1] < v[0] && v[1] <= D && v[2] < v[0] - 1,
                "invalid parameters");
        State s{int(v[0]), int(v[1]), int(v[2]), 0, {}};
        Rows pools(v.begin() + 3, v.end());
        for (Mask m : pools)
            require(0 < m && m <= all(s.n), "invalid pool");
        require(reduce(s, std::move(pools), true), "input is not reduced");
        out.push_back(std::move(s));
    }
    require(!input.bad() && input.eof() && out.size(), "empty or unreadable certificate");
    return out;
}
void replay(const string &path) {
    auto obligations = load(path);
    stable_sort(obligations.begin(), obligations.end(),
                [](const State &a, const State &b) { return a.h < b.h; });
    long long expanded = 0;
    for (const State &s : obligations) {
        Counts c(s);
        require(c.exact[s.d] > 0, "empty exact layer");
        if (!terminal(s, c)) {
            require(s.h > 0 && c.exact[s.d] > 1, "trivial problem");
            QueryCheck(s).check();
            ++expanded;
        }
        save(s);
        if (expanded && expanded % 10000 == 0)
            cerr << "Checked " << expanded << " expansions, " << comps.size() << " components\n";
    }
    cout << obligations.size() << " hints, " << expanded << " expanded, " << tested << " queries, "
         << nontrivial << " branch checks\n"
         << flush;
}
void full_root();
int main(int argc, char **argv) try {
    require(argc == 2 || argc == 3, "use audit46 proof46.cert [targets.txt]");
    init();
    replay(argv[1]);
    if (argc == 3) {
        auto targets = load(argv[2]);
        int failed = 0;
        for (const auto &t : targets)
            if (!closed(t)) {
                if (++failed <= 15)
                    cerr << "Missing " << t << "\n";
            }
        cout << targets.size() - failed << " of " << targets.size()
             << " specified targets verified\n";
        require(!failed, "incomplete set of targets");
    } else
        full_root();
    return 0;
} catch (const exception &e) {
    cerr << "Verification failed: " << e.what() << "\n";
    return 1;
}

// First stage. Reconstruct restrictions directly from physical masks.
// No first-stage executable, routing file, or table of terminal states is used.
long long visits = 0, expandedRoot = 0;
bool descend(const State &s) {
    ++visits;
    if (reuse(s))
        return true;
    if (++expandedRoot % 100000 == 0)
        cerr << "Root traversal checked " << expandedRoot << " states\n";
    const Counts c(s);
    if (!c.exact[s.d] || s.h >= s.n - 1)
        return false;
    auto finish = [&]() {
        save(s);
        return true;
    };
    if (s.h < 0 || c.total > (Int(1) << s.h))
        return finish();
    if (s.k) {
        Poly ext = c.ext;
        for (int i = 2; i <= s.d; i++)
            ext[i] += ext[i - 2];
        if (dot(ext, simple[2][s.k], s.d) > Wide(unit) << s.h)
            return finish();
    }
    if (!s.k && s.rest.empty()) {
        for (int j = 1; j < s.d && 2 * j <= s.h; j++)
            if (parity(C[s.n - j], s.d - j) > (Int(1) << (s.h - 2 * j)))
                return finish();
    }
    // Optional stronger bounds, including those used for emitted states.
    if (terminal(s, c))
        return finish();
    const Rows p = s.masks();
    Mask used = 0, shared = 0;
    for (size_t i = 0; i < p.size(); ++i) {
        require(bits(p[i]) == 2 || bits(p[i]) == 3, "nonlinear pool size");
        require((shared & p[i]) == 0, "item occurs in three pools");
        for (size_t j = 0; j < i; j++)
            require(bits(p[i] & p[j]) <= 1, "multiple intersection");
        shared |= p[i] & used;
        used |= p[i];
    }
    const int good = s.n - s.d;
    if (good == 1 || (good == 2 && s.n >= 5 && s.h < s.n - 2))
        return finish();
    if (s.h == 0)
        return false;
    // The threshold only selects a policy. Every selected child must pass.
    int score = 25 * (s.n - int(p.size()) - s.h);
    for (Mask row : p) {
        require(bits(row) > 2 || (row & shared), "uncompressed pair");
        if (bits(row) == 2 && bits(row & shared) == 1)
            score += 14;
    }
    for (int id : s.rest)
        if (comps[id].cycle && comps[id].n == 3)
            score += 25;
    bool A = score <= 50;
    auto step = [&](Mask q, bool yes) -> bool {
        require(q && !(q & ~all(s.n)), "invalid test");
        // No negative answer on this exact layer, even for a superset.
        if (bits(q) > good)
            return true;
        Rows next = p;
        State child{s.n, s.d, s.h - 1, 0, {}};
        if (yes)
            next.push_back(q);
        else {
            child.n -= bits(q);
            for (auto &r : next)
                r &= ~q;
        }
        if (reduce(child, std::move(next)) && descend(child))
            return true;
        cerr << "Failed at " << s << " query " << q << " positive " << yes << "\n";
        return false;
    };
    // Shared item. Its singleton is a sufficient positive restriction.
    for (Mask v = shared; v; v -= low(v))
        if (!step(low(v), true))
            return false;
    const Mask free = all(s.n) ^ used, a = low(free), b = low(free ^ a), c0 = low(free ^ a ^ b);
    if (a && !step(a, false))
        return false;
    if (b && !step(a | b, A))
        return false;
    if (c0 && !A && !step(a | b | c0, true))
        return false;
    Rows available;
    for (Mask r : p) {
        Mask privateItems = r & ~shared, x = low(privateItems);
        if (!x)
            continue;
        Mask y = low(privateItems ^ x);
        if (y && !step(x | y, true))
            return false;
        if (bits(r) == 2 && A) {
            if (!step(x, true))
                return false;
            continue;
        }
        // Two private items in distinct pools. Only permutations inside
        // one incidence class are suppressed, even across equal components.
        for (Mask v : available)
            if (!step(v | x, true))
                return false;
        available.push_back(x);
        if (!step(x, false))
            return false;
        if (a && !step(x | a, A || bits(r) == 2))
            return false;
        if (b && !A && bits(r) == 3 && !step(x | a | b, true))
            return false;
    }
    return finish();
}
void full_root() {
    // The root traversal needs only the certified states and components.
    known.clear();
    for (auto &c : comps)
        c.no.clear();
    require(descend(State{46, 15, 43, 0, {}}), "root could not be established");
    cout << "M(46,15)>43. Root traversal: " << visits << " calls, " << expandedRoot
         << " states checked.\n";
}
