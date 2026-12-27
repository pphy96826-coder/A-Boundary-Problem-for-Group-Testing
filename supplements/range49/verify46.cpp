// Standalone bottom-up verifier for OR-test lower bounds.
// Each certificate row must be derived without assuming any later row.
// Fail closed on every missing child, failed assertion or malformed input.
#ifdef NDEBUG
#error Assertions are required
#endif
#include "prices.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
using Z = int64_t;
using W = __int128;
using V = vector<U>;
using I = vector<int>;
using P = array<Z, 16>;
using H = array<W, 16>;
const Z scale = 1LL << 30;
P C[48], A[16];
vector<H> K[16];
constexpr U uni(int n) {
    return (U(1) << n) - 1;
}
inline int pc(U b) {
    return __builtin_popcountll(b);
}
inline U lo(U b) {
    return b & -b;
}
inline int lz(U b) {
    return __builtin_ctzll(b);
}
inline int width(U b) {
    return 64 - __builtin_clzll(b);
}
struct Hash {
    template <class T> size_t operator()(const vector<T> &v) const {
        U a = 0x361444da841027d1;
        for (auto x : v)
            a = (a ^ x) * 0x9e3779b97f4a7c15;
        return a ^ (a >> 32);
    }
};
P mul(P a, const P &b, int d = 15) {
    for (int i = d; i >= 0; i--) {
        Z v = 0;
        for (int j = 0; j <= i; j++)
            v += a[j] * b[i - j];
        a[i] = v;
    }
    return a;
}
// C and A are the exact coefficients for free items and isolated triples.
// K already includes the same-parity sum. Rounding after every row still
// satisfies the inequalities, with the carry computed from the rounded row.
void weights() {
    C[0][0] = 1;
    for (int n = 1; n <= 46; n++)
        for (int i = 0; i <= 15; i++) {
            C[n][i] = C[n - 1][i] + (i == 0 ? 0 : C[n - 1][i - 1]);
        }
    A[0][0] = 1;
    for (int k = 1; k <= 15; k++)
        A[k] = mul(A[k - 1], P{0, 3, 3, 1});
    for (auto &s : directSchedules) {
        H rows[16] = {};
        for (int j = 0; j < 16; j += 2)
            rows[0][j] = scale;
        for (int k = 1; k <= 15; k++) {
            W carry = 0;
            int e = s[k - 1];
            assert(e >= 0 && e <= 40);
            for (int j = k; j <= 15; j++) {
                auto &p = rows[k - 1];
                auto x = p[j - 1], y = j >= 2 ? p[j - 2] : 0, z = j >= 3 ? p[j - 3] : 0;
                W lead = (40 + e) * (3 * x + 3 * y + z);
                W pos = (120 - e) * x + 160 * y + (40 + e) * z;
                W t = min({lead, pos + carry, 160 * (x + y)});
                if (k >= 2) {
                    W cross = 0;
                    int coeff[] = {0, 0, 5, 14, 14, 6, 1};
                    for (int a = 2; a <= min(j, 6); a++)
                        cross += coeff[a] * rows[k - 2][j - a];
                    t = min(t, 80 * cross);
                }
                rows[k][j] = t / 40;
                carry = lead - 40 * rows[k][j];
            }
            if (find(K[k].begin(), K[k].end(), rows[k]) == K[k].end())
                K[k].push_back(rows[k]);
        }
    }
}
W best(const P &ext, int k, int d) {
    W r = 0;
    if (k)
        for (auto &w : K[k]) {
            W z = 0;
            for (int j = k; j <= d; j++)
                z += ext[d - j] * w[j];
            r = max(r, z);
        }
    return r;
}
// Connected positive pools on consecutive local labels. Incidence classes
// consist of interchangeable items. Counts use local inclusion-exclusion.
struct Component {
    V p, buf;
    P a;
    int m;
    U all;
    vector<U> cells;
    Component(const V &t) : p(t) {
        m = width(p.back());
        all = uni(m);
        a.fill(0);
        assert(m <= 46 && p.size() <= 26);
        U incid[47] = {};
        for (int j = 0; j < (int)p.size(); j++)
            for (U x = p[j]; x; x -= lo(x))
                incid[lz(x)] |= U(1) << j;
        for (int i = 0; i < m; i++) {
            bool ok = false;
            for (U &z : cells)
                if (incid[lz(z)] == incid[i]) {
                    z |= U(1) << i;
                    ok = true;
                    break;
                }
            if (!ok)
                cells.push_back(U(1) << i);
        }
        assert(buf.empty());
        if (p.size() <= 9) {
            buf.push_back(0);
            for (U x : p) {
                int sz = buf.size();
                for (int i = 0; i < sz; i++)
                    buf.push_back(buf[i] | x);
            }
        }
        a = no(0);
    }
    P no(U q) const {
        Z freq[47] = {};
        if (buf.empty()) {
            auto walk = [&](auto &&rec, int i, U mask, int sign) -> void {
                if (i == (int)p.size()) {
                    freq[m - pc(mask)] += sign;
                    return;
                }
                if ((mask & p[i]) == p[i])
                    return;
                rec(rec, i + 1, mask, sign);
                rec(rec, i + 1, mask | p[i], -sign);
            };
            walk(walk, 0, q, 1);
        } else
            for (unsigned j = 0; j < buf.size(); j++)
                freq[m - pc(q | buf[j])] += (pc(j) & 1) ? -1 : 1;
        P out{};
        for (int j = 0; j <= min(15, m); j++) {
            W z = 0;
            for (int i = j; i <= m; i++)
                z += W(freq[i]) * C[i][j];
            assert(z >= 0 && z <= C[m][j]);
            out[j] = z;
        }
        return out;
    }
};
deque<Component> comps;
unordered_map<V, int, Hash> ids, rawid;
U mix(U x) {
    x ^= x >> 29;
    x *= 0x369dea0f31a53f85ULL;
    x ^= x >> 24;
    return x;
}
V compact(const V &x, U m) {
    int label[48];
    int i = 0;
    for (; m; m -= lo(m))
        label[lz(m)] = i++;
    V y;
    for (U a : x) {
        U z = 0;
        for (; a; a -= lo(a))
            z |= U(1) << label[lz(a)];
        y.push_back(z);
    }
    sort(y.begin(), y.end());
    return y;
}
// Relabelling by row refinement. The 80-permutation cap can miss a
// symmetry. All output masks are retained, so it cannot equate unrelated
// instances. The verifier never trusts a fingerprint for equality.
V canon(V p) {
    int k = p.size();
    assert(k && k <= 26);
    if (k == 1)
        return p;
    int m = width(p.back());
    U sign[48] = {};
    int order[28];
    for (int i = 0; i < k; i++) {
        sign[i] = pc(p[i]);
        order[i] = i;
    }
    for (int j = 0; j < 4; j++) {
        U g[48] = {};
        for (int i = 0; i < k; i++)
            for (U x = p[i]; x; x -= lo(x))
                g[lz(x)] += mix(sign[i] + 41);
        for (int i = 0; i < k; i++) {
            sign[i] = mix(sign[i]) + pc(p[i]);
            for (U x = p[i]; x; x -= lo(x))
                sign[i] += mix(g[lz(x)]);
        }
    }
    sort(order, order + k, [&](int a, int b) { return tie(sign[a], a) < tie(sign[b], b); });
    V lowp;
    int budget = 80;
    auto refine = [&](auto &&rec, int i) -> void {
        while (i + 1 < k && sign[order[i]] != sign[order[i + 1]])
            i++;
        if (i + 1 < k) {
            int j = i + 1;
            while (j < k && sign[order[i]] == sign[order[j]])
                j++;
            do {
                rec(rec, j);
                if (!budget)
                    return;
            } while (next_permutation(order + i, order + j));
            return;
        }
        --budget;
        U col[48] = {};
        for (int a = 0; a < k; a++)
            for (U x = p[order[a]]; x; x -= lo(x))
                col[lz(x)] |= U(1) << a;
        sort(col, col + m);
        V out(k);
        for (int a = 0; a < m; a++)
            for (U x = col[a]; x; x -= lo(x))
                out[lz(x)] |= U(1) << a;
        sort(out.begin(), out.end());
        if (lowp.empty() || lowp > out)
            lowp = out;
    };
    refine(refine, 0);
    return lowp;
}
// Each supplied lemma is checked using its supplied local labels.
// Only generated children and the independent first-stage goals go through
// canon(). Its heuristic relabelling need not be idempotent.
bool importing = false;
int reg(V p) {
    if (importing) {
        auto [it, ok] = ids.emplace(p, comps.size());
        if (ok)
            comps.emplace_back(p);
        return it->second;
    }
    auto t = rawid.find(p);
    if (t != rawid.end())
        return t->second;
    V q = canon(p);
    auto [it, ok] = ids.emplace(q, comps.size());
    if (ok)
        comps.emplace_back(q);
    if (rawid.size() < 300000)
        rawid.emplace(std::move(p), it->second);
    return it->second;
}
struct Node {
    int n = -1, d = 0, h = 0, k = 0;
    I g;
    int f() const {
        int v = n - 3 * k;
        for (auto i : g)
            v -= comps[i].m;
        return v;
    }
    V flat() const {
        V r;
        int a = 0;
        for (int i : g) {
            for (auto x : comps[i].p)
                r.push_back(x << a);
            a += comps[i].m;
        }
        for (int j = 0; j < k; j++)
            r.push_back(U(7) << (a + 3 * j));
        return r;
    }
    I key() const {
        I ans = g;
        ans.push_back((n << 20) | (d << 14) | ((h + 64) << 6) | k);
        return ans;
    }
};
ostream &operator<<(ostream &out, const Node &x) {
    out << x.n << " " << x.d << " " << x.h;
    for (auto q : x.flat())
        out << " " << q;
    return out;
}
// Drop redundant positive supersets. An isolated singleton removes
// one item and one defective. An isolated pair removes one item, one
// defective and one unit of height. This also handles a positive pin
// when the positive subset being added consists of one tested item.
Node norm(int n, int d, int h, V v) {
    if (n <= d || d < 0 || n > 46 || h >= n - 1 || h < -32 || v.size() > 26)
        return {};
    sort(v.begin(), v.end(), [](U x, U y) { return pc(x) != pc(y) ? pc(x) < pc(y) : x < y; });
    int a = 0;
    for (U x : v) {
        if (x == 0)
            return {};
        bool keep = true;
        for (int j = 0; j < a; j++)
            if ((x & v[j]) == v[j]) {
                keep = false;
                break;
            }
        if (keep)
            v[a++] = x;
    }
    v.resize(a);
    int k = 0;
    I parts;
    while (!v.empty()) {
        U b = v.back();
        v.pop_back();
        V g{b};
        for (int j = 0; j < (int)v.size();) {
            if (b & v[j]) {
                b |= v[j];
                g.push_back(v[j]);
                v[j] = v.back();
                v.pop_back();
                j = 0;
            } else
                j++;
        }
        if (g.size() == 1 && pc(b) <= 2) {
            --n;
            --d;
            h -= (pc(b) == 2);
        } else if (g.size() == 1 && pc(b) == 3)
            k++;
        else
            parts.push_back(reg(compact(g, b)));
    }
    sort(parts.begin(), parts.end());
    if (n <= d || k > d || h >= n - 1 || k > 15)
        return {};
    Node s{n, d, h, k, std::move(parts)};
    assert(s.f() >= 0);
    return s;
}
Node read(const string &line) {
    assert(!line.empty() && line.find_first_not_of("0123456789 ") == string::npos);
    istringstream in(line);
    int n, d, h;
    assert(in >> n >> d >> h);
    U v;
    V p;

    assert(n >= 1 && n <= 46 && d >= 0 && d < n && d <= 15 && h >= 0 && h < n - 1);
    in >> ws;
    while (!in.eof()) {
        assert(in >> v);
        assert(v > 0 && v <= uni(n));
        p.push_back(v);
        in >> ws;
    }
    Node s = norm(n, d, h, p);
    assert(s.n == n && s.d == d && s.h == h && s.flat().size() == p.size());
    return s;
}

// Recognize the six-vertex star, O and odd cycles, respectively.
int kind(int id) {
    auto &a = comps[id];
    const auto &p = a.p;
    if (a.m == 6 && p.size() == 4 && a.a[3] == 7 && a.a[4] == 12) {
        U b = 0, t = 0;
        for (auto x : p) {
            if (pc(x) == 2 && !(x & b))
                b |= x;
            else if (pc(x) == 3)
                t = x;
        }
        if (b == 63 && t) {
            for (auto x : p)
                if (x != t && pc(x & t) != 1)
                    return 0;
            return 1;
        }
    }
    if (a.m == 4 && p.size() == 3 && a.a[2] == 4) {
        U x = 0, y = 0, z = 0;
        for (auto v : p)
            if (pc(v) == 2) {
                y = x;
                x = v;
            } else if (pc(v) == 3)
                z = v;
        if (x && y && z && (x & y) && !(x & y & z))
            return 2;
    }
    if (a.m >= 3 && (a.m & 1) && int(p.size()) == a.m) {
        U seen = 0, two = 0;
        for (U v : p) {
            if (pc(v) != 2 || (v & two))
                return 0;
            two |= seen & v;
            seen |= v;
        }
        if (two == seen)
            return 3;
    }
    return 0;
}
// Unlike K, these weights do not include the same-parity sum.
H simple[4][16], star[16];
int eps[4] = {0, 54, 75, 95};
void prepare_extra() {
    for (int i = 0; i < 4; i++) {
        simple[i][0][0] = scale;
        const int e = eps[i];
        for (int k = 1; k <= 15; k++)
            for (int j = k; j <= min(3 * k, 15); j++) {
                const auto &p = simple[i][k - 1];
                W a = p[j - 1], b = j >= 2 ? p[j - 2] : 0, c = j >= 3 ? p[j - 3] : 0;
                W v = 3 * a + 3 * b + c;
                simple[i][k][j] =
                    j == 3 * k
                        ? scale
                        : (!i ? v
                              : min((1000 + e) * v, (3000 - e) * a + 4000 * b + (1000 + e) * c) /
                                    1000);
            }
    }
    star[0][0] = scale;
    for (int i = 1; i <= 5; i++)
        for (int j = 3 * i; j <= min(6 * i, 15); j++) {
            auto &p = star[i - 1];
            W a = p[j - 3], b = j >= 4 ? p[j - 4] : 0, c = j >= 5 ? p[j - 5] : 0,
              d = j >= 6 ? p[j - 6] : 0;
            star[i][j] = j == 6 * i ? scale
                                    : min({1333 * (7 * a + 12 * b + 6 * c + d),
                                           6667 * a + 16000 * b + 9333 * c + 1333 * d,
                                           8000 * a + 16000 * b + 8000 * c + 1333 * d}) /
                                          1000;
        }
}
W extra(const Node &s) {
    if (!s.k && s.g.empty())
        return 0;
    int ns = 0;
    P p = C[s.f()];
    H ex{};
    ex[0] = scale;
    bool boost = false;
    for (int id : s.g) {
        const auto &c = comps[id];
        int k = kind(id);
        if (!k) {
            p = mul(p, c.a, s.d);
            continue;
        }
        boost = true;
        if (k == 1) {
            ns++;
            continue;
        }
        for (int j = s.d; j >= 0; j--) {
            W w = 0;
            if (k == 2) {
                if (j >= 2)
                    w += 4000 * ex[j - 2];
                if (j >= 3)
                    w += 4666 * ex[j - 3];
                if (j >= 4)
                    w += 1000 * ex[j - 4];
                w /= 1000;
            } else
                for (int i = 0; i <= min(j, c.m); i++)
                    w += ex[j - i] * (i == c.m ? 1 : 2 * i * c.a[i] / c.m);
            ex[j] = w;
        }
    }
    if (ns > 5 || (!boost && !s.k))
        return 0;
    auto prod = [&](const H &a, const H &b) {
        H z{};
        for (int i = 0; i <= s.d; i++) {
            W v = 0;
            for (int j = 0; j <= i; j++)
                v += a[j] * b[i - j];
            z[i] = v / scale;
        }
        return z;
    };
    if (ns)
        ex = prod(ex, star[ns]);
    for (int j = 2; j <= s.d; j++)
        p[j] += p[j - 2];
    W result = 0;
    for (int i = 0; i < (s.k ? 4 : 1); i++) {
        auto v = s.k ? prod(ex, simple[i][s.k]) : ex;
        W r = 0;
        for (int j = 0; j <= s.d; j++)
            r += v[j] * p[s.d - j];
        result = max(result, r);
    }
    return result;
}
struct Count {
    Z raw;
    W score;
    P ext;
    Count(const Node &s) : raw(0), score(0), ext(C[s.f()]) {
        for (int i : s.g)
            ext = mul(ext, comps[i].a, s.d);
        const P full = mul(ext, A[s.k], s.d);
        for (int j = s.d; j >= 0; j -= 2)
            raw += full[j];
        score = max({W(raw) * scale, best(ext, s.k, s.d), extra(s)});
    }
};

struct Model {
    const Node &s;
    const Count &ct;
    int z, f;
    U untouched;
    V pools, cells;
    vector<int> shift;
    V linked;
    unordered_map<U, P> cache;
    Z half;
    Model(const Node &t, const Count &co)
        : s(t), ct(co), f(s.f()), pools(s.flat()), half(1LL << (s.h - 1)) {
        z = 0;
        int last = -1;
        for (int id : s.g) {
            const auto &c = comps[id];
            shift.push_back(z);
            for (U h : c.cells) {
                cells.push_back(h << z);
                linked.push_back(id == last && c.p.size() == 1 ? h << (z - c.m) : 0);
            }
            z += c.m;
            last = id;
        }
        for (int i = 0; i < s.k; i++) {
            U b = U(7) << (z + 3 * i);
            cells.push_back(b);
            linked.push_back(i ? b >> 3 : 0);
        }
        untouched = uni(s.n) ^ uni(s.n - f);
        if (f) {
            cells.push_back(untouched);
            linked.push_back(0);
        }
    }
    void localMix(P &ext, U q) {
        int j = 0;
        for (int id : s.g) {
            const auto &c = comps[id];
            int sh = shift[j++];
            U u = (q >> sh) & c.all;
            if (u) {
                auto [it, fresh] = cache.try_emplace(u << sh);
                if (fresh)
                    it->second = c.no(u);
                ext = mul(ext, it->second, s.d);
            } else
                ext = mul(ext, c.a, s.d);
        }
    }
    // Weighted positive counts may retain every untouched isolated triple.
    // True excludes the whole interval of supersets of q. A large negative
    // branch rules out only the current q, so it is signalled separately.
    bool prune(U q, Z &no) {
        int rem = f - pc(q & untouched);
        int a = 0, b = 0;
        U r = (q & ~untouched) >> z;
        for (; r; r >>= 3) {
            int j = pc(r & 7);
            if (j == 3)
                return true;
            a += j == 1;
            b += j == 2;
        }
        int u = s.k - a - b;
        P neg = C[rem];
        localMix(neg, q);
        for (int j = 0; j < a; j++)
            neg = mul(neg, P{0, 2, 1}, s.d);
        if (b) {
            for (int j = s.d; j >= b; j--)
                neg[j] = neg[j - b];
            for (int j = 0; j < b; j++)
                neg[j] = 0;
        }
        P full = mul(neg, A[u], s.d);
        no = 0;
        for (int j = s.d; j >= 0; j -= 2)
            no += full[j];
        if (ct.raw - no > half || no == 0)
            return true;
        if (u) {
            P p = mul(ct.ext, A[a + b], s.d);
            for (int j = 0; j <= s.d; j++) {
                p[j] -= neg[j];
                assert(p[j] >= 0);
            }
            if (best(p, u, s.d) > W(half) * scale)
                return true;
            if (no <= half && best(neg, u, s.d) > W(half) * scale)
                no = half + 1;
        }
        return false;
    }
    Node negative(U q) const {
        V p = pools;
        for (U &b : p)
            b &= ~q;
        return norm(s.n - pc(q), s.d, s.h - 1, std::move(p));
    }
    Node positive(U q) const {
        V p = pools;
        p.push_back(q);
        return norm(s.n, s.d, s.h - 1, std::move(p));
    }
};

unordered_set<I, Hash> proven;
uint64_t prefixes = 0, balanced = 0;
bool sufficient(const Node &n) {
    if (n.n < 0)
        return false;
    if (proven.count(n.key()))
        return true;
    Count w(n);
    return w.raw > 0 && (n.h < 0 || w.score > (W(scale) << n.h));
}

bool check_row(const Node &s) {
    Count ct(s);
    if (ct.raw <= 1)
        return false;
    if (ct.score > (W(scale) << s.h))
        return true;
    if (!s.h)
        return false;
    Model m(s, ct);
    V blocked;
    // A subquery whose positive family already needs too much height
    // rules out every superset. Trying only certain small subqueries is
    // sound because failure to find a witness makes the row fail.
    auto witness = [&](U q) -> bool {
        if (sufficient(m.negative(q)))
            return true;
        auto positive = [&](U x) {
            assert(x && !(x & ~q));
            if (!sufficient(m.positive(x)))
                return false;
            blocked.push_back(x);
            return true;
        };
        if (pc(q) <= 6 && positive(q))
            return true;
        if (pc(q) > 1)
            for (U i = q; i; i -= lo(i))
                if (positive(lo(i)))
                    return true;
        if (pc(q) > 2)
            for (U i = q; i; i -= lo(i))
                for (U j = i - lo(i); j; j -= lo(j))
                    if (positive(lo(i) | lo(j)))
                        return true;
        if (pc(q) > 3)
            for (U i = q; i; i -= lo(i))
                for (U j = i - lo(i); j; j -= lo(j))
                    for (U l = j - lo(j); l; l -= lo(l))
                        if (positive(lo(i) | lo(j) | lo(l)))
                            return true;
        for (int b : {4, 5, 6})
            if (pc(q & m.untouched) >= b && pc(q) > b && positive(uni(b) << (s.n - m.f)))
                return true;
        return false;
    };
    // Prefixes suffice within each incidence class. For consecutive
    // identical isolated pools use nonincreasing prefix lengths.
    auto visit = [&](auto &&rec, int start, U q) -> bool {
        for (int j = start; j < (int)m.cells.size(); j++) {
            U u = m.cells[j], v = q;
            int b = m.linked[j] ? pc(m.linked[j] & q) : pc(u);
            for (int a = 0; a < b; a++, u -= lo(u)) {
                v |= lo(u);
                bool hit = false;
                for (U x : blocked)
                    if ((v & x) == x) {
                        hit = true;
                        break;
                    }
                if (hit)
                    break;
                ++prefixes;
                Z z;
                if (m.prune(v, z))
                    break;
                if (z <= m.half && z < ct.raw) {
                    ++balanced;
                    if (!witness(v)) {
                        cerr << "No witness for mask " << v << " at " << s << "\n";
                        return false;
                    }
                }
                if (!rec(rec, j + 1, v))
                    return false;
            }
        }
        return true;
    };
    return visit(visit, 0, 0);
}

static void regression() {
    // The four possible single defectives give all four answer pairs.
    Node t = norm(4, 1, 2, {15});
    unsigned answers = 0;
    for (U x : {1, 2, 4, 8})
        answers |= 1u << ((!!(x & 3)) + 2 * (!!(x & 5)));
    Count tc(t);
    Model tm(t, tc);
    Z no;
    assert(answers == 15 && tc.raw == 4 && !tm.prune(3, no) && no == 2);
    assert(!sufficient(tm.negative(3)) && !sufficient(tm.positive(3)));
    assert(!sufficient(tm.positive(1)) && !sufficient(tm.positive(2)));
    // A positive pin removes one item and one defective, preserving the
    // residual height. A shortened isolated pair also uses one test.
    Node s = norm(10, 3, 5, {7, 56});
    Count c(s);
    Model m(s, c);
    Node a = m.positive(1);
    Node b = m.negative(1);
    assert(a.n == 9 && a.d == 2 && a.h == 4 && a.k == 1 && a.g.empty());
    assert(b.n == 8 && b.d == 2 && b.h == 3 && b.k == 1 && b.g.empty());
    assert(Count(norm(6, 3, 4, {})).raw == 20 + 6);
}
int main(int argc, char **argv) {
    assert(argc == 2);
    weights();
    prepare_extra();
    ifstream file(argv[1]);
    assert(file);
    string line;
    uint64_t rows = 0, targets = 0;
    while (getline(file, line)) {
        importing = true;
        Node s = read(line);
        importing = false;
        ++rows;
        if (!check_row(s)) {
            cerr << "Rejected certificate row " << rows << "\n";
            return 1;
        }
        assert(proven.insert(s.key()).second);
    }
    assert(file.eof() && !file.bad());
    while (getline(cin, line)) {
        Node t = read(line);
        if (!sufficient(t)) {
            cerr << "Unproved first-stage target " << t << "\n";
            return 1;
        }
        ++targets;
    }
    assert(cin.eof() && !cin.bad());
    assert(targets == 7459 && rows == 164200);
    regression();
    cout << "Verified " << rows << " rows, " << prefixes << " query prefixes, " << balanced
         << " branch checks and " << targets << " targets.\n";
}
