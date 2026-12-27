// Exhaustive traversal of adversary states. Print one state per line whenever
// a lower bound still needs to be established by the second stage in verify46.cpp.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using Bits = uint64_t;
using Masks = vector<Bits>;
using Vec = vector<int>;
using I = int64_t;
using Long = __int128;
inline int pc(Bits x) { return __builtin_popcountll(x); }
inline Bits low(Bits x) { return x & -x; }
const int MAXN = 49, MAXD = 16;
using Poly = array<I, MAXD + 1>;
I C[MAXN + 1][MAXN + 1];
int dmax = 0, rootN, rootD, rootT;
// Keep the original 37-item traversal and its own exact-layer certificate.
bool single_layer = false;
I parity[MAXN + 1][MAXN + 1];
constexpr I scale = 1LL << 18;
Long weight[MAXN / 3 + 1][MAXD + 1];

// Round each coefficient of the isolated-triple lower bound down.
// The ordinary counts stay integral and are used for all routing decisions.
void prepare_weights() {
    for (int f = 0; f <= MAXN; ++f)
        for (int j = 0; j <= MAXN; ++j)
            parity[f][j] = C[f][j] + (j < 2 ? 0 : parity[f][j - 2]);
    weight[0][0] = scale;
    for (int k = 1; k <= MAXN / 3; ++k) {
        const auto &a = weight[k - 1];
        for (int j = k; j <= min(MAXD, 3 * k); ++j) {
            Long x = a[j - 1], y = (j >= 2 ? a[j - 2] : 0), z = (j >= 3 ? a[j - 3] : 0);
            weight[k][j] = min(1075 * (3 * x + 3 * y + z), 2925 * x + 4000 * y + 1075 * z) / 1000;
            if (j == 3 * k)
                weight[k][j] = scale;
        }
    }
}

constexpr uint64_t upper = 4000000;
uint64_t calls = 0, checked = 0, hits = 0, passes = 0;
struct Hash {
    template <class T> size_t operator()(vector<T> const &a) const {
        Bits h = 0x9e3779b97f4a7c15ULL;
        for (auto u : a)
            h = (h ^ (u + 0x91837)) * 0x9e3779b97f4a7c15ULL;
        return h ^ (h >> 32);
    }
};
struct Unit {
    Bits bit;
    int private_count, length;
};
// lo..hi allowed regions, f required free items, g,b removed good/bad, s budget spent.
struct Move {
    int lo, hi, f, g, b, s;
    Vec insert;
};
struct Component {
    Masks rows;
    vector<Unit> prv;
    Masks sha;
    int n, w;
    Poly y;
    vector<Move> local;
    bool ready = false;
};
deque<Component> comps;
unordered_map<Masks, int, Hash> dict;
unordered_map<Vec, int, Hash> memo;
map<pair<int, int>, vector<Move>> cross;
int triple = 0;
constexpr int MAXR = 26;
void coverage(const Masks &e, int j, Bits free, I sign, I *p) {
    if (j == (int)e.size()) {
        p[pc(free)] += sign;
        return;
    }
    coverage(e, j + 1, free, sign, p);
    coverage(e, j + 1, free & ~e[j], -sign, p);
}
// Retain the entire relabelled component after color refinement.
int make_component(Masks e) {
    sort(e.begin(), e.end());
    int m = e.size();
    assert(m >= 1 && m <= MAXR);
    Bits shared = 0, uni = 0;
    int color[MAXR] = {};
    for (int j = 0; j < m; j++) {
        auto x = e[j];
        assert(pc(x) == 2 || pc(x) == 3);
        assert(!(x & shared));
        shared |= x & uni;
        uni |= x;
        color[j] = pc(x);
    }
    int n = pc(uni);
    assert(n <= MAXN);
    array<int, 5> pat[MAXR];
    int ord[MAXR];
    for (int j = 0; j < m; j++)
        ord[j] = j;
    for (int z = 0; z < 5; z++) {
        for (int i = 0; i < m; i++) {
            pat[i] = {color[i], -1, -1, -1, -1};
            int y = 1;
            for (int j = 0; j < m; j++)
                if (j != i && (e[i] & e[j])) {
                    assert(pc(e[i] & e[j]) == 1 && y <= 4);
                    pat[i][y++] = color[j];
                }
            sort(pat[i].begin() + 1, pat[i].end());
        }
        sort(ord, ord + m,
             [&](int i, int j) { return pat[i] != pat[j] ? pat[i] < pat[j] : i < j; });
        bool changed = false;
        int r = 0;
        for (int i = 0; i < m; i++) {
            if (i && pat[ord[i - 1]] != pat[ord[i]])
                r++;
            if (color[ord[i]] != r)
                changed = true;
            color[ord[i]] = r;
        }
        if (!changed)
            break;
    }
    Masks w(m, 0);
    Bits p = 1;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < i; j++)
            if (e[ord[i]] & e[ord[j]]) {
                w[i] |= p;
                w[j] |= p;
                p <<= 1;
            }
    }
    for (int i = 0; i < m; i++) {
        int k = pc(e[ord[i]] & ~shared);
        for (int j = 0; j < k; j++) {
            w[i] |= p;
            p <<= 1;
        }
    }
    assert(p == (1ULL << n));
    sort(w.begin(), w.end());
    auto old = dict.find(w);
    if (old != dict.end())
        return old->second;
    int id = comps.size();
    dict.emplace(w, id);
    comps.emplace_back();
    Component &a = comps.back();
    a.rows = w;
    a.n = n;
    a.w = 0;
    shared = uni = 0;
    for (auto x : w) {
        shared |= uni & x;
        uni |= x;
    }
    assert(uni == p - 1);
    for (Bits r = shared; r; r &= r - 1)
        a.sha.push_back(low(r));
    for (Bits r : w) {
        auto fresh = r & ~shared;
        if (fresh) {
            a.prv.push_back({low(fresh), pc(fresh), pc(r)});
            a.w += 14 * (pc(r) == 2);
        }
    }
    if (n == 3 && m == 3 && a.prv.empty())
        a.w += 25;
    I parts[MAXN + 1] = {};
    coverage(w, 0, uni, 1, parts);
    a.y.fill(0);
    for (int j = 0; j <= dmax; j++) {
        Long t = 0;
        for (int k = j; k <= n; k++)
            if (parts[k])
                t += Long(parts[k]) * C[k][j];
        assert(t >= 0 && t <= C[n][j]);
        a.y[j] = I(t);
    }
    return id;
}
// Remove redundant marks and compress every forced singleton and isolated pair.
Move made(Masks e, int g = 0, int b = 0, int s = 1, int f = 0, int lo = 0, int hi = 1) {
    Move z{lo, hi, f, g, b, s, {}};
    sort(e.begin(), e.end(),
         [](Bits x, Bits y) { return pc(x) != pc(y) ? pc(x) < pc(y) : x < y; });
    int len = 0;
    for (Bits x : e) {
        assert(x);
        bool keep = true;
        for (int j = 0; j < len; j++)
            if ((e[j] & x) == e[j]) {
                keep = false;
                break;
            }
        if (keep)
            e[len++] = x;
    }
    e.resize(len);
    while (!e.empty()) {
        Bits u = e.back();
        e.pop_back();
        Masks r{u};
        bool again = true;
        while (again) {
            again = false;
            for (int i = int(e.size()) - 1; i >= 0; i--)
                if (e[i] & u) {
                    u |= e[i];
                    r.push_back(e[i]);
                    e[i] = e.back();
                    e.pop_back();
                    again = true;
                }
        }
        if (r.size() == 1 && pc(u) <= 2) {
            z.b++;
            z.s += pc(u) - 1;
        } else
            z.insert.push_back(make_component(std::move(r)));
    }
    return z;
}
Masks without(Masks e, Bits x) {
    e.erase(remove_if(e.begin(), e.end(), [&](Bits y) { return bool(y & x); }), e.end());
    return e;
}
vector<Move> const &local(int id) {
    auto &a = comps[id];
    if (a.ready)
        return a.local;
    a.ready = true;
    auto &v = a.local;
    const auto &e = a.rows;
    for (auto x : a.sha)
        v.push_back(made(without(e, x), 0, 1));
    for (auto u : a.prv) {
        Bits x = u.bit;
        if (u.private_count >= 2)
            v.push_back(made(without(e, x), 0, 1, 2));
        if (u.length == 2)
            v.push_back(made(without(e, x), 0, 1, 1, 0, 1, 1));
        Masks r = e;
        for (auto &y : r)
            y &= ~x;
        v.push_back(made(r, 1, 0, 1, 0, 0, u.length == 2 ? 0 : 1));
        if (u.length != 2)
            v.push_back(made(r, 2, 0, 1, 1, 0, 0));
        if (a.n + 1 <= rootN) {
            r = e;
            r.push_back(x | (1ULL << a.n));
            int k = u.length == 2 ? 0 : 1;
            v.push_back(made(r, 0, 0, 1, 1, k, k));
        }
        if ((single_layer || u.length == 3) && a.n + 2 <= rootN) {
            r = e;
            r.push_back(x | (3ULL << a.n));
            v.push_back(made(r, 0, 0, 1, 2, 0, single_layer && u.length == 3 ? 1 : 0));
        }
        for (auto w : a.prv)
            if (w.bit < x) {
                r = e;
                r.push_back(x | w.bit);
                v.push_back(made(r, 0, 0, 1, 0, 0, min(u.length, w.length) == 2 ? 0 : 1));
            }
    }
    return v;
}
vector<Move> const &mixed(int i, int j) {
    auto k = make_pair(i, j);
    auto old = cross.find(k);
    if (old != cross.end())
        return old->second;
    auto &r = cross[k];
    auto const &a = comps[i], &b = comps[j];
    assert(a.n + b.n <= rootN);
    Masks e = a.rows;
    for (auto x : b.rows)
        e.push_back(x << a.n);
    for (auto x : a.prv)
        for (auto y : b.prv) {
            e.push_back(x.bit | (y.bit << a.n));
            r.push_back(made(e, 0, 0, 1, 0, 0, min(x.length, y.length) == 2 ? 0 : 1));
            e.pop_back();
        }
    return r;
}
void show(FILE *out, int n, int d, int t, Vec const &E) {
    fprintf(out, "%d %d %d", n, d, t);
    int s = 0;
    for (int i : E) {
        for (auto x : comps[i].rows)
            fprintf(out, " %llu", (unsigned long long)(x << s));
        s += comps[i].n;
    }
    fprintf(out, "\n");
}
// Hints only move an obligation to the second stage. Match all masks exactly.
using Parameters = array<int, 3>;
map<Parameters, set<Masks>> early;
size_t unused = 0;
void read_hints(const char *name) {
    ifstream stream(name);
    assert(stream);
    string line;
    while (getline(stream, line)) {
        assert(!line.empty() && line.find_first_not_of("0123456789 ") == string::npos);
        istringstream row(line);
        int n, d, t;
        assert(row >> n >> d >> t);
        assert(0 <= d && d < n && n <= rootN && d <= rootD && 0 <= t && t < n - 1);
        Masks marks;
        row >> ws;
        while (!row.eof()) {
            Bits x;
            assert(row >> x);
            assert(x && x < (1ULL << n));
            marks.push_back(x);
            row >> ws;
        }
        Parameters key{n, d, t};
        assert(early[key].insert(marks).second);
        ++unused;
    }
    assert(stream.eof() && !stream.bad());
}
bool forward_early(int n, int d, int t, Vec const &E) {
    auto entry = early.find({n, d, t});
    if (entry == early.end())
        return false;
    int shift = 0;
    Masks marks;
    for (int i : E) {
        for (Bits x : comps[i].rows)
            marks.push_back(x << shift);
        shift += comps[i].n;
    }
    if (!entry->second.erase(marks))
        return false;
    --unused;
    return true;
}

bool hard(int n, int d, int t, Vec E) {
    ++calls;
    assert(n >= 0 && n <= MAXN && d >= 0 && d < n && d <= dmax);
    sort(E.begin(), E.end());
    E.push_back(n);
    E.push_back(d);
    auto [it, newly] = memo.emplace(E, t);
    if (!newly) {
        if (it->second >= t) {
            hits++;
            return true;
        }
        it->second = t;
    }
    E.pop_back();
    E.pop_back();
    if (++checked > upper)
        throw 0;
    int f = n, m = 0, w = 0, triples = 0;
    Poly u{}, z{};
    u[0] = 1;
    auto multiply = [&](Component const &a) {
        z.fill(0);
        for (int j = 0; j <= d; j++)
            if (u[j])
                for (int k = 0; k + j <= d; k++)
                    z[k + j] += u[j] * a.y[k];
        u = z;
    };
    for (int i : E) {
        const auto &a = comps[i];
        f -= a.n;
        m += a.rows.size();
        w += a.w;
        if (i == triple)
            ++triples;
        else
            multiply(a);
    }
    assert(f >= 0 && triples <= MAXN / 3);
    if (!single_layer && triples && t >= 0) {
        Long score = 0;
        for (int j = 0; j <= d; ++j)
            if (u[j])
                for (int l = triples; l + j <= d; ++l)
                    score += weight[triples][l] * u[j] * parity[f][d - l - j];
        if (score > (Long(scale) << t))
            return true;
    }
    for (int i = 0; i < triples; ++i)
        multiply(comps[triple]);
    I cnt = 0, prev = 0, total = 0;
    for (int j = 0; j <= d; j++) {
        cnt += u[j] * C[f][d - j];
        total += u[j] * parity[f][d - j];
        if (j < d)
            prev += u[j] * C[f][d - j - 1];
    }
    if (!cnt || (t >= n - 1 && t >= 0)) {
        fprintf(stderr, "Bad state cnt=%lld ", (long long)cnt);
        show(stderr, n, d, t, E);
        return false;
    }
    if (t < 0 || (single_layer ? cnt : total) > (1LL << t))
        return true;
    if (n - d == 1 || (n - d == 2 && n >= 5 && t < n - 2))
        return true;
    if (E.empty()) {
        const auto &layers = single_layer ? C : parity;
        for (int j = 0; j < d && 2 * j <= t; j++)
            if (layers[n - j][d - j] > (1LL << (t - 2 * j)))
                return true;
    }
    // The numerical cutoffs select the proof method and the response policy.
    if (Long(399) * prev <= Long(101) * cnt || forward_early(n, d, t, E)) {
        ++passes;
        show(stdout, n, d, t, E);
        return true;
    }
    const int threshold = single_layer ? 53 : 50;
    const int hi = 25 * (n - m - t) + w <= threshold; // Region A = 1, region B = 0.
    auto child = [&](const Move &q, int i = -1, int j = -1) {
        if (f < q.f || hi < q.lo || hi > q.hi)
            return true;
        if (n - d == 2 && q.f == 2 && !q.g && !q.b)
            return true;
        // Each unit beyond the first test compresses an isolated positive pair.
        if (q.s > 1)
            assert(n - d > q.g);
        Vec F = q.insert;
        for (int k = 0; k < (int)E.size(); k++)
            if (k != i && k != j)
                F.push_back(E[k]);
        if (hard(n - q.b - q.g, d - q.b, t - q.s, std::move(F)))
            return true;
        show(stderr, n, d, t, E);
        return false;
    };
    if (f >= 1 && !child({0, 1, 1, 1, 0, 1, {}}))
        return false;
    if (f >= 2 && !child(hi ? Move{1, 1, 2, 0, 1, 2, {}} : Move{0, 0, 2, 2, 0, 1, {}}))
        return false;
    if ((single_layer || !hi) && f >= 3 && n - d >= 3) {
        int x = triple;
        if (!child({0, 1, 3, 0, 0, 1, {x}}))
            return false;
    }
    for (int i = 0; i < (int)E.size(); i++) {
        if (i && E[i] == E[i - 1])
            continue;
        for (auto &q : local(E[i]))
            if (!child(q, i))
                return false;
        for (int j = i + 1; j < (int)E.size(); j++) {
            if (j > i + 1 && E[j] == E[j - 1])
                continue;
            for (auto &q : mixed(E[i], E[j]))
                if (!child(q, i, j))
                    return false;
        }
    }
    return true;
}
int main(int argc, char **argv) {
    assert(argc == 4 || argc == 5);
    rootN = atoi(argv[1]);
    rootD = atoi(argv[2]);
    rootT = atoi(argv[3]);
    assert(rootN == 46 && rootD == 15 && rootT == 43);
    dmax = rootD;
    assert(rootN <= MAXN && 0 < dmax && dmax < rootN && dmax <= MAXD);
    assert(0 <= rootT && rootT < rootN - 1);
    for (int i = 0; i <= MAXN; i++) {
        C[i][0] = C[i][i] = 1;
        for (int j = 1; j < i; j++)
            C[i][j] = C[i - 1][j] + C[i - 1][j - 1];
    }
    prepare_weights();
    single_layer = (rootN == 37);
    assert(argc == (single_layer ? 4 : 5));
    if (!single_layer)
        read_hints(argv[4]);
    triple = make_component({7});
    auto start = chrono::steady_clock::now();
    bool ok = false;
    try {
        ok = hard(rootN, rootD, rootT, {});
    } catch (int) {
        fprintf(stderr, "limit\n");
    }
    if (fflush(stdout) != 0 || ferror(stdout) || unused != 0)
        ok = false;
    fprintf(stderr,
            "success=%d calls=%llu checked=%llu hits=%llu points=%llu components=%zu elapsed "
            "%.3f\n",
            int(ok), (unsigned long long)calls, (unsigned long long)checked,
            (unsigned long long)hits, (unsigned long long)passes, comps.size(),
            chrono::duration<double>(chrono::steady_clock::now() - start).count());
    return ok ? 0 : 1;
}
