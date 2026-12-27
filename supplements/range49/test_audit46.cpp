// Regression tests using labelled minimax without query or item symmetries.
#define main certificate_entry
#include "audit46.cpp"
#undef main
#include <sstream>

struct Board {
    Rows candidates, yes;
    map<Mask, int> memo;
    int n;
    Board(int size, int d) : n(size) {
        for (Mask v = 0; v <= all(n); ++v)
            if (bits(v) == d)
                candidates.push_back(v);
        require(candidates.size() < 64, "test board too large");
        for (Mask q = 0; q <= all(n); ++q) {
            Mask m = 0;
            for (size_t i = 0; i < candidates.size(); i++)
                if (q & candidates[i])
                    m |= Mask(1) << i;
            yes.push_back(m);
        }
    }
    Mask family(const Rows &rows) const {
        Mask subset = all(int(candidates.size()));
        for (Mask r : rows)
            subset &= yes.at(r);
        return subset;
    }
    int height(Mask m) {
        int count = bits(m);
        if (count <= 1)
            return 0;
        auto it = memo.find(m);
        if (it != memo.end())
            return it->second;
        int h = n - 1, lb = 0;
        while ((1 << lb) < count)
            ++lb;
        for (Mask y : yes) {
            if (h == lb)
                break;
            Mask a = y & m, b = m ^ a;
            if (!a || !b || max(bits(a), bits(b)) > (1 << (h - 2)))
                continue;
            h = min(h, 1 + max(height(a), height(b)));
        }
        memo[m] = h;
        return h;
    }
};
map<pair<int, int>, Board> boards;
Board &game(int n, int d) {
    return boards.try_emplace(make_pair(n, d), n, d).first->second;
}
long long families = 0, openTrees = 0;
void check_family(int n, const Rows &p) {
    auto counts = count_sets(p, n, 0);
    for (int d = 0; d < n; d++) {
        auto &g = game(n, d);
        Mask feasible = g.family(p);
        require(bits(feasible) == counts[d], "incorrect candidate count");
        if (!feasible)
            continue;
        ++families;
        int h = g.height(feasible);
        State s{n, d, h, 0, {}};
        require(reduce(s, p), "nonempty state rejected");
        auto &sub = game(s.n, s.d);
        auto m = sub.family(s.masks());
        require(m && sub.height(m) <= s.h, "reduction overclaims");
        require(!closed(s), "leaf bound exceeds exact optimum");
        if (s.h == 0 || bits(m) <= 1)
            continue;
        bool open = false;
        ostringstream trace;
        auto old = cerr.rdbuf(trace.rdbuf());
        try {
            QueryCheck(s).check();
        } catch (const runtime_error &err) {
            open = string(err.what()) == "missing proof of a branch";
        }
        cerr.rdbuf(old);
        require(open, "accepted false lower bound");
        ++openTrees;
    }
}
void small() {
    for (int n = 2; n <= 5; n++) {
        check_family(n, {});
        for (Mask r = 1; r <= all(n); r++) {
            check_family(n, {r});
            for (Mask q = 1; q < r; q++) {
                check_family(n, {q, r});
                for (Mask p = 1; p < q; p++)
                    check_family(n, {p, q, r});
            }
        }
    }
    for (const Rows &p : vector<Rows>{{},
                                      {7, 56},
                                      {7, 24},
                                      {3, 12, 48},
                                      {3, 5, 6},
                                      {6, 11, 12},
                                      {3, 12, 21, 48},
                                      {3, 6, 12, 24, 17},
                                      {3, 6, 7, 8, 12, 48},
                                      {3, 6, 12, 24, 48, 33}})
        check_family(6, p);
    require(game(4, 1).height(game(4, 1).family({15})) == 2, "four-item minimax");
    State a{4, 1, 1, 0, {}}, b{6, 3, 4, 0, {}}, c = b;
    require(reduce(a, {15, 1}) && a.n == 3 && a.d == 0 && a.h == 1 && !a.k && a.rest.empty(),
            "four-item defective pin");
    require(reduce(b, {3, 6, 1}) && b.n == 4 && b.d == 1 && b.h == 3 && b.rest.empty(),
            "private pin followed by compression");
    require(reduce(c, {3, 6, 2}) && c.n == 5 && c.d == 2 && c.h == 4 && c.rest.empty(),
            "shared pin");
    cout << families << " nonempty families checked, " << openTrees
         << " solvable trees rejected as certificates.\n";
}
void symmetry() {
    // Triangular prism and K3,3 have the same row sizes and overlap invariant.
    Rows a{3, 5, 6, 24, 40, 48, 9, 18, 36};
    Rows b{9, 17, 33, 10, 18, 34, 12, 20, 36};
    sort(a.begin(), a.end());
    sort(b.begin(), b.end());
    require(invariant(a) == invariant(b) && !equiv(a, b), "coarse invariant collision");
    require(component(a) != component(b), "nonisomorphic graphs merged");
    IDs order = {0, 1, 2, 3, 4, 5};
    do {
        Rows q;
        for (auto r : a) {
            Mask t = 0;
            for (int i = 0; i < 6; i++)
                if (r & (Mask(1) << i))
                    t |= Mask(1) << order[i];
            q.push_back(t);
        }
        sort(q.begin(), q.end());
        require(component(q) == component(a), "isomorphic labels split");
    } while (next_permutation(order.begin(), order.end()));
    // Nine disjoint positive triples. Check all 4^9 intersection cardinality
    // vectors against the 55 informative shapes, then verify all 16 counts.
    map<pair<int, int>, long long> orbits;
    for (int code = 0; code < (1 << 18); code++) {
        int u = code, a = 0, b = 0;
        bool hitsAll = false;
        for (int j = 0; j < 9; j++, u /= 4) {
            a += u % 4 == 1;
            b += u % 4 == 2;
            hitsAll |= u % 4 == 3;
        }
        if (!hitsAll)
            ++orbits[{a, b}];
    }
    require(orbits.size() == 55, "missing triple shapes");
    State t{46, 15, 34, 9, {}};
    for (auto [shape, multiplicity] : orbits) {
        auto [u, v] = shape;
        Mask q = 0;
        Poly p = triples[9 - u - v];
        for (int i = 0; i < u + v; i++) {
            q |= Mask(i < v ? 3 : 1) << (3 * i);
            p = times(p, i < v ? Poly{0, 1} : Poly{0, 2, 1});
        }
        require(multiplicity == C[9][u] * C[9 - u][v], "incorrect orbit size");
        require(p == count_sets(t.masks(), 27, q), "triple-avoidance mismatch");
    }
    cout << "All 720 prism relabellings, a nonisomorphic collision and 262144 triple patterns "
            "checked.\n";
}
int main() try {
    init();
    symmetry();
    small();
    return 0;
} catch (const exception &e) {
    cerr << "Regression failed: " << e.what() << "\n";
    return 1;
}
