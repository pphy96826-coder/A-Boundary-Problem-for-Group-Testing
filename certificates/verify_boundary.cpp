// Standalone C++17. Compile with c++ -O3 -std=c++17 verify_boundary.cpp -o verify
// True proves the budget insufficient. False makes no claim.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using Masks = vector<int>;
using State = tuple<int, int, int, Masks>;
map<State, bool> memo;
int C[28][28];
int bits(int x) { return __builtin_popcount(unsigned(x)); }

bool reject(int n, int d, int h, Masks pools) {
    if (h < 0 || h >= n-1 || d <= 0 || d >= n) return false;

    // Proper submasks precede supersets in numerical order.
    sort(pools.begin(), pools.end());
    Masks p;
    for (int x : pools)
        if (none_of(p.begin(), p.end(), [=](int y){ return (x & y) == y; }))
            p.push_back(x);
    if (!p.empty() && !p.front()) return false;
    for (int x : p) {
        if (bits(x) <= 2 && none_of(p.begin(), p.end(), [=](int y){ return x != y && (x & y); })) {
            Masks rest;
            for (int y : p) if (x != y) rest.push_back(y);
            return reject(n-1, d-1, h+1-bits(x), rest);
        }
    }
    if (p.size() > 8) return false;

    // Relabel all marked items by sorting their incidence columns.
    map<int, int> labels;
    for (int i = 0; i < int(p.size()); ++i)
        for (int x = p[i]; x; x &= x-1) labels[x & -x] |= 1 << i;
    Masks cols;
    for (auto entry : labels) cols.push_back(entry.second);
    sort(cols.begin(), cols.end());
    fill(p.begin(), p.end(), 0);
    for (int j = 0; j < int(cols.size()); ++j)
        for (int i = 0; i < int(p.size()); ++i)
            if (cols[j] & (1 << i)) p[i] |= 1 << j;
    sort(p.begin(), p.end());
    State key{n, d, h, p};
    auto found = memo.find(key);
    if (found != memo.end()) return found->second;

    // Cells of interchangeable items and all unions for inclusion-exclusion.
    Masks cells{(1 << n)-1}, unions{0};
    for (int x : p) {
        Masks next;
        for (int c : cells) for (int y : {c & x, c & ~x}) if (y) next.push_back(y);
        cells.swap(next);
        int k = int(unions.size());
        for (int i = 0; i < k; ++i) unions.push_back(unions[i] | x);
    }
    auto negative = [&](int q) {
        long long t = 0;
        for (int i = 0; i < int(unions.size()); ++i)
            t += (bits(i) % 2 ? -1 : 1) * C[n-bits(q | unions[i])][d];
        return int(t);
    };
    int z = negative(0);
    if (z > (1 << h)) return true;
    if (z <= h+1) return false;
    int half = 1 << (h-1);

    // One prefix per possible size in each cell. There is no test size limit.
    vector<tuple<int, int, int, int>> tests;
    auto visit = [&](auto&& self, int start, int q) -> void {
        for (int i = start; i < int(cells.size()); ++i) {
            int r = q;
            for (int c = cells[i]; c; c &= c-1) {
                r |= c & -c;
                int t = negative(r);
                if (t == 0 || z-t > half) break;
                if (t < z && t <= half) tests.emplace_back(abs(z-2*t), bits(r), r, t);
                self(self, i+1, r);
            }
        }
    };
    visit(visit, 0, 0);
    sort(tests.begin(), tests.end());

    // Hard positive branches cover supersets. Hard negative branches cover subsets.
    Masks hardYes, hardNo;
    for (auto test : tests) {
        int q = get<2>(test), t = get<3>(test);
        if (any_of(hardYes.begin(), hardYes.end(), [=](int x){ return (q & x) == x; })) continue;
        if (any_of(hardNo.begin(), hardNo.end(), [=](int x){ return (q & x) == q; })) continue;
        Masks yes = p, no = p;
        yes.push_back(q);
        for (int& x : no) x &= ~q;
        auto minus = [&]{ return reject(n-bits(q), d, h-1, no); };
        bool firstNo = 40*t >= 17*z;  // search order only
        if (firstNo && minus()) hardNo.push_back(q);
        else if (reject(n, d, h-1, yes)) hardYes.push_back(q);
        else if (!firstNo && minus()) hardNo.push_back(q);
        else return memo[key] = false;
    }
    return memo[key] = true;
}

int main() {
    for (int n = 0; n <= 27; ++n) {
        C[n][0] = C[n][n] = 1;
        for (int d = 1; d < n; ++d) C[n][d] = C[n-1][d-1] + C[n-1][d];
    }
    vector<pair<int, int>> targets;
    for (int d = 1; d <= 8; ++d) targets.emplace_back(3*d, d);
    for (auto target : vector<pair<int, int>>{{23,7},{24,7},{25,8},{26,8},{26,9},{27,9}})
        targets.push_back(target);
    for (auto target : targets) {
        int n = target.first, d = target.second;
        int h = min(n-2, 2*d+6);
        if (!reject(n, d, h, {})) {
            cerr << "Unresolved M(" << n << "," << d << ") at height " << h << endl;
            return 1;
        }
        cout << "M(" << n << "," << d << ") >= " << h+1 << endl;
    }
    cout << memo.size() << " cached states" << endl;
    return 0;
}
