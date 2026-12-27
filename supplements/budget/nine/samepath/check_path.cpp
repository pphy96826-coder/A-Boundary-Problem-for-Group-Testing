// Adaptive OR testing with width <=4. Each positive large test and
// only the first negative large test on a path are charged.
// c=1 means that the first negative large test has not yet occurred.
// Print signed branch suggestions for the independent replay if requested.
// reject() returns true only for a proved impossibility.
// Its false returns, including all search limits, make no assertion.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <map>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;
using Pools = vector<int>;
using State = tuple<int, int, int, int, int, Pools>;
map<State, int> memo;
int C[30][30];
bool boundary_proved = false;
bool width_four = false; // both finite width phases
int phase = 0;
FILE *hints = nullptr;

int size_of(int x) { return __builtin_popcount(unsigned(x)); }
int low(int x) { return x & -x; }
int pair_bound(int n, int d) { return min(n-1, (n+3*d)/2-1); }

// Used only after verifying M(3d,d) for d = 1,...,8.
int bound[30][10][11][2] = {};
int basic(int n, int d, int b, int c) {
    if (d <= 0 || n <= d || d > 9) return 0;
    // Once a bound is available for c=1 at budget nine, it also
    // applies for c=0 at budget eight since the suffix cost drops by
    // at most one. For d=9 do not apply it at larger budgets.
    bool eligible=(phase==2 && b<=8+c);
    int v=0;
    if (d<=8 || eligible) v=b<d ? pair_bound(n,d) : min(n-1,3*d-1);
    if (d==8 && n>=26 && eligible) v=max(v,24);
    if (d <= 7 && n >= 3*d+2) v = max(v, 3*d);
    while ((1 << v) < C[n][d]) ++v;
    return v;
}
int lower(int n, int d, int b, int c) {
    if (d <= 0 || n <= d || d > 9) return 0;
    return width_four ? bound[n][d][b][c] : basic(n,d,b,c);
}
// Strengthen the width-four bounds by considering all three first-test
// types. The negative branch of a charged test can lose at most four items.
int derive(int n, int d, int b, int c) {
    if (d <= 0 || n <= d || d > 9) return 0;
    int v = basic(n,d,b,c);
    if (n == d+1) return n-1;
    int ordinary = min(1+lower(n-1,d,b,c),
                       max(1+lower(n-2,d,b,c),2+lower(n-1,d-1,b,c)));
    if (b) ordinary = min(ordinary,
                          max(1+lower(n-4,d,b-c,0),2+lower(n-1,d-1,b-1,c)));
    return max(v,ordinary);
}

// Search directly on up to 64 candidates. Running out of effort is inconclusive.
using Bits = std::uint64_t;
bool tiny(const Bits* columns, int n, Bits rows, int h, int b, int c, int& fuel) {
    int z = __builtin_popcountll(rows);
    if (z <= h+1 || fuel < 0) return false;
    if (z > (1<<h)) return true;
    // Four candidates in two levels require a 2-2 split. Any union of
    // size two uses either one column or two distinct singleton columns.
    if (h == 2) {
        Bits one = 0;
        for (int i=0; i<n; ++i) {
            Bits v = columns[i] & rows;
            int t = __builtin_popcountll(v);
            if (t==2 || (t==1 && one && one!=v)) return false;
            if (t==1) one=v;
        }
        return true;
    }
    int half = 1 << (h-1), count = 0;
    Bits distinct[29];
    for (int i=0; i<n; ++i) {
        Bits col = columns[i] & rows;
        if (col && __builtin_popcountll(col) <= half &&
            find(distinct,distinct+count,col) == distinct+count)
            distinct[count++] = col;
    }

    if (h >= 4 && --fuel < 0) return false;
    auto search = [&](auto&& self, int start, Bits hit, int size) -> bool {
        for (int i=start; i<count; ++i) {
            Bits w = hit | distinct[i];
            int m = __builtin_popcountll(w);
            if (w == hit || m > half) continue;
            if (z-m <= half) {
                auto impossible=[&](bool positive) {
                    int cost=(size>=3 && (positive || c));
                    int next=c && (positive || size<=2);
                    return tiny(columns,n,positive ? w:rows^w,h-1,b-cost,next,fuel);
                };
                if (!impossible(2*m>=z) && !impossible(2*m<z)) return false;
            }
            if (m < half && size < (b ? 4 : 2) &&
                !self(self,i+1,w,size+1)) return false;
        }
        return true;
    };
    return search(search,0,0,1);
}

// Fix some items as defective. Once the surviving positive pools are
// disjoint, restrict them to pairs and compress. A first query touching
// a fixed defective or one of those pairs may yield a stronger bound.
bool restrictions(int n, int d, int h, int b, const Pools& p,
                  int& forbidden, int& forbidden_large, int c, int fixed = 0) {
    int seen = 0, overlap = 0, t = 0, biggest = 0, second = 0;
    for (int x : p) if (!(x & fixed)) {
        ++t;
        overlap |= seen & x;
        seen |= x;
        int w = size_of(x);
        if (w >= biggest) { second = biggest; biggest = w; }
        else second = max(second, w);
    }
    if (overlap) {
        if (size_of(fixed) < 2)
            for (; overlap; overlap &= overlap-1)
                if (restrictions(n,d,h,b,p,forbidden,forbidden_large,c,
                                 fixed | low(overlap))) return true;
        return false;
    }
    int m = n-size_of(fixed)-t, f = d-size_of(fixed)-t;
    if (f < 0) return false;
    // With one pool of size w left uncompressed, prepend its test.
    // If the negative branch is cheap, the positive one must be hard.
    auto residual = [&](int w, int budget) {
        int v = lower(m,f,budget,c);
        if (w >= 3) {
            int need = lower(m+1,f+1,budget+1,c)-2;
            int items = m+1-w;
            if (items <= f+1 || pair_bound(items,f+1) <= need)
                v = max(v,need);
        }
        return v;
    };
    int v = residual(biggest,b);
    if (h-t < v) return true;
    if (h-t-1 < v) forbidden |= fixed;
    if (b) {
        if (h-t-1 < residual(biggest,b-1)) forbidden_large |= fixed;
        if (h-t < residual(second,b-1)) forbidden_large |= seen;
    }
    return false;
}

// A state consists of n items, d defectives, h tests, a budget b,
// the first-negative flag c and positive pools. First reduce positive singletons and isolated pairs.
bool reject(int n, int d, int h, int b, Pools pools, int level = 2, int c = 0) {
    if (h < 0 || n < 2 || d <= 0 || d >= n || h >= pair_bound(n,d))
        return false;
    b = min(b,h);
    sort(pools.begin(),pools.end());
    Pools p;
    for (int x : pools)
        if (none_of(p.begin(),p.end(),[&](int y){ return (x&y) == y; }))
            p.push_back(x);
    if (!p.empty() && !p[0]) return false;
    for (int x : p) if (size_of(x) <= 2 &&
         none_of(p.begin(),p.end(),[&](int y){ return y != x && (x&y); })) {
        Pools rest;
        for (int y : p) if (y != x) rest.push_back(y);
        return reject(n-1,d-1,h+1-size_of(x),b,rest,level,c);
    }
    int k = int(p.size());
    constexpr int limits[][3] = {{4,7,14},{4,9,19}};
    if (k > (boundary_proved ? limits[width_four][level] : 8)) return false;

    // This ordering is a heuristic. The key still carries the full incidence data.
    if (width_four) {
        vector<pair<int,int>> rank;
        for (int x : p) {
            int score = 0;
            for (int y : p) score += (size_of(y) == 2 ? 1 : 128) * size_of(x&y);
            rank.emplace_back(score,x);
        }
        sort(rank.begin(),rank.end());
        for (int i=0; i<k; ++i) p[i] = rank[i].second;
    }
    // Relabel by incidence columns. Store the full relabeled pools.
    map<int,int> labels;
    for (int i = 0; i < k; ++i)
        for (int x = p[i]; x; x &= x-1) labels[low(x)] |= 1 << i;
    if (int(labels.size()) > n) abort();
    Pools col(n);
    int j = 0;
    for (auto entry : labels) col[j++] = entry.second;
    sort(col.begin(),col.end());
    fill(p.begin(),p.end(),0);
    for (int i = 0; i < n; ++i)
        for (int a = 0; a < k; ++a)
            if (col[i] & (1 << a)) p[a] |= 1 << i;
    sort(p.begin(),p.end());
    State key{n,d,h,b,c,p};
    auto found = memo.find(key);
    // 3 certifies rejection. Values 0,1,2 mark inconclusive searches.
    if (found != memo.end() && found->second >= level) return found->second == 3;
    int forbidden = 0, forbidden_large = 0;
    if (boundary_proved &&
        restrictions(n,d,h,b,p,forbidden,forbidden_large,c)) return true;

    Pools cells, unions{0}, direct;
    for (int i = 0; i < n; ++i) {
        if (!i || col[i-1] != col[i]) cells.push_back(0);
        cells.back() |= 1 << i;
    }

    // For small families or many positive pools enumerate the sets.
    // Branch on the first defective in an unmet pool, or in all free items.
    bool sparse = boundary_proved && (h <= 6 || k >= 6);
    if (sparse) {
        auto generate = [&](auto&& self, int available, int fixed, int left) -> void {
            if (left > size_of(available) || int(direct.size()) > (1 << h)) return;
            int next = available;
            for (int x : p) if (!(x & fixed)) {
                int a = x & available;
                if (!a || !left) return;
                if (size_of(a) < size_of(next)) next = a;
            }
            if (!left) { direct.push_back(fixed); return; }
            for (; next; next &= next-1) {
                available &= ~low(next);
                self(self,available,fixed | low(next),left-1);
            }
        };
        generate(generate,(1 << n)-1,0,d);
        if (int(direct.size()) > (1 << h)) return true;
        if (int(direct.size()) <= h+1) return false;
        int some = 0, all = (1 << n)-1;
        for (int x : direct) { some |= x; all &= x; }
        if (all || size_of(some) < n) {
            Pools rest;
            for (int x : p) if (!(x & all)) rest.push_back(x & some);
            bool bad = reject(size_of(some ^ all),d-size_of(all),h,b,rest,level,c);
            memo[key] = bad ? 3 : level;
            return bad;
        }
        // A candidate whose i-th item is dispensable for all known
        // positives gives a restriction with d-1 fixed defectives.
        if (width_four) {
            int need = lower(n-d+1,1,b,c), after_charge = b ? lower(n-d+1,1,b-1,c) : 0;
            if (h <= max(need,after_charge)) for (int a : direct) {
                int free = a;
                for (int x : p) {
                    int y = x & a;
                    if (size_of(y) == 1) free &= ~y;
                }
                if (!free) continue;
                if (h < need) return true;
                int fixed = size_of(free) == 1 ? a^free : a;
                if (h <= need) forbidden |= fixed;
                if (h <= after_charge) forbidden_large |= fixed;
            }
            if (h<=5 || (h==6 && (phase==1 || level<2))) {
                Bits columns[29] = {};
                int z = int(direct.size());
                for (int i=0; i<z; ++i)
                    for (int a=direct[i]; a; a&=a-1)
                        columns[__builtin_ctz(unsigned(a))] |= Bits(1) << i;
                int full = phase == 1 ? (h==6 ? 9000 : 15000) : 900;
                int fuel = level == 2 ? full : level == 1 ? 80 : 10;
                bool bad = tiny(columns,n,~Bits(0)>>(64-z),h,b,c,fuel);
                memo[key] = bad ? 3 : level;
                return bad;
            }
        }
    } else {
        for (int x : p) {
            int z = int(unions.size());
            for (int i = 0; i < z; ++i) unions.push_back(x | unions[i]);
        }
    }
    auto negative = [&](int q) {
        if (sparse) {
            int count = 0;
            for (int x : direct) count += !(x & q);
            return count;
        }
        long long count = 0;
        for (int i = 0; i < int(unions.size()); ++i)
            count += (size_of(i)%2 ? -1 : 1) * C[n-size_of(unions[i] | q)][d];
        return int(count);
    };
    int z = negative(0);
    // Skip certain negative branches of an opening with disjoint triples.
    // This is an inconclusive exit. A rejection must use another branch.
    if (d==9 && n==26 && h>=20 && h<=25 && b==h-17 && k==25-h) {
        int seen=0;
        for (int x:p) if (size_of(x)==3) seen|=x;
        if (size_of(seen)==3*k) return false;
    }
    if (width_four && d==8 && b==h-14 &&
        ((n==23 && h==22-k && k<=4) || (n==22 && h==17 && k==5))) {
        int seen = 0;
        for (int x : p) if (size_of(x)==3) seen |= x;
        if (size_of(seen)==3*k) return false;
    }
    if (z > (1 << h)) return true;
    if (z <= h+1) return false;

    // One prefix per cell size. A larger test can be shrunk to n-h
    // items since a negative answer then leaves at most h items.
    int half = 1 << (h-1), cap = min(n-h,b ? (width_four ? 4 : n) : 2);
    vector<tuple<int,int,int,int>> tests;
    auto enumerate = [&](auto&& self, int start, int q, int size) -> void {
        for (int i = start; i < int(cells.size()); ++i) {
            int t = q, w = size;
            for (int m = cells[i]; m && w < cap; m &= m-1) {
                t |= low(m);
                ++w;
                if ((t & forbidden) || (w >= 3 && (t & forbidden_large))) break;
                int no = negative(t);
                if (!no || z-no > half) break;
                if (no <= half && no < z) {
                    int score = abs(z-2*no) + (width_four && w>=3 ? z/50 : 0);
                    tests.emplace_back(score,w,t,no);
                }
                self(self,i+1,t,w);
            }
        }
    };
    enumerate(enumerate,0,0,0);
    sort(tests.begin(),tests.end());

    // Subset pruning must preserve the cost of a failed negative child.
    Pools hard_yes, hard_no;
    for (const auto& test : tests) {
        int w = get<1>(test), q = get<2>(test), no = get<3>(test);
        if (any_of(hard_yes.begin(),hard_yes.end(),
                   [&](int x){ return (x&q) == x; })) continue;
        if (any_of(hard_no.begin(),hard_no.end(),
                   [&](int x){ return (x&q) == q && (w >= 3 || size_of(x) < 3); }))
            continue;
        auto child = [&](bool positive, int effort) {
            Pools next = p;
            if (positive) next.push_back(q);
            else for (int& x : next) x &= ~q;
            int cost = (c || positive) && w>=3;
            int nc = c && (positive || w<3);
            if (!reject(n-(positive ? 0 : w),d,h-1,b-cost,next,effort,nc)) return false;
            (positive ? hard_yes : hard_no).push_back(q);
            return true;
        };
        bool first = boundary_proved ? 200LL*no < 77LL*z : 40LL*no < 17LL*z;
        if (n==29 && d==9 && k==6 && h==20 && w==4) first=true;
        bool bad = false;
        int start = (boundary_proved && h >= 9) ? 0 : level;
        for (int e = start; e <= level && !bad; ++e)
            bad = child(first,e) || child(!first,e);
        if (!bad) { memo[key] = level; return false; }
    }
    if (hints) {
        fprintf(hints,"%d %d %d %d %d %d %zu", phase,n,d,h,b,c,p.size());
        for (int x:p) fprintf(hints," %d",x);
        for (auto *list:{&hard_yes,&hard_no}) {
            fprintf(hints," %zu",list->size());
            for (int x:*list) fprintf(hints," %d",x);
        }
        fputc('\n',hints);
    }
    memo[key] = 3;
    return true;
}

int main(int argc,char **argv) {
    if (argc==2) {
        hints=fopen(argv[1],"w");
        if (!hints) return 2;
    } else if (argc!=1) return 2;
    for (int n = 0; n <= 29; ++n) {
        C[n][0] = C[n][n] = 1;
        for (int d = 1; d < n; ++d) C[n][d] = C[n-1][d]+C[n-1][d-1];
    }
    // The budget is vacuous in phase zero.
    for (int d=1;d<=8;++d)
        if (!reject(3*d,d,3*d-2,3*d-2,{})) return 1;
    printf("Eight unrestricted boundary checks passed (%zu cache entries).\n",memo.size());
    boundary_proved = true;
    width_four = true;
    for (phase=1; phase<=2; ++phase) {
        memo.clear();
        int population=phase==1 ? 26:29;
        int defects=phase==1 ? 8:9;
        int height=population-3;
        for (int n=2; n<=population; ++n)
            for (int d=1; d<=defects && d<n; ++d)
                for (int b=0;b<=10;++b)
                    for (int c=0;c<2;c++) bound[n][d][b][c] = derive(n,d,b,c);
        if (!reject(population,defects,height,9,{},2,1)) return 1;
        printf("Height %d with at most nine combined charges at width <= 4 is impossible "
               "on (%d,%d) (%zu cache entries).\n",height,population,defects,memo.size());
    }
    if (hints && fclose(hints)!=0) return 2;
}
