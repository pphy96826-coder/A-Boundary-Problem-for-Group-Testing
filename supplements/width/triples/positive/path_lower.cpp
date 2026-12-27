// Width-three OR testing with a path budget of nine positive triples.
// C++20, no input files. Only a zero exit code confirms the lower bound.
// The first search is the width-only verifier specialized to rejection.
// The second search allows an extra cost only for positive triples.
// Neither part uses an external table of numerical lower bounds.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace unlimited {
using namespace std;
using Mask = uint32_t;
using Rows = vector<Mask>;
using Word = uint64_t;
constexpr int N = 26;
constexpr int width = 3;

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
        if (--remaining < 0) return true;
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
                if (remaining < 0) return true;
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
            return solve(subset(f,low(x),true),e,h-1);
        }
    }
    Rows cells;
    auto& memo = table[signature(e,u,d,cells)];
    if (h <= memo.lo) return false;
    if (h >= memo.hi) return true;
    if (h <= 6) {
        Small s;
        for (int i = 0; i < z; ++i)
            for (Mask b = f[i]; b; b &= b-1)
                s.cols[countr_zero(b)] |= Word(1) << i;
        bool ans = s.solve(~Word(0) >> (64-z),h);
        (ans ? memo.hi : memo.lo) = h;
        return ans;
    }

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

// No budget in this section. Reuse only sound negative answers.
// A true result is inconclusive and stops the certificate.
bool confirm() {
    for (int d=1; d<=8; ++d) {
        Rows cases;
        generate(cases,(1u << (3*d))-1,0,d);
        if (solve(cases,{},3*d-2)) return false;
    }
    puts("Eight width-three boundary checks passed."); fflush(stdout);
    table.clear();
    Rows a,p;
    generate(a,(1u<<26)-1,0,8);
    for(int i=0; i<=5; ++i) {
        if(solve(a,p,23-i)) return false;
        Mask q=i==5?(1u | (3u<<15)):(7u<<(3*i));
        a=subset(a,q,true);
        p.push_back(q);
    }
    if(solve(a,p,17)) return false;
    puts("Seven width-three residual checks passed."); fflush(stdout);
    table.clear();
    return true;
}

} // namespace unlimited

namespace limited {
using namespace std;
// Reorder the incidence rows; ties need not be canonical.
template<class T>
void order_edges(vector<T>& p) {
    const int m = int(p.size());
    if (m <= 1 || m > 24) return;
    uint32_t label[24], old[24];
    int index[24];
    for (int i=0; i<m; ++i) {
        label[i] = popcount(unsigned(p[i]));
        index[i] = i;
    }
    for (int round=0; round<4; ++round) {
        uint32_t cols[29] = {};
        for (int i=0; i<m; ++i) {
            uint32_t x = label[i]+7398763;
            x *= 0x85ebca6bu;
            x ^= x>>13;
            x *= 0xc2b2ae35u;
            for (T a=p[i]; a; a&=a-1)
                cols[countr_zero(unsigned(a))] += x;
        }
        for (int i=0; i<m; ++i) {
            old[i] = label[i];
            uint32_t x=0;
            for (T a=p[i]; a; a&=a-1) {
                uint32_t v=cols[countr_zero(unsigned(a))]*0x9e3779b9u;
                v ^= v >> 16;
                x += v*0x7feb352du;
            }
            label[i]=x;
        }
        sort(index,index+m,[&](int i,int j){
            return old[i]!=old[j]?old[i]<old[j]:label[i]!=label[j]?label[i]<label[j]:p[i]<p[j];
        });
        uint32_t c=0,v=0,u=0;
        bool changed=false;
        for (int t=0;t<m;++t) {
            int i=index[t];
            if(t&&old[i]==u&&label[i]!=v)changed=true;
            if(!t||old[i]!=u||label[i]!=v)++c;
            v=label[i];u=old[i];
            label[i]=c;
        }
        if(!changed||c==uint32_t(m))break;
    }
    T q[24];for(int i=0;i<m;++i)q[i]=p[index[i]];
    for(int i=0;i<m;++i)p[i]=q[i];
}
using Pools = vector<int>;
using State = tuple<int, int, int, int, Pools>;
struct Hash {
    size_t operator()(const State& s)const noexcept {
        const auto& [n,d,h,b,p]=s;
        size_t x=size_t(n)+(size_t(d)<<5)+(size_t(h)<<10)+(size_t(b)<<15);
        for(int y:p) x=(x^(x>>17)^unsigned(y))*0x9e3779b9u;
        return x^(x>>16);
    }
};
unordered_map<State,int,Hash> memo;
int C[30][30];

int size_of(int x) { return popcount(unsigned(x)); }
int low(int x) { return x & -x; }
int pair_bound(int n, int d) { return min(n-1, (n+3*d)/2-1); }

// Used after verifying the width-three boundaries for d = 1,...,8.
int bound[30][10][28] = {};
int lower(int n, int d, int b) {
    if (d <= 0 || n <= d || d > 9) return 0;
    return bound[n][d][b];
}
int derive(int n, int d, int b) {
    if (d <= 0 || n <= d || d > 9) return 0;
    int v = b < d ? pair_bound(n,d) : min(n-1, 3*d-1);
    if (d <= 8 && n >= 3*d+2) v = max(v, 3*d);

    int count = C[n][d];
    while ((1 << v) < count) ++v;
    if (n == d+1) return n-1;
    int ordinary = min(1+lower(n-1,d,b), max(1+lower(n-2,d,b),2+lower(n-1,d-1,b)));
    if (b) ordinary = min(ordinary, max(1+lower(n-3,d,b),2+lower(n-1,d-1,b-1)));
    return max(v,ordinary);
}

// Search directly on up to 64 candidates. Running out of effort is inconclusive.
using Bits = std::uint64_t;
bool tiny(const Bits* columns, int n, Bits rows, int h, int b, int& fuel) {
    int z = popcount(rows);
    if (z <= h+1 || fuel < 0) return false;
    if (z > (1<<h)) return true;
    if (h == 2) {
        Bits one = 0;
        for (int i=0; i<n; ++i) {
            Bits v = columns[i] & rows;
            int t = popcount(v);
            if (t==2 || (t==1 && one && one!=v)) return false;
            if (t==1) one=v;
        }
        return true;
    }
    int half = 1 << (h-1), count = 0;
    Bits distinct[29];
    for (int i=0; i<n; ++i) {
        Bits c = columns[i] & rows;
        if (c && popcount(c) <= half &&
            find(distinct,distinct+count,c) == distinct+count)
            distinct[count++] = c;
    }

    if (h >= 4 && --fuel < 0) return false;
    auto search = [&](auto&& self, int start, Bits hit, int size) -> bool {
        for (int i=start; i<count; ++i) {
            Bits w = hit | distinct[i];
            int m = popcount(w);
            if (w == hit || m > half) continue;
            int rem = b-(size>=3);
            if (z-m <= half) {
                Bits first = 2*m >= z ? w : rows^w;
                if (!tiny(columns,n,first,h-1,first==w ? rem : b,fuel) &&
                    !tiny(columns,n,rows^first,h-1,first==w ? b : rem,fuel)) return false;
            }
            if (m < half && size < (b ? 3 : 2) &&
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
                  int& forbidden, int& forbidden_large, int fixed = 0) {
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
        if (size_of(fixed) < 3)
            for (; overlap; overlap &= overlap-1)
                if (restrictions(n,d,h,b,p,forbidden,forbidden_large,
                                 fixed | low(overlap))) return true;
        return false;
    }
    int m = n-size_of(fixed)-t, f = d-size_of(fixed)-t;
    if (f < 0) return false;
    // With one pool of size w left uncompressed, prepend its test.
    // If the negative branch is cheap, the positive one must be hard.
    auto residual = [&](int w, int budget) {
        int v = lower(m,f,budget);
        if (w >= 3) {
            int need = lower(m+1,f+1,budget+1)-2;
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
// and positive pools. First reduce positive singletons and isolated pairs.
bool reject(int n, int d, int h, int b, Pools pools, int level = 2) {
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
        return reject(n-1,d-1,h+1-size_of(x),b,rest,level);
    }
    int k = int(p.size());
    // Match a previously verified (26,8) family after fixing extra items.
    if(d>=8 && n-d>=18 && h<=23) {
        auto old_case = [&](int fixed) {
            int covered=0,t=0;
            for(int x:p) if(!(x&fixed)) {
                if(size_of(x)!=3)return false;
                covered|=x;++t;
            }
            return (t<=5 && h<=23-t && size_of(covered)==3*t) ||
                   (t==6 && h<=17 && size_of(covered)==17);
        };
        if(old_case(0))return true;
        if(d==9)for(int x:p)for(int y=x;y;y&=y-1)if(old_case(low(y)))return true;
    }

    // Pool-count limits are only permitted to return inconclusive.
    constexpr int limits[] = {4,9,19};
    if (k > limits[level]) return false;

    order_edges(p);
    // Relabel by incidence columns. Store the full relabeled pools.
    int labels[29]={};
    for (int i = 0; i < k; ++i)
        for (int x = p[i]; x; x &= x-1) labels[countr_zero(unsigned(x))] |= 1 << i;

    Pools col(n);
    int j = 0;
    for(int v:labels)if(v){if(j>=n)abort();col[j++]=v;}
    sort(col.begin(),col.end());
    fill(p.begin(),p.end(),0);
    for (int i = 0; i < n; ++i)
        for (int a = 0; a < k; ++a)
            if (col[i] & (1 << a)) p[a] |= 1 << i;
    sort(p.begin(),p.end());
    State key{n,d,h,b,p};
    auto found = memo.find(key);
    // 3 certifies rejection. Values 0,1,2 mark inconclusive searches.
    if (found != memo.end() && found->second >= level) return found->second == 3;
    int forbidden = 0, forbidden_large = 0;
    if (restrictions(n,d,h,b,p,forbidden,forbidden_large)) return true;

    Pools cells, unions{0}, direct;
    for (int i = 0; i < n; ++i) {
        if (!i || col[i-1] != col[i]) cells.push_back(0);
        cells.back() |= 1 << i;
    }

    // For small families or many positive pools enumerate the sets.
    // Branch on the first defective in an unmet pool, or in all free items.
    bool sparse = h <= 6 || k >= 6;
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
            bool bad = reject(size_of(some ^ all),d-size_of(all),h,b,rest,level);
            memo[key] = bad ? 3 : level;
            return bad;
        }
        int need = lower(n-d+1,1,b), cheaper = b ? lower(n-d+1,1,b-1) : 0;
        if (h <= max(need,cheaper)) for (int a : direct) {
            int free = a;
            for (int x : p) {
                int y = x & a;
                if (size_of(y) == 1) free &= ~y;
            }
            if (!free) continue;
            if (h < need) return true;
            int fixed = size_of(free) == 1 ? a^free : a;
            if (h <= need) forbidden |= fixed;
            if (h <= cheaper) forbidden_large |= fixed;
        }
        if (h <= 5 || (h==6 && level<2)) {
            Bits columns[29] = {};
            int z = int(direct.size());
            for (int i=0; i<z; ++i)
                for (int a=direct[i]; a; a&=a-1)
                    columns[countr_zero(unsigned(a))] |= Bits(1) << i;
            int fuel = level == 2 ? 900 : level == 1 ? 80 : 10;
            bool bad = tiny(columns,n,~Bits(0)>>(64-z),h,b,fuel);
            memo[key] = bad ? 3 : level;
            return bad;
        }
    } else {
        for (int x : p) {
            int z = int(unions.size());
            for (int i = 0; i < z; ++i) unions.push_back(x | unions[i]);
        }
    }
    Bits avoid[29][4]={};
    bool packed=sparse&&direct.size()<=256;
    if(packed) {
        for(int i=0;i<int(direct.size());++i)
            for(int x=direct[i];x;x&=x-1)
                avoid[countr_zero(unsigned(x))][i/64]|=Bits(1)<<(i%64);
    }
    auto negative = [&](int q) {
        if(packed){
            int count=int(direct.size());
            for(int i=0;i<(int(direct.size())+63)/64;++i){
                Bits un=0;
                for(int x=q;x;x&=x-1)un|=avoid[countr_zero(unsigned(x))][i];
                count-=popcount(un);
            }
            return count;
        }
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
    // Skip some early negative branches. These skips cannot certify rejection.
    if (d==9 && n==26 && h>=20 && h<=25 && b==h-16 && k==25-h) {
        int seen = 0;
        for (int x : p) if (size_of(x)==3) seen |= x;
        if (size_of(seen)==3*k) return false;
    }
    if (d==8 && b==h && ((n==23 && h==22-k && k<=4) || (n==22 && h==17 && k==5))) {
        int seen = 0;
        for (int x : p) if (size_of(x)==3) seen |= x;
        if (size_of(seen)==3*k) return false;
    }
    if (n==26 && d==9 && z==209952 && h==19) return false;
    if (z > (1 << h)) return true;
    if (z <= h+1) return false;

    // One prefix per cell size. A larger test can be shrunk to n-h
    // items since a negative answer then leaves at most h items.
    int half = 1 << (h-1), cap = min(n-h,b ? 3 : 2);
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
                if (no <= half && no < z) tests.emplace_back(abs(z-2*no)+(w>=3 ? z/50 : 0),w,t,no);
                self(self,i+1,t,w);
            }
        }
    };
    enumerate(enumerate,0,0,0);
    sort(tests.begin(),tests.end());

    // A negative child pays no budget even when testing a triple.
    Pools hard_yes, hard_no;
    for (const auto& test : tests) {
        int w = get<1>(test), q = get<2>(test), no = get<3>(test);
        if (any_of(hard_yes.begin(),hard_yes.end(),
                   [&](int x){ return (x&q) == x; })) continue;
        if (any_of(hard_no.begin(),hard_no.end(),
                   [&](int x){ return (x&q) == q; }))
            continue;
        auto child = [&](bool positive, int effort) {
            Pools next = p;
            if (positive) next.push_back(q);
            else for (int& x : next) x &= ~q;
            if (!reject(n-(positive ? 0 : w),d,h-1,b-(positive && w>=3),next,effort)) return false;
            (positive ? hard_yes : hard_no).push_back(q);
            return true;
        };
        // These heuristics choose only which answer to try first.
        bool first = 200*no < 77*z;
        if(n==29 && d==9 && k==6 && h==20 && w==3) first = (q!=7);
        if(n==29 && z==309096) first = (w==3 || (w==2 && z-no==193536));
        bool bad = false;
        int start = (h >= 9) ? 0 : level;
        for (int e = start; e <= level && !bad; ++e)
            bad = child(first,e) || child(!first,e);
        if (!bad) { memo[key] = level; return false; }
    }
    if (memo.size()>500000) { puts("Inconclusive: cache limit."); exit(2); }
    memo[key] = 3;
    if(n==29 && d==9 && k && k<=6 && h==26-k && level==2){
        int seen=0;
        for(int x:p)if(size_of(x)==3)seen|=x;
        if(size_of(seen)==3*k){
            printf("Rejected the continuation after %d disjoint positive triple%s.\n",k,k==1?"":"s");
            fflush(stdout);
        }
    }
    return true;
}

bool confirm() {
    for (int n = 0; n <= 29; ++n) {
        C[n][0] = C[n][n] = 1;
        for (int d = 1; d < n; ++d) C[n][d] = C[n-1][d]+C[n-1][d-1];
    }
    // The width-three checks above give
    // M_3(26,8)=24 and hence M_3(27,9)=26.

    for (int n=2; n<=29; ++n)
        for (int d=1; d<=9 && d<n; ++d)
            for (int b=0;b<=27;++b) bound[n][d][b] = derive(n,d,b);

    memo.reserve(200000);

    // No prescribed opening.
    return reject(29,9,26,9,{});
}
} // namespace limited

int main() {
    if (!unlimited::confirm() || !limited::confirm()) {
        std::puts("Inconclusive.");
        return 1;
    }
    std::puts("Height 26 on (29,9) is impossible with width <= 3 and at most nine positive triples on each path.");
    return 0;
}
