// Audit of a branch selection log.  The log stores no accepted leaves or
// assertions about a family.  All edge families are rebuilt here.
#include <algorithm>
#include <array>
#ifdef NDEBUG
#error Verification requires assertions
#endif
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = unsigned;
using V = vector<U>;
int wt(U x) { return __builtin_popcount(x); }
U bit(int i) { assert(i>=0 && i<30); return 1u<<i; }
int C[30][30], stage;
// fresh records whether a negative large query has yet to be charged.
// It is zero in the unconstrained preliminary calculation.
struct Fact {
    int n,d,h,b;
    V pools;
    int fresh=0;
    bool operator==(const Fact &o) const {
        return n==o.n && d==o.d && h==o.h && b==o.b && fresh==o.fresh && pools==o.pools;
    }
    void log() const {
        fprintf(stderr,"stage %d n%d d%d h%d b%d fresh%d",stage,n,d,h,b,fresh);
        for (U x:pools) fprintf(stderr," %u",x);
        fputc('\n',stderr);
    }
};
struct Hash {
    size_t operator()(const Fact &s) const {
        size_t a = (((s.n*31+s.d)*31+s.h)*31+s.b);
        a=a*2+s.fresh;
        for (U x:s.pools) a=(a*13131313131ULL)^x;
        return a;
    }
};
struct Row { V yes,no; int used=0; };
unordered_map<Fact,Row,Hash> rows;
long long checked=0, obligations=0, blocked=0, capacity=0, pinned=0;
int A(int n,int d) {
    if (n<=d || d<=0) return 0;
    return min(n-1, (n+3*d-2)/2);
}
static_assert(sizeof(unsigned)==4, "requires 32-bit unsigned masks");
int baseline(int n,int d,int b,int fresh) {
    if (n<=d || d==0) return 0;
    assert(stage && n<=29 && d>0 && d<=9 && b>=0);
    int v=0;
    // At most one negative charge can be added if the flag changes
    // from zero to one. Use this only after the width proof at (26,8).
    bool known=(stage==2 && b+1-fresh<=9);
    if (d<=8 || known) {
        v=b<d ? A(n,d) : min(3*d,n)-1;
        if (d<=7 && n>=3*d+2) v=max(v,3*d);
        if (d==8 && n>=26 && known) v=max(v,24);
    }
    return max(v, 32-__builtin_clz(C[n][d]-1));
}
// At width four the negative answer to any charged test contains an
// ordinary instance on n-4 items, if feasible. A positive non-singleton
// answer contains the isolated-pair instance. Optimize over first sizes.
int width_bound[30][10][11][2];
int L(int n,int d,int b,int fresh) {
    if (n<=d || d<=0) return 0;
    assert(stage>0);
    assert(n<=29 && d<=9 && b>=0 && b<=10);
    return width_bound[n][d][b][fresh];
}
void initialize_width() {
    for (int n=2;n<=(stage==2 ? 29:26);++n) for (int d=1;d<n && d<=(stage==2 ? 9:8);++d)
        for (int b=0;b<=10;++b) for (int fresh=0;fresh<=1;++fresh) {
            int value=baseline(n,d,b,fresh);
            int split=n-1;
            for (int k=1;k<=4 && k<=n;++k) {
                int child=b-int(k>=3);
                if (child<0) continue;
                int no=k<=2 ? 1+L(n-k,d,b,fresh) : 1+L(n-k,d,b-fresh,0);
                int yes=(k==1 ? 1:2)+L(n-1,d-1,child,fresh);
                split=min(split,max(no,yes));
            }
            width_bound[n][d][b][fresh]=max(split,value);
        }
}
// Direct bound for a family after pinning selected variables.
// Try every choice of the surviving uncompressed pool.
int markbound(const Fact &s,U bad,int budget) {
    int cnt=0;
    U used=0;
    for (U x:s.pools) if (!(bad&x)) {
        if (used&x) return 0;
        used|=x;
        ++cnt;
    }
    int m=s.n-wt(bad)-cnt, f=s.d-wt(bad)-cnt;
    if (f<0) return 0;
    int result=cnt+L(m,f,budget,s.fresh);
    for (U x:s.pools) if (!(bad&x) && wt(x)>2) {
        assert(stage==0 || wt(x)<=4);
        int upper=A(m+1-wt(x),f+1);
        int target=L(m+1,f+1,budget+1,s.fresh);
        if (1+upper<target) result=max(result,cnt-1+target-1);
    }
    return result;
}
bool exclusions(const Fact &s, U ban[2]) {
    if (!stage) return false;
    U twice=0, once=0;
    for (U x:s.pools) { twice|=(once&x); once|=x; }
    V pins{0};
    for (U u=twice;u;u&=u-1) {
        pins.push_back(u&-u);
        for (U v=u&(u-1);v;v&=v-1) pins.push_back((u&-u)|(v&-v));
    }
    for (U bad:pins) {
        if (wt(bad)>s.d) continue;
        int v=markbound(s,bad,s.b);
        if (v>s.h) return true;
        if (!v) continue;
        for (int charge=0;charge<=min(s.b,1);++charge) {
            int remaining=s.b-charge;
            if (markbound(s,bad,remaining)>=s.h) ban[charge]|=bad;
            for (U x:s.pools) if (!(bad&x) && wt(bad)<s.d) {
                // Disjoint survivors imply every member gives the same value.
                if (markbound(s,bad|(x&-x),remaining)>=s.h)
                    ban[charge]|=x;
            }
        }
    }
    return false;
}
struct Family {
    const Fact &s;
    bool small;
    V inputs;
    vector<pair<U,int>> avoid;
    // Binary branching on the least variable in a smallest unhit clause.
    void branch(U made,U open,int need) {
        if (need>wt(open) || int(inputs.size())>(1<<s.h)) return;
        U best=open;
        for (U x:s.pools) if (!(x&made)) {
            if (!need || !(x&open)) return;
            if (wt(x&open)<wt(best)) best=x&open;
        }
        if (!need) { inputs.push_back(made); return; }
        U item=best & -best;
        branch(made|item,open^item,need-1);
        branch(made,open^item,need);
    }
    explicit Family(const Fact &fact):s(fact),small((s.h<=7 || s.pools.size()>=6)) {
        if (small) { branch(0,bit(s.n)-1,s.d); return; }
        // Build a signed map instead of storing every index subset.
        map<U,int> ways{{0,1}};
        for (U x:s.pools) {
            auto copy=ways;
            for (const auto &[u,k]:copy) ways[u|x]-=k;
        }
        for (const auto &[u,k]:ways) if(k) avoid.push_back({u,k});
    }
    int no(U q) const {
        if (small) return count_if(inputs.begin(),inputs.end(),[q](U x){return !(q&x);});
        int64_t tot=0;
        for (const auto &[u,k]:avoid) tot+=int64_t(k)*C[s.n-wt(u|q)][s.d];
        assert(tot>=0 && tot<=C[s.n][s.d]);
        return int(tot);
    }
};
// Direct feasibility on short width-four subtrees. Every column is an
// exact row mask. Loops enumerate unions of one, two, three or four
// distinct columns and evaluate the OR recurrence, with no effort limit.
struct Terminal {
    using Word = uint64_t;
    Word col[29]={};
    static int size(Word x) { return __builtin_popcountll(x); }
    explicit Terminal(const V &inputs) {
        assert(!inputs.empty() && inputs.size()<=64);
        for (int j=0;j<int(inputs.size());++j)
            for (U t=inputs[j];t;t&=t-1)
                col[__builtin_ctz(t)] |= Word(1)<<j;
    }
    bool feasible(Word rows,int h,int budget,int fresh) const {
        int z=size(rows);
        if (z<=h+1) return true;
        if (z>(1<<h)) return false;
        assert(h>=2);
        int half=1<<(h-1);
        Word a[29];
        int n=0;
        for (Word c:col) {
            c &= rows;
            if (!c || size(c)>half) continue;
            if (find(a,a+n,c)==a+n) a[n++]=c;
        }
        auto works=[&](Word yes,int pay) {
            Word no=rows^yes;
            if (size(yes)>half || size(no)>half) return false;
            if (size(yes)>=size(no))
                return feasible(yes,h-1,budget-pay,fresh) &&
                       feasible(no,h-1,budget-pay*fresh,pay ? 0:fresh);
            return feasible(no,h-1,budget-pay*fresh,pay ? 0:fresh) &&
                   feasible(yes,h-1,budget-pay,fresh);
        };
        for (int i=0;i<n;i++) if (works(a[i],0)) return true;
        for (int i=0;i<n;i++) for (int j=0;j<i;j++) {
            Word two=a[i]|a[j];
            if (works(two,0)) return true;
            if (!budget || size(two)>=half) continue;
            for (int k=0;k<j;k++) {
                Word three=two|a[k];
                if (works(three,1)) return true;
                if (size(three)>=half) continue;
                for (int l=0;l<k;l++) if (works(three|a[l],1)) return true;
            }
        }
        return false;
    }
};
long long short_proofs=0;
bool replay(Fact s) {
    ++obligations;
    if (s.d<1 || s.d>=s.n || s.h<0 || s.b<0 || s.h>=s.n-1) return false;
    s.b=min(s.b,s.h);
    sort(s.pools.begin(),s.pools.end());
    s.pools.erase(unique(s.pools.begin(),s.pools.end()),s.pools.end());
    V clauses;
    for (U x:s.pools) {
        if (!x) return false;
        int sub=0;
        for (U y:s.pools) sub+=((x|y)==x);
        if (sub==1) clauses.push_back(x);
    }
    s.pools=clauses;
    U active=0, shared=0;
    for (U x:clauses) { shared|=active&x; active|=x; }
    assert(wt(active)<=s.n);
    for (U x:clauses) if (wt(x)<=2 && !(x&shared)) {
        s.pools.erase(find(s.pools.begin(),s.pools.end(),x));
        s.n--; s.d--; if (wt(x)==2) --s.h;
        return replay(s);
    }
    if (stage) {
        // The width search uses a different but still deterministic
        // order of clauses. Score each item once, then sum over a pool.
        int scores[29]={};
        for (U x:clauses) for(U a=x;a;a&=a-1)
            scores[__builtin_ctz(a)]+=wt(x)==2 ? 1:128;
        auto key=[&](U x) {
            int score=0;
            for (U a=x;a;a&=a-1) score+=scores[__builtin_ctz(a)];
            return make_pair(score,x);
        };
        sort(clauses.begin(),clauses.end(),[&](U a,U b){return key(a)<key(b);});
    }
    // Count equal incidence columns and rebuild the relabeled clauses.
    map<U,int> mult;
    mult[0]=s.n-wt(active);
    for (U a=active;a;a&=a-1) {
        U incidence=0;
        int j=0;
        for (U x:clauses) { if (x&(a&-a)) incidence|=bit(j); ++j; }
        ++mult[incidence];
    }
    fill(s.pools.begin(),s.pools.end(),0u);
    int offset=0;
    V groups;
    for (auto [code,len]:mult) if (len) {
        U group=bit(offset+len)-bit(offset);
        groups.push_back(group);
        for (int j=0;j<int(clauses.size());++j) if (code&bit(j)) s.pools[j]|=group;
        offset+=len;
    }
    assert(offset==s.n);
    sort(s.pools.begin(),s.pools.end());
    auto where=rows.find(s);
    // Status 2 is assigned only after the complete coverage check.
    if (where!=rows.end() && where->second.used) {
        assert(where->second.used==2);
        return true;
    }
    U ban[2]={};
    if (exclusions(s,ban)) { ++blocked; return true; }
    Family fam(s);
    int z=fam.no(0);
    if (z>(1<<s.h)) { ++capacity; return true; }
    if (z<=1) return false;
    if (stage>0 && s.h<=6 && where==rows.end()) {
        ++short_proofs;
        Terminal term(fam.inputs);
        return !term.feasible(~uint64_t(0)>>(64-z),s.h,s.b,s.fresh);
    }
    // An input containing a transversal of d-1 defects leaves a
    // full ordinary one-defect instance. Check all choices explicitly.
    if (stage>0 && fam.small && s.h<=L(s.n-s.d+1,1,max(s.b-1,0),s.fresh)) {
        for (U x:fam.inputs) for (U y=x; y; y&=y-1) {
            U pins=x^(y&-y);
            bool hit=true;
            for (U e:s.pools) if (!(e&pins)) { hit=false; break; }
            if (!hit) continue;
            if (s.h<L(s.n-s.d+1,1,s.b,s.fresh)) { ++blocked; return true; }
            for (int a=0;a<=min(1,s.b);++a)
                if (s.h<=L(s.n-s.d+1,1,s.b-a,s.fresh)) ban[a]|=pins;
        }
    }
    if (where==rows.end()) {
        U good=0,bad=0;
        for (int j=0;j<s.n;++j) {
            int v=fam.no(bit(j));
            if (v==0) bad|=bit(j);
            if (v==z) good|=bit(j);
        }
        if (!(good|bad)) { s.log(); fprintf(stderr,"no witness found\n"); return false; }
        V out;
        for (U a:s.pools) if(!(a&bad)) out.push_back(a&~good);
        ++pinned;
        return replay({s.n-wt(good|bad),s.d-wt(bad),s.h,s.b,out,s.fresh});
    }
    Row &r=where->second;
    r.used=1;
    ++checked;
    // Every signed reference must be a genuine child proof.
    for (int plus=0;plus<2;plus++) for (U q: plus?r.yes:r.no) {
        if (!q || q>=bit(s.n) || (stage>0 && wt(q)>4)) return false;
        Fact child=s;
        --child.h;
        if (wt(q)>2) {
            if (plus) --child.b;
            else {
                child.b -= s.fresh;
                child.fresh=0;
            }
        }
        if (plus) child.pools.push_back(q);
        else { child.n-=wt(q); for(U &x:child.pools) x &= ~q; }
        if (!replay(child)) {
            s.log(); fprintf(stderr,"bad reference %s %u\n",plus?"+":"-",q);
            return false;
        }
    }
    // Enumerate one prefix per column orbit.  Every query is accounted
    // for by count, pins or containment in a verified signed witness.
    const int cap=s.b ? min(s.n-s.h,stage ? 4:s.n) : 2;
    auto cover=[&](auto&& self,int from,U q)->bool {
        int k=wt(q), charge=(k>=3);
        if (q) {
            if ((q&ban[charge]) && (charge || !s.b || (q&ban[1]))) return true;
            for (U test:r.yes) if ((test|q)==q) return true;
            int neg=fam.no(q);
            if (!neg || z-neg>(1<<(s.h-1))) return true;
            if (neg!=z && neg<=(1<<(s.h-1)) && !(q&ban[charge])) {
                bool ok=false;
                for (U test:r.no) if ((test&q)==q && int(wt(test)>=3)==charge) ok=true;
                if (!ok) {
                    s.log(); fprintf(stderr,"uncovered test %u\n",q);
                    return false;
                }
            }
        }
        if (k<cap) for (int i=from; i<int(groups.size()); ++i) {
            U free=groups[i]&~q;
            if (free && !self(self,i,q|(free&-free))) return false;
        }
        return true;
    };
    if (!cover(cover,0,0)) return false;
    r.used=2;
    return true;
}
void load(FILE *in) {
    for (;;) {
        int kind;
        int got=fscanf(in,"%d",&kind);
        if (got==EOF) return;
        assert(got==1 && kind==stage);
        Fact s;
        assert(fscanf(in,"%d%d%d%d%d",&s.n,&s.d,&s.h,&s.b,&s.fresh)==5);
        assert(s.fresh==0 || s.fresh==1);
        Row r;
        for (V *v:{&s.pools,&r.yes,&r.no}) {
            int n;
            assert(fscanf(in,"%d",&n)==1 && n>=0 && n<=1000000);
            v->resize(n);
            for (U &x:*v) assert(fscanf(in,"%u",&x)==1);
        }
        bool ok=rows.emplace(std::move(s),std::move(r)).second;
        assert(ok);
    }
}
int main(int argc,char **argv) {
    // Verify every phase in order with separate proof caches.
    assert(argc==4);
    for(int i=0;i<=29;i++) for(int j=0;j<=i;j++)
        C[i][j]=(j==0 || j==i) ? 1 : C[i-1][j]+C[i-1][j-1];
    for(stage=0;stage<argc-1;stage++) {
        if (stage) initialize_width();
        rows.clear();
        short_proofs=checked=obligations=blocked=capacity=pinned=0;
        FILE *f=fopen(argv[stage+1],"r");
        assert(f);
        load(f);
        fclose(f);
        fprintf(stderr,"loaded %zu hints for phase %d\n",rows.size(),stage);
        if (stage==2) {
            if (!replay({29,9,26,9,{},1})) return 1;
        } else if (stage==1) {
            if (!replay({26,8,23,9,{},1})) return 1;
        } else for(int d=1;d<=8;d++)
            if (!replay({3*d,d,3*d-2,3*d-2,{}})) return 1;
        fprintf(stderr,"passed %d: %lld hint rows, %lld calls, %lld restrictions, %lld counts, %lld pinned\n",stage,checked,obligations,blocked,capacity,pinned);
        if (short_proofs) fprintf(stderr,"terminal recurrences: %lld\n",short_proofs);
    }
    puts("Verified the same-path obstruction through (29,9).");
}
