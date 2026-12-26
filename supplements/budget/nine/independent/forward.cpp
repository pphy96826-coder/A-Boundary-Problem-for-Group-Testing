// Verify every answer transcript individually.  The stored file is raw
// little-endian preorder.  No search or recursive family splitting.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint32_t;
void check(bool condition) { if (!condition) std::abort(); }
int pop(U n) { return __builtin_popcount(n); }
int main(int argc,char **argv) {
    check(argc==3);
    int limit=std::atoi(argv[2]);
    check(limit==4 || limit==5);
    const int max_count=14-limit;
    FILE *f=fopen(argv[1],"rb");
    check(f);
    std::vector<U> pool;
    int c;
    while ((c=fgetc(f))!=EOF) {
        U x=unsigned(c);
        for (int j=1;j<4;j++) {
            int y=fgetc(f);
            check(y!=EOF);
            x|=unsigned(y)<<(8*j);
        }
        check(x<(1u<<26));
        pool.push_back(x);
    }
    check(feof(f) && !ferror(f));
    fclose(f);
    std::vector<size_t> stack,yes(pool.size());
    for(size_t i=pool.size();i-->0;) {
        if (pool[i]) {
            check(stack.size()>=2 && stack.back()==i+1);
            stack.pop_back();
            yes[i]=stack.back();
            stack.pop_back();
        }
        stack.push_back(i);
    }
    check(stack.size()==1 && !stack[0]);
    for (int n: {26,27}) {
        int d=n-18;
        std::vector<unsigned char> active(pool.size(),0);
        // The first pass records both outcomes of each test on the
        // restricted copy. On the second pass suppress forced outcomes.
        for (int pass=0; pass<2; pass++) {
            int count=0, depth=0, budget=0, width=0;
            std::array<int,11> hist={}, positive={};
            std::vector<unsigned char> seen(pool.size(),0);
            const U extra=1u<<26, pivot=1u<<15;
            // Enumerate all d-subsets as successive integers of fixed weight.
            for (U x=(1u<<d)-1;x<(1u<<n);) {
                check(pop(x)==d);
                int b=0,h=0, pos=0;
                if (n==27 && !(x&(extra|pivot))) {
                    // First test negative. Resolve remaining 25 items directly.
                    h=25;
                } else {
                    h=(n==27 ? 2 : 0);
                    int kind=(n==26 ? 1:(x&extra ? 2:4));
                    U keep=(kind==4 ? ~pivot : ~0u);
                    check(pop(x&(extra-1)&keep)==8);
                    size_t at=0;
                    while (pool[at]) {
                        U q=pool[at]&keep;
                        if (kind==4 && !pass) active[at]|=(x&q ? 2:1);
                        if (q && (kind!=4 || !pass || active[at]==3)) {
                            ++h;
                            b+=pop(q)>=3;
                            pos+=(pop(q)>=3 && (x&q));
                            width=std::max(width,pop(q));
                        }
                        at=((q&x) ? yes[at] : at+1);
                    }
                    check(!(seen[at]&kind));
                    seen[at]|=kind;
                }
                check(b<=max_count && h<=2*n-29);
                if (pass) check(pos<=9);
                depth=std::max(depth,h);
                budget=std::max(budget,b);
                ++hist[b];
                ++positive[pos];
                ++count;
                U small=x&-x, next=x+small;
                x=next|(((next^x)/small)>>2);
            }
            check(count==(n==26 ? 1562275:4686825));
            check(depth==2*n-29 && budget==max_count && width==limit);
            if (pass) check(positive[9]>0);
            printf("forward %s %d %d height=%d width=%d charges=%d count=%d histogram",pass ? "pruned":"unpruned",n,d,depth,width,budget,count);
            for (int k=0;k<=max_count;k++) printf(" %d",hist[k]);
            printf("\npositive");
            for (int k=0;k<=max_count;k++) printf(" %d",positive[k]);
            puts("");
        }
    }
}
