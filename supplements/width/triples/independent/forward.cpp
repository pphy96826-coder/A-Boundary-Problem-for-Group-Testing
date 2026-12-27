// C++17. Simulate the OR transcript of every exact-weight input.
// Positive-child offsets are computed by reading the preorder in reverse.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>

using Mask=std::uint32_t;
constexpr Mask x=Mask(1)<<29, pivot=Mask(1)<<15;
constexpr int base=10015005, lifted=30045015;
int weight(Mask x) { return __builtin_popcount(x); }
void check(bool ok) { if (!ok) std::abort(); }

int tripleLimit=20, positiveLimit=16;

struct Profile {
    int count=0, depth=0, charges=0, hits=0;
    std::array<int,4> nodes{};
    std::array<int,29> histogram{}, positives{};
    void add(int h,int large,int hit) {
        check(h<=28 && large<=h && hit<=large);
        ++count;
        depth=std::max(h,depth);
        charges=std::max(large,charges);
        hits=std::max(hit,hits);
        ++histogram[large]; ++positives[hit];
    }
    void print(int n) const {
        check(count==(n==29 ? base:lifted) && depth==2*n-32);
        check(!nodes[0] && nodes[1]+nodes[2]+nodes[3]==count-1);
        check(nodes[3]>0 && charges==tripleLimit && hits==positiveLimit);
        std::printf("n=%d d=%d leaves=%d height=%d width=3 max_charged=%d max_positive_charged=%d\n",
                    n,n-20,count,depth,charges,hits);
        std::printf("nodes by pool size 1=%d 2=%d 3=%d\n",nodes[1],nodes[2],nodes[3]);
        std::printf("inputs by charged test count");
        for(int k=0;k<=charges;k++) std::printf(" %d=%d",k,histogram[k]);
        std::printf("\ninputs by positive charged test count");
        for(int k=0;k<=hits;k++) std::printf(" %d=%d",k,positives[k]);
        std::puts("");
    }
};

int main(int argc,char **argv) {
    check(argc==2 || argc==3);
    if (argc==3) {
        check(std::string(argv[2])=="compact");
        tripleLimit=14;
        positiveLimit=12;
    }
    FILE *f=std::fopen(argv[1],"rb");
    check(f);
    constexpr int words=2*base-1;
    std::vector<Mask> pool(words);
    std::vector<int> yes(words), stack;
    Profile small,big;
    for(auto &q:pool) {
        for(int k=0;k<4;k++) {
            int c=std::fgetc(f);
            check(c!=EOF);
            q|=Mask(c)<<(8*k);
        }
        check(q<x && weight(q)<=3);
        if(q) ++small.nodes[weight(q)];
    }
    check(std::fgetc(f)==EOF && !std::ferror(f));
    check(!std::fclose(f));
    for(int i=words;i-->0;) {
        if(pool[i]) {
            check(stack.size()>=2 && stack.back()==i+1);
            stack.pop_back();
            yes[i]=stack.back();
            stack.pop_back();
        }
        stack.push_back(i);
    }
    check(stack.size()==1 && !stack[0]);
    for(int at=0,j=0;j<6;++j,at=yes[at]) check(pool[at]==(7u<<(3*j)));

    // A 29-input with a good pivot also describes the tree used after
    // finding the pivot defective and x good. Record all reachable
    // outcomes in that copy, treating the known pivot as suppressed.
    std::vector<unsigned char> active(words,0), seen(words,0);
    int singletonLeaves=0;
    for(int n:{29,30}) {
        for (Mask a=(1u<<(n-20))-1;a<(1u<<n);) {
            check(weight(a)==n-20);
            if(n==30 && !(a&(x|pivot))) {
                // The pair was negative. Read available bits until all
                // ten defectives or all eighteen remaining goods are known.
                int found=0, good=0;
                Mask rest=(x-1)^pivot;
                while(found<10 && good<18) {
                    check(rest!=0);
                    Mask bit=rest&-rest;
                    if(a&bit) ++found; else ++good;
                    rest^=bit;
                }
                check(found==10 ? !(a&rest) : (a&rest)==rest);
                big.add(1+found+good,0,0);
                ++singletonLeaves;
            } else {
                bool restricted=n==30 && !(a&x);
                int kind=n==29 ? 1:restricted ? 4:2;
                Mask shadow=a&(x-1)&(restricted ? ~pivot:~0u);
                check(weight(shadow)==9);
                int h=n==29 ? 0:2,large=0,hit=0,at=0;
                while(pool[at]) {
                    bool positive=(pool[at]&shadow)!=0;
                    if(n==29 && !(a&pivot)) active[at]|=positive ? 2:1;
                    if(restricted) check(active[at]&(positive ? 2:1));
                    if(!restricted || active[at]==3) {
                        Mask test=pool[at]&(restricted ? ~pivot:~0u);
                        check(test && bool(test&a)==positive);
                        ++h;
                        large+=weight(test)==3;
                        hit+=positive && weight(test)==3;
                    }
                    at=positive ? yes[at]:at+1;
                }
                check(!(seen[at]&kind));
                seen[at]|=kind;
                (n==29 ? small:big).add(h,large,hit);
            }
            // Next integer with the same Hamming weight.
            Mask low=a&-a, next=a+low;
            a=next|(((next^a)/low)>>2);
        }
        if(n==29) small.print(29);
    }
    // Each splitting test contributes one internal node. The negative
    // branch uses a full binary singleton tree with one leaf per input.
    big.nodes=small.nodes;
    big.nodes[1]+=singletonLeaves; // singleton subtree plus the test of x
    ++big.nodes[2]; // initial pair
    for(int i=0;i<words;++i) {
        if(!pool[i]) check((seen[i]&3)==3);
        if(active[i]==3) ++big.nodes[weight(pool[i]&~pivot)];
    }
    big.print(30);
    std::puts("Both trees verified.");
}
