// Independent replay of all OR trees in shift.xz, C++17.
// Build with c++ -std=c++17 -O3 verify_shift.cpp -o verify_shift
// Run xz -dc shift.xz | ./verify_shift
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Mask = std::uint32_t;
using Family = std::vector<Mask>;
constexpr int N=26;
#define CHECK(expr) do { if (!(expr)) { \
    std::fprintf(stderr,"replay error at line %d (%s)\n",__LINE__,#expr); \
    std::exit(1); } } while(false)

long long tested=0;
struct Profile {
    int height=0, width=0, large=0, positive=0;
};
Profile replay(Family& words, int depth, int prefix) {
    CHECK(depth>=0 && !words.empty());
    unsigned char bytes[4];
    CHECK(std::fread(bytes,1,4,stdin)==4);
    Mask q=bytes[0]|(Mask(bytes[1])<<8)|(Mask(bytes[2])<<16)|(Mask(bytes[3])<<24);
    CHECK(q<(1u<<N));
    if(prefix>=0 && prefix<5) CHECK(q==(7u<<(3*prefix)));
    if(!q) { CHECK(words.size()==1); ++tested; return {}; }
    int w=0;
    for(Mask a=q;a;a&=a-1)++w;
    Family yes;
    std::size_t n=0;
    for(Mask x:words) {
        if(x&q) yes.push_back(x);
        else words[n++]=x;
    }
    words.resize(n);
    Profile left=replay(words,depth-1,-1);
    Profile right=replay(yes,depth-1,prefix>=0?prefix+1:-1);
    return {1+std::max(left.height,right.height),
            std::max({w,left.width,right.width}),
            (w>=3)+std::max(left.large,right.large),
            std::max(left.positive,(w>=3)+right.positive)};
}

void enumerate(Family& all,int i,int need,Mask x) {
    if(!need) { all.push_back(x); return; }
    for(int j=i;j+need<=N;++j)enumerate(all,j+1,need-1,x|(1u<<j));
}
bool allowed(Mask x,int k,int m) {
    for(int i=0;i<k;++i)if(!(x&(7u<<(3*i))))return false;
    Mask a=1;
    for(int i=0;i<m;++i) {
        Mask b=1u<<(3*k+i);
        if(!(x&(a|b)))return false;
        a=b;
    }
    return true;
}
int main() {
    Family all;
    enumerate(all,0,8,0);
    CHECK(all.size()==1562275);
    std::puts("k m inputs height width total-large positive-large");
    for(int w:{5,4}) {
        Family words=all;
        Profile p=replay(words,23,0);
        CHECK(p.width<=w && p.large<=14-w && p.positive<=9);
        std::printf("0 0 %zu %d %d %d %d\n",all.size(),p.height,p.width,p.large,p.positive);
    }
    int states=0;
    for(int k=1;k<8;++k)for(int m=0;m<2*(8-k);++m) {
        if(!m && k<=5)continue;
        Family words;
        for(Mask x:all)if(allowed(x,k,m))words.push_back(x);
        auto size=words.size();
        Profile p=replay(words,23-k-m,-1);
        CHECK(p.width<=4 && p.large<=9-k && p.positive<=9-k);
        ++states;
        std::printf("%d %d %zu %d %d %d %d\n",k,m,size,p.height,p.width,p.large,p.positive);
    }
    CHECK(states==51 && std::fgetc(stdin)==EOF && !std::ferror(stdin));
    std::printf("verified 53 trees, %lld inputs\n",tested);
}
