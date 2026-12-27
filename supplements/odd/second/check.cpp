// Verify a complete adaptive OR decision tree for 32 items, 8 defective.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Mask = std::uint32_t;
using Family = std::vector<Mask>;
constexpr int H = 25, N = 32, D = 8;
std::size_t levels[H+1]{}, inner = 0, leaves = 0;
void need(bool cond, const char *message) {
    if (!cond) { std::fprintf(stderr, "invalid certificate: %s\n", message); std::exit(1); }
}
void enumerate(Family &f, Mask already, int from, int count) {
    if (count == 0) { f.push_back(already); return; }
    for (int i=from; i<=N-count; ++i)
        enumerate(f, already | (Mask(1)<<i), i+1, count-1);
}
void visit(Family &f, int depth, bool positive_path=true) {
    need(!f.empty() && depth<=H, "empty branch or excess depth");
    unsigned char u[4];
    need(std::fread(u,1,4,stdin)==4, "incomplete tree");
    Mask q = Mask(u[0]) | (Mask(u[1])<<8) | (Mask(u[2])<<16) | (Mask(u[3])<<24);
    if (positive_path && depth<6) need(q==(Mask(7)<<(3*depth)), "not a fresh triple");
    if (q==0) {
        need(f.size()==1, "ambiguous leaf");
        ++levels[depth]; ++leaves;
        return;
    }
    static_assert(N == 32, "all 32 bits correspond to items");
    ++inner;
    Family yes;
    std::size_t k=0;
    for (Mask candidate: f) {
        if (candidate & q) yes.push_back(candidate);
        else f[k++]=candidate;
    }
    f.resize(k);
    visit(f,depth+1,false);
    visit(yes,depth+1,positive_path);
}
int main() {
    Family f;
    enumerate(f, 0, 0, D);
    std::size_t total=f.size();
    need(total==10518300, "enumeration size");
    visit(f,0);
    need(std::getchar()==EOF && !std::ferror(stdin), "trailing data or input error");
    need(leaves==total && inner+1==leaves, "wrong tree size");
    for(int i=0;i<=H;++i) if(levels[i])std::printf("depth %d leaves %zu\n",i,levels[i]);
    std::printf("M(32,8) <= 25 verified on %zu candidates, %zu internal queries\n",total,inner);
}
