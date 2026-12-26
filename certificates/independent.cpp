// Reads raw little-endian preorder words on stdin, independently traverses every input.
// Compile with C++17. Run: gzip -dc tree27.bin.gz | ./independent
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstring>
using U = std::uint32_t;
int N=27,D=9,H=25;
struct Node{U mask;int yes;};
std::vector<Node> tree;
int seen=0, count[32]={},freq[32]={};
void require(bool b, const char* why){
 if(!b){std::fprintf(stderr,"FAIL %s\n",why);std::exit(1);}
}
int size(U q){int s=0;for(;q;q&=q-1)++s;return s;}
int parse(int depth){
 U q=0;
 for(int j=0;j<4;++j){
   int b=std::getchar();require(b!=EOF,"short file");q|=U(b)<<(8*j);
 }
 require(depth<=H && !(q>>N),"invalid depth or mask");
 int k=int(tree.size());
 tree.push_back({q,0});
 if(q){
    ++freq[size(q)];
    parse(depth+1);
    int j=parse(depth+1);
    tree[k].yes=j;
 }
 return k;
}
void subsets(int a,int left,U set,bool k2){
 if(left){
   for(int i=a;i<=N-left;++i)subsets(i+1,left-1,set|(U(1)<<i),k2);
   return;
 }
 if(k2 && (!(set&7)||!(set&56)))return;
 int j=0,t=0;
 while(tree[j].mask){
   j=(tree[j].mask&set)?tree[j].yes:j+1;
   ++t;
 }
 require(t<=H,"height exceeded");
 require(!tree[j].yes,"two inputs end in the same leaf");
 tree[j].yes=1;
 ++count[t];++seen;
}
int main(int argc,char**argv){
 if(argc>1){
   require(argc==4 || argc==5,"arguments n d h [K2]");
   N=std::atoi(argv[1]);D=std::atoi(argv[2]);H=std::atoi(argv[3]);
 }
 require(N>1&&N<31&&D>0&&D<N&&H>0&&H<31,"parameter range");
 if(argc==5)require(N==26 && D==8 && std::strcmp(argv[4],"K2")==0,"unknown restriction");
 parse(0);
 require(std::getchar()==EOF&&!std::ferror(stdin),"extra data or read error");
 subsets(0,D,0,argc==5);
 for(const Node&x:tree)require(x.yes,"unreachable leaf");
 require(2*seen-1==int(tree.size()),"node count");
 std::printf("PASS n=%d d=%d covered=%d nodes=%zu\n",N,D,seen,tree.size());
 for(int i=0;i<=H;i++)if(count[i])std::printf("depth %d   cases %d\n",i,count[i]);
 for(int i=1;i<=N;i++)if(freq[i])std::printf("size %d   queries %d\n",i,freq[i]);
}
