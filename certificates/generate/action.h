#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <functional>
#include <map>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Bits=uint32_t;
using W=uint64_t;
using Masks=vector<Bits>;
using Clock=chrono::steady_clock;
auto start=Clock::now();
double elapsed(){return chrono::duration<double>(Clock::now()-start).count();}
inline int pc(Bits q){return __builtin_popcount(q);}
inline Bits low(Bits q){return q&-q;}
inline int first(Bits q){return __builtin_ctz(q);}
inline Bits ones(int n){return (1u<<n)-1;}
inline int ceil_log(int z){return z<=1?0:32-__builtin_clz(z-1);}
int C[32][32],ordinary[32][32];
int readnum(const char* name,int def){
 (void)name; return def;
}
int tiny_budget=readnum("TINY",80);
#include "small2.h"
int cap=readnum("CAP",11),rowcut=readnum("ROWCUT",4),precheck=readnum("PRE",0);
int probes=readnum("PROBES",0),forcebits=readnum("BITS",3),skipat=readnum("SKIP",0);
int rootmode=readnum("ROOTS",1),limitlog=readnum("FREQ",2000000),toplimit=readnum("LIMIT",0);
int locallimit=readnum("LOCAL",0),slope=readnum("SLOPE",1),tiebreak=readnum("TIE",1),cutratio=readnum("RATIO",100);
int seedlevel=readnum("SEED",0);
int cachebits=readnum("CACHE",22);
int levels[32]={1000,1000,1000,1000,1000,1000,900,858,815,778,735,695,650,610,570,525,500,480,460,440,420,400,380,360,340};
int maxlevel=readnum("E",0),onepass=readnum("PASS",0);
long long limit=readnum("MAXNODES",30000000);
long long nodes=0, visits=0,rejected=0,hits=0,grouped=0,qt=0,attempts=0,proberes=0;
long long localstart=0;
long long dist[32][2]={},age[32]={},byeffort[16][2]={};
bool truncated=false;
void setup(){
 for(int i=0;i<31;i++){
  C[i][0]=C[i][i]=1;
  for(int j=1;j<i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];
 }
 for(int n=2;n<=26;n++)for(int d=1;d<n;d++){
  int m=0;
  for(int q=0;q<d;q++)m=max(m,min(n-1,2*q+ceil_log(C[n-q][d-q])));
  if(d<=8)m=max(m,min(n-1,3*d-1));
  if(d<8 && n>=3*d+2)m=max(m,3*d);
  if(d>1)m=max(m,min(n-1,2+ordinary[n-1][d-1]));
  if(d+1<n)m=max(m,ordinary[n-1][d]);
  ordinary[n][d]=m;
 }

}
struct Graph{
 Bits a[28];int r=0;
 inline void put(Bits x){a[r++]=x;}
 inline void add(Bits x){
  int j=0;
  for(int i=0;i<r;i++){
   Bits y=a[i];
   if((x&y)==y)return;
   if((x&y)!=x)a[j++]=y;
  }
  a[j++]=x;r=j;
 }
 inline Graph without(Bits bad)const{
   Graph out;
   for(int i=0;i<r;i++)if(!(a[i]&bad))out.put(a[i]);
   return out;
 }
 inline Graph negate(Bits good)const{
   Graph out;
   for(int i=0;i<r;i++){Bits x=a[i]&~good;out.add(x);}
   return out;
 }
 inline Bits single()const{
   Bits u=0;
   for(int i=0;i<r;i++)if(pc(a[i])==1)u|=a[i];
   return u;
 }
 inline Bits pairpin()const{
   Bits p=0,f=0;
   for(int i=0;i<r;i++){p|=f&a[i];f|=a[i];}
   for(int i=0;i<r;i++)if(pc(a[i])==2&&!(a[i]&p))return low(a[i]);
   return 0;
 }
};
inline uint32_t mix(uint32_t x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
const int RMAX=16;
struct Entry{
 uint32_t hdr,action;
 uint16_t neg;
 uint8_t lo,hi;
 uint32_t rep[RMAX];
};
Entry* table;
uint32_t mask;
struct Shape{
 uint32_t rep[32],header,index;
 Bits cells[32],colmap[32];
 Bits encode(Bits q)const{
   Bits out=0;int n=header>>16;
   for(int i=0;i<n;i++)if(q&colmap[i])out|=1u<<i;
   return out;
 }
 Bits decode(Bits q)const{
   Bits out=0;
   for(;q;q&=q-1)out|=colmap[first(q)];
   return out;
 }
 int m;
 void build(const Graph& p,Bits u,int n,int d){
   Bits touched=0;
   uint32_t colors[32]={},inc[32]={};
   for(int i=0;i<p.r;i++){touched|=p.a[i];colors[i]=pc(p.a[i]);}
   if(p.r>=3)for(int z=0;z<2;z++){
     for(int j=0;j<p.r;j++){
       auto c=mix(colors[j]+13);
       for(Bits b=p.a[j];b;b&=b-1)inc[first(b)]+=c;
     }
     for(Bits b=touched;b;b&=b-1){int i=first(b);inc[i]=mix(inc[i]);}
     for(int j=0;j<p.r;j++){
       uint32_t c=pc(p.a[j]);
       for(Bits b=p.a[j];b;b&=b-1)c+=inc[first(b)];
       colors[j]=c;
     }
     memset(inc,0,sizeof(inc));
   }
   pair<uint32_t,Bits> rows[32];
   for(int i=0;i<p.r;i++)rows[i]={colors[i],p.a[i]};
   sort(rows,rows+p.r);
   for(int i=0;i<p.r;i++)for(Bits b=rows[i].second;b;b&=b-1)inc[first(b)]|=1u<<i;
   uint32_t pack[32];int k=0;
   for(Bits b=touched;b;b&=b-1){int i=first(b);pack[k++]=(inc[i]<<5)|i;}
   sort(pack,pack+k);
   for(int i=0;i<k;i++)colmap[i]=1u<<(pack[i]&31);
   int ind=k;
   for(Bits b=u^touched;b;b&=b-1)colmap[ind++]=low(b);
   assert(ind==n);
   memset(rep,0,p.r*sizeof(Bits));m=0;
   for(int i=0;i<k;){
     uint32_t g=pack[i]>>5;
     Bits c=0;
     int j=i;
     while(j<k && pack[j]>>5==g)c|=1u<<(pack[j++]&31);
     cells[m++]=c;
     for(Bits b=g;b;b&=b-1)rep[first(b)]|=ones(j)^ones(i);
     i=j;
   }
   if(touched!=u)cells[m++]=u^touched;
   sort(rep,rep+p.r);
   header=(n<<16)|(d<<8)|p.r;
   W h=header+0xd6e8feb86659fd93ULL;
   for(int i=0;i<p.r;i++)h=(h^rep[i])*0xa24baed4963ee407ULL;
   index=(h^(h>>29))&mask;
 }
 inline Entry* get(int r,bool create=false)const{
   if(r>RMAX)return nullptr;
   Entry* p=table+index;
   if(p->hdr==header&&memcmp(p->rep,rep,r*sizeof(Bits))==0)return p;
   if(!create)return nullptr;
   p->hdr=header;p->action=0;p->lo=0;p->hi=99;p->neg=0;
   memcpy(p->rep,rep,r*sizeof(Bits));
   return p;
 }
};
int basic(int n,int d,const Graph& p){
 if(!p.r)return ordinary[n][d];
 Bits common=~0u;int small=32,big=0;
 for(int i=0;i<p.r;i++){
  common&=p.a[i];int q=pc(p.a[i]);small=min(small,q);big=max(big,q);
 }
 int lb=common?ordinary[n-1][d-1]+int(pc(common)>=2):0;
 if(p.r==1 && small>=2 && d<=8)lb=max(lb,min(n-2,3*d-2));
 if(p.r==2 && small>=2 && big>=3 && d<=8)lb=max(lb,min(n-3,3*d-3));
 if(d<8 && n>=3*d+2){
  if(pc(common)>=3)lb=max(lb,3*d-1);
  if(d>=2&&p.r==2&&small>=3&&pc(p.a[0]|p.a[1])>=5)lb=max(lb,3*d-2);
 }
 if(d<=8&&n>=3*d&&pc(common)>=3)lb=max(lb,3*d-2);
 return lb;
}
struct Pool{
 Masks words;
 void all(Bits left,Bits fixed,int need){
   if(need==0){words.push_back(fixed);return;}
   while(pc(left)>=need){Bits b=low(left);left-=b;all(left,fixed|b,need-1);}
 }
 void generate(const Graph& p,Bits left,Bits fixed,int need){
   if(need<0||pc(left)<need)return;
   Bits small=0;
   for(int i=0;i<p.r;i++)if(!(p.a[i]&fixed)){
    Bits opts=p.a[i]&left;
    if(!opts||!need)return;
    if(!small||pc(opts)<pc(small))small=opts;
   }
   if(!small){all(left,fixed,need);return;}
   while(small){Bits b=low(small);small-=b;left-=b;generate(p,left,fixed|b,need-1);}
 }
 void filter(const Pool &a,Bits good,Bits plus,Bits fixed,Bits u){
   for(Bits x:a.words)if(!(x&good)&&(!plus||(x&plus))&&(x&fixed)==fixed)words.push_back(x&u);
 }
};
struct Counts{
 int n,d;Masks unions;
 void build(int nn,int dd,const Graph& p){
  n=nn;d=dd;unions.resize(1u<<p.r);
  int k=1;
  for(int i=0;i<p.r;i++){for(int j=0;j<k;j++)unions[j+k]=unions[j]|p.a[i];k*=2;}
  if(k>=2)for(int i=0;i<k/2;i++)if(pc(i)&1)swap(unions[i],unions[i+k/2]);
 }
 int neg(Bits q)const{
   int k=unions.size()/2;
   if(!k)return C[n-pc(q)][d];
   int64_t val=0;
   for(int i=0;i<k;i++)val+=C[n-pc(q|unions[i])][d]-C[n-pc(q|unions[i+k])][d];
   return val;
 }
};
struct Query{Bits q;int no;};
struct Choice{
 int n,d,z,h,m,half,lim,lbound;
 const Graph& p;const Shape& f;
 Counts cnt;
 vector<Query> qs;
 vector<W> col,stack;
 int words;
 Choice(Bits u,int dd,int hh,int zz,const Graph& p,const Shape& f):n(pc(u)),d(dd),z(zz),h(hh),m(f.m),half(1<<(h-1)),lim(n-h),lbound(max(1,z-half)),p(p),f(f){}
 template<bool explicitlist>void gather(int from,Bits q,int k){
   if(k>=lim)return;
   for(int i=from;i<m;i++){
     Bits next=q;
     int a=k;
     for(Bits c=f.cells[i];c&&a<lim;c&=c-1){
       next|=low(c);++a;
       int no;
       if constexpr(explicitlist){
        W* dst=stack.data()+a*words;
        const W *src=dst-words,*cc=col.data()+first(c)*words;
        no=0;
        for(int j=0;j<words;j++)no+=__builtin_popcountll(dst[j]=src[j]&~cc[j]);
       }else no=cnt.neg(next);
       if(no<lbound)break;
       if(no<=half&&no<z)qs.push_back({next,no});
       gather<explicitlist>(i+1,next,a);
     }
   }
 }
 void generate(const Pool& data){
   qs.reserve(24);
   if(data.words.empty()){
    if(cnt.unions.empty())cnt.build(n,d,p);
    gather<false>(0,0,0);
   }else{
    words=(z+63)/64;
    col.resize(26*words);stack.resize((lim+1)*words);
    for(int i=0;i<z;i++){
     W bit=W(1)<<(i&63);stack[i>>6]|=bit;
     for(Bits b=data.words[i];b;b&=b-1)col[first(b)*words+(i>>6)]|=bit;
    }
    gather<true>(0,0,0);
   }
   auto cmp=[&](const Query&a,const Query&b){
     int x=abs(2*a.no-z),y=abs(2*b.no-z);
     if(x==y)return pc(a.q)<pc(b.q);
     return x<y;
   };
   if(qs.size()<=40||tiebreak==2)sort(qs.begin(),qs.end(),cmp);
   else partial_sort(qs.begin(),qs.begin()+12,qs.end(),cmp);
 }
};
inline bool allowed(int h,int z,int r,int e){
 if(r<rowcut||z<0)return true;
 if(h<=0)return z>=2;
 int delta=e*22;
 return 1000LL*z>(1LL<<h)*(levels[h]-delta);
}
inline int capat(int e,int h,int z){
 return cap+e;
}
inline void show(Bits q){
 for(;q;q&=q-1)putchar('a'+first(q));
}
bool feasible(Bits u,int d, Graph p,int h,int z,int depth,int e,const Pool* parent=nullptr,Bits good=0,Bits plus=0){
 ++visits;
 if(depth&&(nodes>=limit || (locallimit&&nodes-localstart>=locallimit))){truncated=true;return true;}
 if(z>=0 && z<=h+1)return true;
 if(z>=2 && (h<=0 || z>(1<<h)))return false;
 if(!u||d<=0||d>=pc(u)||h>=pc(u)-1||h>=(pc(u)+3*d)/2-1)return true;
 if(depth && !allowed(h,z,p.r,e))return true;
 if(p.r && !p.a[0])return true;
 Bits fixed=0;
 for(;;){
   Bits b=p.single();
   if(!b)break;
   fixed|=b;
   u^=b;d-=pc(b);p=p.without(b);
   if(d<=0||pc(u)<=d||h>=pc(u)-1||h>=(pc(u)+3*d)/2-1)return true;
 }
 for(;;){
   Bits b=p.pairpin();if(!b)break;
   fixed|=b;u^=b;--d;--h;p=p.without(b);z=-1;
   if(d<=0||pc(u)<=d||h>=pc(u)-1||h>=(pc(u)+3*d)/2-1)return true;
 }
 int n=pc(u);
 if(h<0)return true;
 if(basic(n,d,p)>h)return false;
 if(depth && z>=0 && p.r>=capat(e,h,z))return true;
 Shape f;f.build(p,u,n,d);
 if(auto ptr=f.get(p.r)){
   if(ptr->lo>h){hits++;return false;}
   if(ptr->hi<=h && ptr->neg>=e+1){hits++;return true;}
 }
 if(h<1){
   if(z<0&&p.r<=18){Counts a;a.build(n,d,p);z=a.neg(0);}
   return z<=1;
 }
 if(depth && p.r>=capat(e,h,z) && z<0 && p.r>18)return true;
 int ex0=0;
 Choice c(u,d,h,z,p,f);
 Pool data;
 if(z<0){
   if(p.r>18){fprintf(stderr,"big rows %d\n",p.r); return true;}
   if(parent && !parent->words.empty()){
     data.filter(*parent,good,plus,fixed,u);
     z=data.words.size();ex0=1;
   }else{
     c.cnt.build(n,d,p);z=c.cnt.neg(0);
   }
   if(z<=h+1||z<=1)return true;
   if(z>(1<<h))return false;
   c.z=z;c.lbound=max(1,z-c.half);
 }
 if(depth && (!allowed(h,z,p.r,e)||p.r>=capat(e,h,z)))return true;
 if(++nodes%limitlog==0){
   fprintf(stderr,"%.2f sec %lld nodes %lld hits %lld fail %lld q\n",elapsed(),nodes,hits,rejected,qt);
 }
 auto save=[&](bool answer,Bits act=0){
   ++dist[h][int(answer)];++byeffort[e][int(answer)];
   if(!answer)++rejected;
   Entry* ptr=f.get(p.r,true);
   if(ptr){
     if(!answer)ptr->lo=max<int>(ptr->lo,h+1);
     else{ptr->neg=e+1;ptr->hi=h;ptr->action=f.encode(act);}
   }
   return answer;
 };
 if(!ex0 && ((h<=6 && tiny_budget)||(p.r>=forcebits && z<=min(1<<(p.r+5),16384)))){
   data.words.reserve(z);
   if(parent && !parent->words.empty())data.filter(*parent,good,plus,fixed,u);
   else data.generate(p,u,0,d);
   if(int(data.words.size())!=z){fprintf(stderr,"mismatch %zu %d\n",data.words.size(),z);abort();}
   ex0=1;
 }
 if(ex0){
   if(h<=6 && tiny_budget){
    tiny::Solver t;bool a=t.start(26,data.words,h);
    if(t.budget<=0){proberes++;fprintf(stderr,"tiny cutoff at %d %d\n",h,z);}
    return save(a);
   }
   Bits must=u,some=0;
   for(Bits x:data.words){must&=x;some|=x;}
   if(must||some!=u){
     Graph sub=p.without(must).negate(u^some);
     return save(feasible(some^must,d-pc(must),sub,h,z,depth+1,e));
   }
 }
 if(probes && h>=10 && p.r<=probes){
   for(int j=0;j<f.m;j++){
     Bits b=low(f.cells[j]);
     Graph sub=p.without(b);
     int k=p.r-sub.r;
     if(!k)continue;
     if(k>=2&&!feasible(u^b,d-1,sub,h,-1,depth+1,0))return save(false);
     if(k>2)continue;
     if(k==2){Bits x=0;for(int i=0;i<p.r;i++)if(p.a[i]&b)x|=p.a[i];sub.add(x^b);}
     if(!feasible(u^b,d-1,sub,h-1,-1,depth+1,0))return save(false);
   }
 }
 c.generate(data);qt+=c.qs.size();
 Masks badP,badM;
 for(auto q0:c.qs){
   Bits q=q0.q;int no=q0.no;
   bool skip=false;
   for(Bits x:badP)if((q&x)==x){skip=true;break;}
   if(skip)continue;
   for(Bits x:badM)if((q&x)==q){skip=true;break;}
   if(skip)continue;
   if(!depth)localstart=nodes;
   ++attempts;
   auto neg=[&](int t){
     bool ans=feasible(u^q,d,p.negate(q),h-1,no,depth+1,t,&data,q,0);
     if(!ans)badM.push_back(q);
     return ans;
   };
   auto pos=[&](int t){
     Graph x=p;x.add(q);
     bool ans=feasible(u,d,x,h-1,z-no,depth+1,t,&data,0,q);
     if(!ans)badP.push_back(q);
     return ans;
   };
   bool ok=true;
   for(int lev=(precheck&&e&&h>=precheck)?0:e;lev<=e;lev++){
     if(no*200>z*cutratio)ok=neg(lev)&&pos(lev);
     else ok=pos(lev)&&neg(lev);
     if(!ok)break;
   }
   if(!depth&&rootmode){
     printf("q=");show(q);
     printf(" no=%d ok=%d side=%c nodes=%lld step=%lld secs=%.1f\n",no,int(ok),ok?'?':(!badP.empty()&&q==badP.back()?'+':'-'),nodes,nodes-localstart,elapsed());
     fflush(stdout);
   }
   if(ok){
     if(!depth && rootmode){++grouped;continue;}
     return save(true,q);
   }
 }
 if(!depth && rootmode)return grouped>0;
 return save(false);
}
