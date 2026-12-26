#if defined(NDEBUG)
#error "This tree generator requires assertions enabled."
#endif
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "Use a little-endian computer for generating a tree."
#endif
#include "action.h"
struct LNode{Bits q;int zero,one;};
vector<LNode> tree;
int make(Bits q,int zero,int one){
 assert(q);tree.push_back({q,zero,one});return int(tree.size()-1);
}
long long cnt[16]={};
using Family=Masks;
void split(const Family& a,Bits q,Family& f0,Family& f1){
 f0.reserve(a.size()/2);f1.reserve(a.size()/2);
 for(Bits x:a) ((x&q)?f1:f0).push_back(x);
}
int clip(int root,Bits clear,const Family& f,int h){
 if(f.size()==1)return -1;
 if(root<0||!h){fprintf(stderr,"clip failure %d %d %zu\n",root,h,f.size());abort();}
 auto nd=tree[root];Bits q=nd.q&~clear;
 Family f0,f1;split(f,q,f0,f1);
 if(f0.empty())return clip(nd.one,clear,f1,h);
 if(f1.empty())return clip(nd.zero,clear,f0,h);
 int a=clip(nd.zero,clear,f0,h-1);
 int b=clip(nd.one,clear,f1,h-1);
 return make(q,a,b);
}
int generic(Bits u,int d,int h,const Family& f){
 if(f.size()==1)return -1;
 if(h<1 || f.size()>size_t(1)<<h){fprintf(stderr,"generic cap fail %d %d %d %zu\n",pc(u),d,h,f.size());abort();}
 Bits x=low(u);
 if(h>=pc(u)-1 || int(f.size())<=h+1){
   Bits q=low(f[0]^f[1]);assert(q&u);
   Family a,b;split(f,q,a,b);
   int i=generic(u^q,d,h-1,a);int j=generic(u^q,d-1,h-1,b);
   return make(q,i,j);
 }
 if(h<(pc(u)+3*d)/2-1){fprintf(stderr,"generic HHW fail\n");abort();}
 Bits y=low(u^x),q=x|y;
 Family a,b;split(f,q,a,b);
 int i=-2,j=-2;
 if(!a.empty())i=generic(u^q,d,h-1,a);
 if(!b.empty()){
   Family b0,b1;split(b,x,b0,b1);
   int l=-2,r=-2;
   if(!b0.empty())l=generic(u^q,d-1,h-2,b0);
   if(!b1.empty())r=generic(u^x,d-1,h-2,b1);
   j=(l==-2?r:(r==-2?l:make(x,l,r)));
 }
 if(i==-2)return j;
 if(j==-2)return i;
 return make(q,i,j);
}
struct SmallTree{
 W col[26];
 Bits live;
 const Family& f;
 SmallTree(const Family& f):f(f){
   memset(col,0,sizeof(col));live=0;
   assert(f.size()>=2&&f.size()<=64);
   for(int i=0;i<int(f.size());i++){
    for(Bits b=f[i];b;b&=b-1)col[first(b)]|=W(1)<<i;
   }
   for(int i=0;i<26;i++)if(col[i]&&col[i]!=all())live|=1u<<i;
 }
 W all()const{return ~W(0)>>(64-f.size());}
 int find(W m,int h,Bits remain,Bits q,W hit,int count){
   int half=1<<(h-1);
   for(Bits w=remain;w;w&=w-1){
     Bits b=low(w); W u=hit|(m&col[first(b)]);
     if(u==hit||u==m)continue;
     int z=__builtin_popcountll(u);
     if(z>half)continue;
     if(count-z<=half){
       int save=tree.size();
       int a=go(m^u,count-z,h-1);
       if(a!=-2){int c=go(u,z,h-1);if(c!=-2)return make(q|b,a,c);}
       tree.resize(save);
     }
     if(z<half){
       int k=find(m,h,w^b,q|b,u,count);
       if(k!=-2)return k;
     }
   }
   return -2;
 }
 int go(W m,int count,int h){
   if(count<=1)return -1;
   if(h==0||count>(1<<h))return -2;
   if(count==2){
    int i=__builtin_ctzll(m),j=__builtin_ctzll(m&(m-1));return make(low(f[i]^f[j]),-1,-1);
   }
   return find(m,h,live,0,0,count);
 }
 int emit(int h){return go(all(),f.size(),h);}
};
void dump(Bits u,int d,const Graph&p,int h,const Family& f){
 fprintf(stderr,"n=%d d=%d h=%d z=%zu U=%x p",pc(u),d,h,f.size(),u);
 for(int i=0;i<p.r;i++)fprintf(stderr," %u",p.a[i]);
 fprintf(stderr,"\n");fflush(stderr);
}
int emit(Bits u,int d,Graph p,int h,const Family& f,int level=0){
 ++cnt[0];
 if(f.size()==1)return -1;
 if(h<=0 || f.empty() || f.size()>(size_t(1)<<h)){dump(u,d,p,h,f);abort();}
 if(h>=pc(u)-1||h>=(pc(u)+3*d)/2-1||int(f.size())<=h+1){++cnt[1];return generic(u,d,h,f);}
 if(f.size()<=64){
   ++cnt[2];SmallTree t(f);int k=t.emit(h);
   if(k==-2){fprintf(stderr,"no small tree\n");dump(u,d,p,h,f);for(Bits a:f)fprintf(stderr," %u",a);fprintf(stderr,"\n");abort();}
   return k;
 }
 Bits must=u,some=0;
 for(Bits x:f){must&=x;some|=x;}
 some&=u;
 if(must||some!=u){
   ++cnt[3];Graph sub=p.without(must).negate(u^some);
   return emit(some^must,d-pc(must),sub,h,f,level);
 }
 if(Bits x=p.pairpin()){
   ++cnt[4];
   Bits pair=0;for(int i=0;i<p.r;i++)if(p.a[i]&x)pair=p.a[i];
   assert(pc(pair)==2);
   Family a,b;split(f,x,a,b);assert(!a.empty()&&!b.empty());
   int j=emit(u^x,d-1,p.without(x),h-1,b,level+1);
   int i=clip(j,pair^x,a,h-1);
   return make(x,i,j);
 }
 Shape key;key.build(p,u,pc(u),d);
 Entry* ptr=key.get(p.r);
 if(!ptr||!ptr->action||ptr->hi>h){
    if(ptr&&!ptr->action)ptr->hi=99;
    ++cnt[5];
    bool ok=feasible(u,d,p,h,f.size(),0,0);
    ptr=key.get(p.r);
    if(!ok||!ptr||!ptr->action||ptr->hi>h){
     fprintf(stderr,"missing q ok=%d ptr=%d act=%u\n",int(ok),!!ptr,ptr?ptr->action:0);
     dump(u,d,p,h,f);abort();
    }
 }
 Bits q=key.decode(ptr->action);
 if(level<=2){printf("q=");show(q);printf(" %d %zu\n",h,f.size());fflush(stdout);}
 Family a,b;split(f,q,a,b);
 if(a.empty()||b.empty()){fprintf(stderr,"bad q=%x\n",q);dump(u,d,p,h,f);abort();}
 Graph pos=p;pos.add(q);
 int i=emit(u^q,d,p.negate(q),h-1,a,level+1);
 int j=emit(u,d,pos,h-1,b,level+1);
 return make(q,i,j);
}
int depths[32]={};
void write(FILE*fp,int i,int t){
 Bits q=i<0?0:tree[i].q;
 assert(fwrite(&q,4,1,fp)==1);
 if(i==-1){depths[t]++;return;}
 assert(i>=0);
 auto x=tree[i];
 write(fp,x.zero,t+1);write(fp,x.one,t+1);
}
int main(int argc,char**argv){
 if(argc<5)return 2;
 rootmode=0;cap=26;tiny_budget=10000000;cutratio=77;cachebits=23;limit=50000000;
 setup();fill(begin(levels),end(levels),0);
 mask=(1u<<cachebits)-1;
 table=static_cast<Entry*>(calloc(size_t(mask)+1,sizeof(Entry)));assert(table);
 int n=atoi(argv[1]),d=atoi(argv[2]),h=atoi(argv[3]);
 Bits u=ones(n);Graph p;
 for(int i=5;i<argc;i++)p.add(atoi(argv[i]));
 if(!feasible(u,d,p,h,-1,0,0)){printf("failed root\n");return 1;}
 printf("root ok %lld nodes %lld tinycutoff %.2f secs\n",nodes,proberes,elapsed());fflush(stdout);
 Pool a;a.generate(p,u,0,d);
 printf("states %zu\n",a.words.size());fflush(stdout);
 int r=emit(u,d,p,h,a.words);
 assert(tree.size()+1==a.words.size());
 FILE* fp=fopen(argv[4],"wb");assert(fp);write(fp,r,0);assert(!fclose(fp));
 printf("wrote %zu nodes root %d %.2fs\n",tree.size(),r,elapsed());
 for(int j=0;j<32;j++)if(depths[j])printf("depth %d count %d\n",j,depths[j]);
 for(int i=0;i<6;i++)printf("ctr[%d]=%lld ",i,cnt[i]);puts("");
}
