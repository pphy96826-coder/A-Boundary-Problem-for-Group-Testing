#pragma once
// Exact tiny decision tree search. Columns hold the candidate sets hit by each item.
// The active candidate mask is passed recursively, with no assumption on the family.
namespace tiny {
using W=uint64_t;
inline int bits(W x){return __builtin_popcountll(x);}
inline W lowest(W x){return x&-x;}
long long v[20]={},lost[20]={};
struct Solver {
 int n,budget;
 W col[32];
 inline bool four(W m) const {
    W one=0;
    for(int j=0;j<n;j++){
        W x=col[j]&m;
        int z=bits(x);
        if(z==2)return true;
        if(z==1){
            if(one && x!=one)return true;
            one=x;
        }
    }
    return false;
 }
 inline bool three(W m,int z) const {
    W seen[128]={};
    W one=0,arr[32];
    int k=0;
    for(int j=0;j<n;j++){
        W x=col[j]&m;
        int a=bits(x);
        if(a==0||a>4)continue;
        if(a==4){
            if(four(x)&&(z<8||four(m^x)))return true;
            continue;
        }
        if(z==7 && a==3 && four(m^x))return true;
        if(a==1)one|=x;
        bool dup=false;
        for(int i=0;i<k;i++)if(x==arr[i]){dup=true;break;}
        if(!dup)arr[k++]=x;
    }
    if(bits(one)>=4){
        // Four singles can be solved as a perfect two-level tree, but their complement might not.
        if(z==7||bits(one)>=6)return true;
    }
    if(k<2)return false;
    for(int i=0;i<k;i++){
      for(int j=i+1;j<k;j++){
        W x=arr[i]|arr[j];
        if(x==arr[i]||x==arr[j])continue;
        int a=bits(x);
        if(a>4)continue;
        if(a==4){
            if(four(x)&&(z<8||four(m^x)))return true;
            continue;
        }
        if(z==7&&a==3&&four(m^x))return true;
        for(int l=j+1;l<k;l++){
          W y=x|arr[l];
          if(y==x)continue;
          int b=bits(y);
          if(b>4)continue;
          if(b==4){
              if(four(y)&&(z<8||four(m^y)))return true;
              continue;
          }
          if(z==7&&b==3&&four(m^y))return true;
          for(int t=l+1;t<k;t++){
            W u=y|arr[t];
            if(bits(u)==4&&four(u)&&(z<8||four(m^u)))return true;
          }
        }
      }
    }
    return false;
 }
 // Special path for height 3 on 5 or 6 candidates uses the general routine.
 struct Search{
   Solver* s;
   W m,col[32],cache[256];
   int k,h,z,minimum,half;
   bool rec(W q,int next){
     for(int i=next;i<k;i++){
       W x=q|col[i];
       if(x==q)continue;
       int a=bits(x);
       if(a>half)continue;
       if(a>=minimum){
         unsigned index=(x*0x9e3779b97f4a7c15ULL)>>56;
         if(cache[index]!=x){
           cache[index]=x;
           if(a*2<z){
             if(s->go(m^x,z-a,h-1) && s->go(x,a,h-1))return true;
           }else{
             if(!s->go(x,a,h-1))continue;
             if(s->go(m^x,z-a,h-1))return true;
           }
         }
       }
       if(a<half && rec(x,i+1))return true;
     }
     return false;
   }
 };
 bool go(W m,int z,int h) {
    ++v[h]; if(--budget<=0)return true;
    if(z<=h+1)return true;
    if(z>(1<<h))return false;
    if(h==2)return four(m);
    if(h==3&&z>=7)return three(m,z);
    Search b;
    b.s=this;b.m=m;b.z=z;b.h=h;
    b.half=1<<(h-1);b.minimum=max(1,z-b.half);
    int k=0;
    for(int j=0;j<n;j++){
       W c=col[j]&m;
       int t=bits(c);
       if(!c||t>b.half||c==m)continue;
       int i=0;while(i<k && b.col[i]!=c)i++;
       if(i==k)b.col[k++]=c;
    }
    b.k=k;
    memset(b.cache,0,sizeof(b.cache));
    bool ans=b.rec(0,0);
    if(!ans)lost[h]++;
    return ans;
 }
 bool start(int nn,const Masks& rows,int h){
    n=nn;budget=tiny_budget;
    int z=rows.size();
    memset(col,0,n*sizeof(W));
    for(int i=0;i<z;i++)for(Bits x=rows[i];x;x&=x-1)col[first(x)]|=W(1)<<i;
    int a=0;
    W all=~W(0)>>(64-z);
    for(int i=0;i<n;i++)if(col[i]&&col[i]!=all)col[a++]=col[i];
    n=a;
    return go(all,z,h);
 }
};
}
