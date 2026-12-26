#define main boundary_entry
#include "verify_boundary.cpp"
#undef main
#include <cassert>

int main(){
    for(int n=0;n<=27;n++){
        C[n][0]=C[n][n]=1;
        for(int d=1;d<n;d++)C[n][d]=C[n-1][d-1]+C[n-1][d];
    }
    int count=0,checks=0,hits=0;
    for (int n=2;n<=5;++n) for(int d=1;d<n;++d) {
        int N=(1<<n)-1;
        Masks raw;
        for(int x=0;x<=N;++x)if(bits(x)==d)raw.push_back(x);
        Masks optimum(1<<raw.size());
        for(int f=0;f<int(optimum.size());++f) {
            Masks pools;
            for(int i=0;i<int(raw.size());++i)if(!(f&(1<<i)))pools.push_back(N^raw[i]);
            if(bits(f)>=2) {
                int best=n;
                for(int q=1;q<=N;q++){
                    int y=0;
                    for(int i=0;i<int(raw.size());++i)
                        if((f&(1<<i))&&(raw[i]&q))y|=1<<i;
                    if(y&&y!=f)best=min(best,1+max(optimum[y],optimum[f^y]));
                }
                optimum[f]=best;
            }
            ++count;
            for(int h=0;h<n;++h){
                ++checks;
                if(reject(n,d,h,pools)){
                    ++hits;
                    assert(h<optimum[f]);
                }
            }
        }
    }
    cout<<count<<" full subfamilies, "<<checks<<" budgets, "<<hits<<" certified rejections"<<endl;
    for(auto t:vector<tuple<int,int,int>>{{23,7,20},{24,8,22},{26,8,22},{26,9,24},{27,9,24}}){
        int n,d,h;tie(n,d,h)=t;
        memo.clear();
        if(!reject(n,d,h,{}))return 1;
        cout<<"Independent M("<<n<<","<<d<<") >= "<<h+1<<", "<<memo.size()<<" cached states"<<endl;
    }
}
