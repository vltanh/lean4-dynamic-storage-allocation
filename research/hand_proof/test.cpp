#include "pool.hpp"
#include <random>
#include <iostream>
#include <cassert>
#include <algorithm>
int main(){
    three::Policy p;
    std::cout<<"Shared mask bytes: "<<p.mask_bytes<<"\n";
    std::mt19937 gen(1934);
    int pools=0;
    long long changes=0;
    std::vector<int> sizes={36000,1001,1024,4096,8192,50000};
    for(int i=1;i<=240;++i)sizes.push_back(i);
    for(int m:sizes)for(bool adaptive:{false,true}){
        three::Pool pool(p,m,adaptive);
        int h=pool.capacity();
        if(adaptive)assert(h<=9*m/5);
        else assert(h==(m==1?1:m==4?6:(11*m-9)/6));
        if(m==36000)std::cout<<"M="<<m<<" adaptive="<<adaptive<<" units="<<h
                            <<" cell record bytes="<<pool.cell_bytes()<<"\n";
        ++pools;
        std::vector<bool> used(h);
        std::vector<three::Pool::Handle> live;
        int vol=0;
        auto take=[&](int k){
            auto u=pool.allocate(k);
            assert(u.length==k && u.start>=0 && u.start<=h-k);
            for(int j=u.start;j<u.start+k;++j){assert(!used[j]);used[j]=true;}
            live.push_back(u);vol+=k;++changes;
            assert(pool.used()==vol);
        };
        auto drop=[&](int i){
            auto u=live[i];live[i]=live.back();live.pop_back();
            for(int j=u.start;j<u.start+u.length;++j){assert(used[j]);used[j]=false;}
            pool.release(u);vol-=u.length;++changes;
            assert(pool.used()==vol);
        };
        for(int i=1;i<=3;++i){
            while(vol+i<=m)take(i);
            while(!live.empty())drop(gen()%live.size());
        }
        for(int step=0;step<10000;++step){
            if(vol==m || (vol>0 && gen()%100<45))drop(gen()%live.size());
            else take(1+gen()%std::min(3,m-vol));
        }
        while(!live.empty())drop(gen()%live.size());
        assert(std::find(used.begin(),used.end(),true)==used.end());
    }
    std::cout<<pools<<" pools, "<<changes<<" allocations and releases passed\n";
}
