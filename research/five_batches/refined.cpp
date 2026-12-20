#include <fstream>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <cstdint>
#include <chrono>
#include <string>
using namespace std;
using N=array<int,4>;
struct Hash {size_t operator()(const N&a)const{uint64_t x=32771;for(int i:a)x=x*1000003+i;return x^(x>>23);}};
using I=uint64_t;
// Flat cache for integer keys. Only performance, no hash equality shortcuts.
struct Table{
 vector<I> keys=vector<I>(256,0);
 vector<int> vals=vector<int>(256,0);
 int size=0;
 int slot(I k) const {
  I x=k;
  x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;x^=x>>31;
  int i=x&(keys.size()-1);
  while(keys[i]&&keys[i]!=k)i=(i+1)&(keys.size()-1);
  return i;
 }
 int lookup(I k)const{assert(k);int i=slot(k);return keys[i]?vals[i]:-1;}
 int &operator[](I k){
   assert(k);
   if(2*size>=(int)keys.size()){
      auto old=move(keys);auto v=move(vals);size=0;
      keys.assign(2*old.size(),0);vals.assign(keys.size(),0);
      for(int i=0;i<(int)old.size();i++)if(old[i])(*this)[old[i]]=v[i];
   }
   int i=slot(k);if(!keys[i])size++;
   keys[i]=k;return vals[i];
 }
};
int input_arcs[2][9][4][2]{};
struct DAG{
 vector<N> ns={N{},N{}}; // 0 is empty, 1 contains the empty word
 unordered_map<N,int,Hash> intern;
 Table both[2];
 unordered_map<int,int> pre[4],cl;
 unordered_map<I,int> keep;
 int mk(N a){
   if(a==N{})return 0;
   auto [p,fresh]=intern.emplace(a,ns.size());
   if(fresh)ns.push_back(a);
   return p->second;
 }
 int boolean(int a,int b,int op){
   if(a>b)swap(a,b);
   if(a==0)return op?b:0;
   if(a==b)return a;
   auto&cache=both[op];
   I mask=(I(a)<<32)+b;
   if(int r=cache.lookup(mask);r>=0)return r;
   N x=ns[a],y=ns[b];
   for(int j=0;j<=3;j++)x[j]=boolean(x[j],y[j],op);
   return cache[mask]=mk(x);
 }
 int pred(int a,int k){
   if(a<2)return 0;
   if(auto it=pre[k].find(a);it!=pre[k].end())return it->second;
   N x=ns[a];int b=x[k];
   for(int j=1;j<k;j++)b=mk({b,0,0,0});
   for(int& j:x)j=pred(j,k);
   x[0]=boolean(x[0],b,1);
   return pre[k][a]=mk(x);
 }

 int demand(int a,int b,int t){
  if(!a||b<=0)return a;
  if(a==1)return 0;
  I key=I(a)*256+b*4+t;
  if(auto it=keep.find(key);it!=keep.end())return it->second;
  N x=ns[a];int c=x[t];for(int j=1;j<t;j++)c=mk({c,0,0,0});
  for(int k=0;k<=3;k++)x[k]=demand(x[k],b-k,t);
  x[0]=boolean(x[0],c,1);
  int res=mk(x);keep[key]=res;return res;
 }
 int inward(int a){
   if(a<2)return a;
   if(auto it=cl.find(a);it!=cl.end())return it->second;
   N x=ns[a];int b=x[0]; x[0]=inward(b);
   for(int i=1;i<=3;i++){
     x[i]=boolean(inward(x[i]),inward(b),0);
     b=ns[b][0];
   }
   return cl[a]=mk(x);
 }
 int limit(int n,int lo,int hi){
   vector<vector<int>> t(n+1,vector<int>(hi+1));
   for(int h=0;h<=hi;h++) t[0][h]=h>=lo;
   for(int i=1;i<=n;i++)for(int h=0;h<=hi;h++){
     N x={t[i-1][h],0,0,0};
     for(int b=1;b<=min(i,3)&&b+h<=hi;b++)x[b]=t[i-b][h+b];
     t[i][h]=mk(x);
   }
   return t[n][0];
 }
 int copy(int i,DAG&from,vector<int>&memo){
   if(i<2)return i;
   if(memo[i])return memo[i];
   N x=from.ns[i];for(int&j:x)j=copy(j,from,memo);
   return memo[i]=mk(x);
 }
 int collect(int r){
   DAG b;vector<int> m(ns.size());
   int y=b.copy(r,*this,m);
   swap(*this,b);return y;
 }
 uint64_t count(int r){
  vector<uint64_t> c(ns.size());
  c[1]=1;
  for(int i=2;i<(int)ns.size();i++)for(int j:ns[i])c[i]+=c[j];
  return c[r];
 }
 unordered_map<I,int> W;
 int mod=0;
 int waste(int n,int state,int budget,int alpha){
  if(!n)return budget>=0;
  if(budget < -2*n)return 0;
  I key=n+64*(state+10*(budget+100));if(W.count(key))return W[key];
  N x={};for(int b=0;b<=min(n,alpha);b++){
    auto [u,w]=input_arcs[mod][state][b];x[b]=waste(n-max(b,1),u,budget-w,alpha);
  }
  return W[key]=mk(x);
 }

 vector<int> units;
 int best(int x){
   if(x<2)return x==1?0:-100;
   if(units.size()<=x)units.resize(x+1,-150);
   if(units[x]!=-150)return units[x];
   int u=max(best(ns[x][0]),1+best(ns[x][1]));
   return units[x]=u;
 }

 int solve(int n,int a,int b,int c,int mode,int init=0){
   int alpha=mode==0?2:3;
   int f=init;
   if(!init){
     f=waste(n,0,n-c,alpha);
     W.clear();mod=1;f=boolean(f,waste(n,0,n-b,alpha),0);
   }
   if(mode==1)a=0;
   f=boolean(f,capUnits(n,a),0);
   f=boolean(f,limit(n,0,max({a,b+1,mode==0?0:c+2})),0);
   for(;;){
     f=collect(f);
     int s=f;
     if(mode!=0)s=inward(demand(s,c,3));
     if(b&&s)s=inward(demand(s,b,2));
     if(a&&s)s=inward(demand(s,a,1));
     units.clear();
     if(!s||best(s)<a)return 0;
     if(f==s)return f;
     f=s;
   }
 }
 int relabel(int i,int k,DAG& from,vector<int>& memo){
   if(i<2)return i;
   if(memo[i])return memo[i];
   N x=from.ns[i];int u=i;
   for(int l=0;l<k;l++)u=from.ns[u][0];
   x[k]=u;
   for(auto &v:x)v=relabel(v,k,from,memo);
   return memo[i]=mk(x);
 }
 int project(int i,int k,DAG& from){
   vector<int> memo(from.ns.size(),0);return relabel(i,k,from,memo);
 }
 int capUnits(int n,int a){
   vector<vector<int>> T(n+1,vector<int>(a+1,1));
   for(int i=1;i<=n;i++)for(int k=0;k<=a;k++)T[i][k]=mk({T[i-1][k],k?T[i-1][k-1]:0,i>=2?T[i-2][k]:0,i>=3?T[i-3][k]:0});
   return T[n][a];
 }
 int only23(int n){
   vector<int> t={1};
   for(int i=1;i<=n;i++)t.push_back(mk({t[i-1],0,i>=2?t[i-2]:0,i>=3?t[i-3]:0}));
   return t[n];
 }
};
int main(int argc,char**argv){
 int n=stoi(argv[1]);assert(n<=30);
 for(int k=0;k<2;k++)for(int i=0;i<(k?3:9);i++)for(auto &x:input_arcs[k][i])cin>>x[0]>>x[1];
 assert(cin);
 int a,b,c;
 while(cin>>a>>b>>c){

   DAG g,h,t;
   int p=g.solve(n,a,b,c,1);
   if(!p){cout<<n<<" "<<a<<" "<<b<<" "<<c<<" 0"<<endl;continue;}
   int q=h.solve(n,a,b,c,0);
   if(!q){cout<<n<<" "<<a<<" "<<b<<" "<<c<<" 1"<<endl;continue;}
   p=g.collect(p);q=h.collect(q);
   int x=t.project(p,1,g),y=t.project(q,3,h);
   int m=t.boolean(x,y,0);
   int f=m?t.solve(n,a,b,c,2,m):0;
   cout<<n<<" "<<a<<" "<<b<<" "<<c<<" "<<(f?3:2)<<endl;
   if(f&&argc>2){
     ofstream out(argv[2]);f=t.collect(f);out<<f<<" "<<t.ns.size()<<"\n";
     for(auto v:t.ns)out<<v[0]<<" "<<v[1]<<" "<<v[2]<<" "<<v[3]<<"\n";
   }
 }
}
