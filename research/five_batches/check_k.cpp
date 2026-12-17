// Independent checker of the five-batch inequalities. No search code used.
// A row shift is in score units except in the outermost list (units of 1/33).
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <unordered_map>
using namespace std;
#ifdef NDEBUG
#error Assertions must be enabled
#endif
int readnum(int lo=-2000000,int hi=2000000){
 int v; if(!(cin>>v)||v<lo||v>hi)throw 1;return v;
}
using Row=vector<int>;
struct Pair{int id,s;};
using List=vector<Pair>;
List list(int limit,bool allow=false){
 List r(readnum(allow?0:1,100000));
 for(auto &x:r)x={readnum(0,limit-1),readnum(-50000,50000)};
 return r;
}
struct Choices{List clear,pending;};
struct State{int color; List items; int next[2];};
struct Edge{int a,x,b,y,c,z;};
int n,m;
vector<Edge> E;
Row P;
vector<Row> V;
vector<List>A;
vector<Choices>B;
vector<State>C;
const int INF=100000000;
// cost(src,dst) = shift sufficient for src to be at least dst.
// -1 means no symbol prepended.
unordered_map<long long,int> memo[3];
template<typename Func>
int cached(int depth,int i,int j,int k,Func f){
 if(i==j&&k<0)return 0;
 long long key=((long long)i*2000001+j)*4+k+1;
 auto &d=memo[depth];auto it=d.find(key);
 if(it!=d.end())return it->second;
 int z=f();d.emplace(key,z);return z;
}
Row hole(const Row &v){
 Row w(n+m);
 for(int r=0;r<n;++r){
   auto e=E[r];
   w[r]=min(v[e.a]+2*e.x,v[e.c]+2*e.z);
 }
 for(int r=0;r<m;++r)w[n+r]=v[P[r]];
 return w;
}
int row(int i,int j,int k){
 return cached(0,i,j,k,[&](){
   const Row &src=V[i],&dst=V[j];
   Row drop=k<0?src:hole(src);if(k==2)drop=hole(drop);
   int d=-INF;
   for(int r=0;r<n+m;r++)d=max(d,dst[r]-drop[r]);
   // A kept symbol prevents a pair crossing it, so pending is impossible.
   if(k>0){
     int h=-INF;
     for(int r=0;r<n;++r){
       auto e=E[r];
       int w=k==1?src[e.b]+2*e.y:src[P[e.c-n]]+2*e.z;
       h=max(h,dst[r]-w);
     }
     d=min(d,h);
   }
   return d+max(0,k);
 });
}
int family(int i,int j,int k){
 return cached(1,i,j,k,[&](){
   int worst=-INF;
   for(auto y:A[j]){
     int best=INF;
     for(auto x:A[i]){
       best=min(best,row(x.id,y.id,k)+y.s-x.s);
       if(best<=worst)break;
     }
     worst=max(worst,best);
   }
   return worst;
 });
}
int replies(int i,int j,int k){
 return cached(2,i,j,k,[&](){
    const auto &v=B[i],&w=B[j];int worst=-INF;
    auto compare=[&](const List &src,const List &dst,int b){
      for(auto x:src){
        int best=INF;
        for(auto y:dst){
          best=min(best,family(x.id,y.id,b)+y.s-x.s);
          if(best<=worst)break;
        }
        worst=max(worst,best);
      }
    };
    compare(v.clear,w.clear,k);
    if(k==-1)compare(v.pending,w.pending,-1);
    if(k==0){
       compare(v.pending,w.clear,2);
       compare(v.clear,w.pending,-1);
    }
    return worst;
 });
}
long long countchecks=0;
void transition(const List &src,const List &dst,int u){
 for(auto y:dst){
   int code=readnum(0,2*src.size()-1),action=code%2;
   assert(action<=max(u,0));
   auto x=src.at(code/2);
   int cost=replies(x.id,y.id,u<0?-1:action);
   int charge=u<0?0:205*u-20;
   assert(33LL*cost+charge+y.s<=x.s);
   countchecks++;
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 n=readnum(481,481);m=readnum(58,58);
 for(int i=0;i<n;i++)E.push_back({readnum(0,n-1),readnum(-100,100),readnum(0,n-1),readnum(-100,100),readnum(n,n+m-1),readnum(-100,100)});
 for(int i=0;i<m;i++)P.push_back(readnum(0,n-1));
 int h=readnum(1,100000);
 vector<array<int,2>> graph(h);
 for(auto &a:graph)for(int &x:a)x=readnum(-1,h-1);
 int nv=readnum(1),na=readnum(1),nb=readnum(1),nc=readnum(h);
 for(int i=0;i<nv;i++){
    Row v(n+m);for(int &x:v)x=readnum();assert(v[0]==0);
    V.push_back(move(v));
 }
 for(int i=0;i<na;i++){
   A.push_back(list(nv));int z=-INF;
   for(auto x:A.back())z=max(z,x.s);
   assert(z==0);
 }
 for(int i=0;i<nb;i++){
   B.push_back({list(na),list(na,true)});int z=INF;
   for(auto x:B.back().clear)z=min(z,x.s);
   assert(z==0);
 }
 for(int i=0;i<nc;i++){
   C.push_back({readnum(0,h-1),list(nb),{readnum(-1,nc-1),readnum(-1,nc-1)}});
   int z=-INF;
   for(auto x:C.back().items)z=max(z,x.s);
   assert(z>=0);
 }
 for(int i=0;i<n;i++)assert(V[0][i]==0);
 assert(A[0].size()==1&&A[0][0].id==0);
 assert(B[0].clear.size()==1&&B[0].clear[0].id==0&&B[0].pending.empty());
 for(int i=0;i<h;i++){
   assert(C[i].color==i);
   transition({{0,0}},C[i].items,-1);
 }
 for(const State &s:C)for(int u=0;u<=1;u++){
   int a=graph[s.color][u],j=s.next[u];
   if(a<0){assert(j==-1);continue;}
   assert(j>=0&&C[j].color==a);
   transition(s.items,C[j].items,u);
 }
 string extra;assert(!(cin>>extra));
 cout<<"K proof verified on "<<nc<<" states and "<<countchecks<<" outer witnesses.\n";
 for(auto &d:memo)cout<<d.size()<<" ";cout<<"distinct inner comparisons\n";
}
