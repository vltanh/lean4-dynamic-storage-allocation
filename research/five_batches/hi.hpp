#include <bits/stdc++.h>
using namespace std;
// Proof search only. All proposed edge witnesses are checked separately.
constexpr int Inf=1000000;
using Vec=vector<int>;
struct Edge { int a,x,b,y,c,z; };
int n,m,N,t,p,h,B,d;
vector<int>P;
vector<Edge>E;
int ex[2000][2][2];
struct R {int i,v; bool operator==(const R &r)const{return i==r.i&&v==r.v;} bool operator<(const R &r)const{return i!=r.i?i<r.i:v<r.v;}};
struct Node{
 Vec a;
 R step[3]={{-1,0},{-1,0},{-1,0}};
};
deque<Node> nodes;
unordered_multimap<size_t,int> all;
R encode(Vec v){
 int z=v[0]; size_t key=0;
 for(int &x:v){if(x<Inf)x-=z;key=key*1000003+x;}
 auto rr=all.equal_range(key);
 for(auto i=rr.first;i!=rr.second;++i)if(nodes[i->second].a==v)return {i->second,z};
 int i=nodes.size();all.emplace(key,i);nodes.push_back({move(v)});return {i,z};
}
R move_row(R x,int hold,int cost){
 Node& a=nodes[x.i];R &r=a.step[hold];
 if(r.i<0){
  Vec w(N,Inf);
  for(int i=0;i<n;i++){
    auto e=E[i]; w[i]=hold==2?a.a[P[e.c-n]]+e.z:hold?a.a[e.b]+e.y:min(a.a[e.a]+e.x,a.a[e.c]+e.z);
  }
  if(!hold)for(int j=0;j<m;j++)w[n+j]=a.a[P[j]];
  r=encode(move(w));
 }
 return {r.i,x.v+r.v-cost};
}
using Key=uint64_t;
constexpr int mask=(1<<20)-1;
struct Cached{ Key k;int val; } direct[mask+1];
int d0(int aId,int bId){ R x{aId,0},y{bId,0};

 if(x.i==y.i)return 0;
 Key k=Key(x.i)<<32|y.i;
 auto &cache=direct[(x.i*367151ull+y.i*75167ull)&mask];
 if(cache.k!=k){
  const auto&a=nodes[x.i].a,&b=nodes[y.i].a;
  int mx=0;
  for(int i=0;i<N;i++)mx=max(mx,b[i]-a[i]);
  cache={k,mx};
 }
 return cache.val;
}
constexpr int K=24;
int probe[K];
using L=vector<R>;
struct Fam{
 L a,b;
 R next[3]={{-1,0},{-1,0},{-1,0}};
};
struct Pool{
 deque<Fam> q;
 unordered_multimap<Key,int> table;
 int level;
 Pool(int l):level(l){}
 R make(L a,L b={}){
  int z=-Inf;
  if(level==2)z=Inf;
  for(auto x:a)z=level==2?min(z,x.v):max(z,x.v);
  Key hash=0;
  for(auto V:{&a,&b}){
    sort(V->begin(),V->end());hash=hash*1003+V->size();
    for(auto &x:*V){
      x.v-=z;hash=hash*1000003+x.i;hash=hash*1000003+x.v;
    }
  }
  auto rr=table.equal_range(hash);
  for(auto k=rr.first;k!=rr.second;k++){
   auto &r=q[k->second];
   if(r.a==a&&r.b==b)return {k->second,z};
  }
  int j=q.size();
  if(j>=2000000)throw overflow_error("too large");
  table.emplace(hash,j);q.push_back({move(a),move(b)});return {j,z};
 }
};
Pool q1(1),q2(2),q3(3);
struct DC{
 Cached *data;
 DC(){data=new Cached[mask+1]();}
 template<class F>int get(int i,int j,F f){
   if(i==j)return 0;
   Key k=(Key(i)<<32)|j;
   auto &x=data[(i*367151ull+j*75167ull)&mask];if(x.k==k)return x.val;
   int r=f(i,j);x={k,r};return r;
 }
}c1,c2;
template<bool Max,class Func>int distanceList(const L& a,const L& b,Func dist){
 int res=Max?0:-Inf;
 for(R u:(Max?b:a)){
   int val=Inf;
   for(R v:(Max?a:b)){
     int w=Max?u.v-v.v:v.v-u.v;
     if(w>=val)continue;
     int z=(Max?dist(v.i,u.i):dist(u.i,v.i));
     val=min(val,w+z);if(val<=res)break;
   }
   res=max(res,val);
 }
 return res;
}
int d1(int i,int j){
 return c1.get(i,j,[](int a,int b){return distanceList<true>(q1.q[a].a,q1.q[b].a,d0);});
}
int d2(int i,int j){
 return c2.get(i,j,[](int a,int b){
   auto &u=q2.q[a],&v=q2.q[b];
   return max(distanceList<false>(u.a,v.a,d1),distanceList<false>(u.b,v.b,d1));
 });
}
template<bool Max,class Func>void insert(L&v,R x,Func dist){
 for(auto y:v){
  if(Max?(y.v>=x.v && y.v-x.v>=dist(y.i,x.i)):(x.v>=y.v&&x.v-y.v>=dist(x.i,y.i)))return;
 }
 v.erase(remove_if(v.begin(),v.end(),[&](R y){
   return Max?(x.v>=y.v && x.v-y.v>=dist(x.i,y.i)):(y.v>=x.v&&y.v-x.v>=dist(y.i,x.i));}),v.end());
 v.push_back(x);
}
R step1(R x,int u){
 Fam& f=q1.q[x.i];R &r=f.next[u];
 if(r.i<0){
  L a;
  for(R y:f.a){
    insert<true>(a,u==2?move_row(move_row(y,0,0),0,0):move_row(y,0,0),d0);
    if(u)insert<true>(a,move_row(y,u,0),d0);
  }
  r=q1.make(move(a)); r.v-=p*u;
 }
 return {r.i,r.v+x.v};
}
R step2(R x,int u){
 Fam& f=q2.q[x.i];R &r=f.next[u];
 if(r.i<0){
  L a;
  for(R y:f.a)insert<false>(a,step1(y,u),d1);
  if(!u)for(R y:f.b)insert<false>(a,step1(y,2),d1);
  r=q2.make(move(a),u?L{}:f.a);
 }
 return {r.i,r.v+x.v};
}
R step3(R x,int u){
 Fam& f=q3.q[x.i];R &r=f.next[u];
 if(r.i<0){
  L a;
  for(R y:f.a)for(int hold=0;hold<=u;hold++)insert<true>(a,step2(y,hold),d2);
  r=q3.make(move(a));
 }
 return {r.i,r.v+x.v};
}
R seed;
void init(){
 cin>>n>>m;N=n+m;
 E.resize(n);P.resize(m);
 for(auto &e:E){cin>>e.a>>e.x>>e.b>>e.y>>e.c>>e.z;e.x*=t;e.y*=t;e.z*=t;}
 for(int &j:P)cin>>j;
 Vec v(N);fill(v.begin()+n,v.end(),Inf);seed=q3.make({q2.make({q1.make({encode(v)})})});
}
string status(){
 return to_string(nodes.size())+" "+to_string(q1.q.size())+" "+to_string(q2.q.size())+" "+to_string(q3.q.size());
}
#ifndef MAIN
int main(int argc,char**argv){
 t=stoi(argv[1]);p=stoi(argv[2]);init();
 string s;
 while(cin>>s){
  reverse(s.begin(),s.end());R a=seed; map<int,pair<int,int>> seen;
  for(int k=0;k<=60;k++){
   if(seen.count(a.i)||k==60){
    auto [z,y]=seen[a.i];reverse(s.begin(),s.end());
    cout<<s<<" "<<z<<" "<<k-z<<" "<<a.v-y<<" "<<q3.q[a.i].a.size()<<" "<<status()<<endl;break;
   }
   seen[a.i]={k,a.v};
   for(char b:s){a=step3(a,b-48);if(q3.q[a.i].a.size()>10000){cerr<<"huge "<<s<<" "<<k<<" "<<status()<<endl;return 2;}}
  }
 }
}
#endif
