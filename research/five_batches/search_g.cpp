#include <bits/stdc++.h>
#include <cassert>
using namespace std;
// Proof search only. All proposed edge witnesses are checked separately.
constexpr int Inf=1000000;
using Vec=vector<int>;
struct Edge { int a,x,b,y,c,z; };
int n,m,N,t,p,h,B,d;
vector<int>P;
vector<Edge>E;
int ex[2000][2][2];
struct R {int i,v;};
struct Node{
 Vec a;
 R step[2]={{-1,0},{-1,0}};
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
    auto e=E[i]; w[i]=hold?a.a[e.b]+e.y:min(a.a[e.a]+e.x,a.a[e.c]+e.z);
  }
  if(!hold)for(int j=0;j<m;j++)w[n+j]=a.a[P[j]];
  r=encode(move(w));
 }
 return {r.i,x.v+r.v-cost};
}
using Key=uint64_t;
constexpr int mask=(1<<20)-1;
struct Cached{ Key k;int val; } direct[mask+1];
bool ge(R x,R y){
 if(x.v<y.v)return false;
 if(x.i==y.i)return true;
 Key k=Key(x.i)<<32|y.i;
 auto &cache=direct[(x.i*367151ull+y.i*75167ull)&mask];
 if(cache.k!=k){
  const auto&a=nodes[x.i].a,&b=nodes[y.i].a;
  int mx=0;
  for(int i=0;i<N;i++)mx=max(mx,b[i]-a[i]);
  cache={k,mx};
 }
 return cache.val<=x.v-y.v;
}
constexpr int K=24;
int probe[K];
struct Fam {
 vector<R> v;
 int state=0,depth=0,target[2]={-1,-1},to=-1;
 array<int,K> hi;
 void add(R x){
  for(auto w:v)if(ge(w,x))return;
  v.erase(remove_if(v.begin(),v.end(),[&](R w){return ge(x,w);}),v.end());v.push_back(x);
 }
 void init(){
  hi.fill(-Inf);
  for(auto x:v){
    auto &a=nodes[x.i].a;
    for(int i=0;i<K;i++)hi[i]=max(hi[i],min(a[probe[i]]+x.v,Inf/2));
  }
  sort(v.begin(),v.end(),[](R x,R y){return x.v==y.v ? x.i<y.i : x.v>y.v;});
  if(hi[0]<0){cerr<<"negative value "<<hi[0]<<" depth "<<depth<<endl;exit(2);}
 }
 bool covers(const Fam&b)const{
  bool delta=((hi[0]-b.hi[0])%t==0);
  if(delta && hi[0]==b.hi[0]){
    if(v.size()!=b.v.size())return false;
    for(int i=0;i<v.size();i++) if(v[i].v!=b.v[i].v||v[i].i!=b.v[i].i)return false;
    return true;
  }
  if(hi[0]<b.hi[0]||hi[2]<b.hi[2])return false;int z=0;for(int j=0;j<K;j++)z|=int(hi[j]<b.hi[j]);if(z)return false;
  for(auto &y:b.v){
   bool ok=false;
   for(auto &x:v)if(ge({x.i,x.v-int(delta)},y)){ok=true;break;}
   if(!ok)return false;
  }
  return true;
 }
 int cost(int u)const{return h+p*u-B*(ex[state][u][1]-2*u);}
 Fam step(int u)const{
   Fam r;r.state=ex[state][u][0];r.depth=depth+1;
   for(auto x:v)for(int hold=0;hold<=u;hold++)r.add(move_row(x,hold,cost(u)));
   r.init();return r;
 }
};
deque<Fam> q;
int dest(int i){while(q.at(i).to>=0)i=q[i].to;return i;}
int main(int argc,char **argv){
 if(argc!=6)return 1;
 cin>>n>>m;N=n+m;t=stoi(argv[1]);p=stoi(argv[2]);h=stoi(argv[3]);B=stoi(argv[4]);
 E.resize(n);P.resize(m);
 for(auto &e:E){cin>>e.a>>e.x>>e.b>>e.y>>e.c>>e.z;e.x*=t;e.y*=t;e.z*=t;}
 for(int &j:P)cin>>j;
 cin>>d;assert(d<2000);for(int i=0;i<d;i++)for(auto &j:ex[i])cin>>j[0]>>j[1];assert(cin);
 for(int i=0;i<K;i++)probe[i]=i==0?0:i==1?n:i*137%N;
 Vec v(N);fill(v.begin()+n,v.end(),Inf);Fam seed;seed.add(encode(v));seed.init();q.push_back(seed);
 vector<vector<int>> act(d);act[0].push_back(0);
 for(int i=0;i<q.size();i++){
  auto &a=q[i];if(a.to>=0)continue; if(i%5000==0)cerr<<i<<" "<<q.size()<<" "<<act[0].size()<<" "<<a.depth<<endl;
  for(int u=0;u<2;u++){
   Fam f=a.step(u);
   auto &L=act[f.state];
   for(int j:L)if(f.covers(q[j])){a.target[u]=j;break;}
   if(a.target[u]>=0)continue;
   int k=q.size();a.target[u]=k;
   int cnt=0;for(auto it=L.begin();it!=L.end();++it)if(q[*it].covers(f)){
      q[*it].to=k;
   }else L[cnt++]=*it;L.resize(cnt);
   L.push_back(k);q.push_back(move(f));
  }
 }
 vector<int> idx(q.size(),-1),I,J,g(nodes.size(),-1);
 auto add=[&](int i){i=dest(i);if(idx[i]<0){idx[i]=I.size();I.push_back(i);}return idx[i];};
 add(0);
 for(int i=0;i<I.size();i++){
  auto &f=q[I[i]];for(auto x:f.v)if(g[x.i]<0){g[x.i]=J.size();J.push_back(x.i);}
  for(int u:f.target)add(u);
 }
 ofstream out(argv[5]);
 out<<t<<" "<<p<<" "<<h<<" "<<B<<" "<<I.size()<<" "<<J.size()<<" "<<N<<"\n";
 for(int j:J){for(auto x:nodes[j].a)out<<x<<" ";out<<"\n";}
 int edges=0,terms=0;
 for(int i:I){
   auto&f=q[i];out<<f.state<<" "<<f.v.size();
   for(auto x:f.v){out<<" "<<g[x.i]<<" "<<x.v;terms++;}
   for(int u=0;u<2;u++){
    int z=dest(f.target[u]);out<<" "<<idx[z];
    for(auto y:q[z].v){
     int j=0;
     while(j<(u+1)*f.v.size()&&!ge(move_row(f.v[j/(u+1)],j%(u+1),f.cost(u)),y))++j;
     assert(j<(u+1)*f.v.size());out<<" "<<j;edges++;
    }
   }
   out<<"\n";
 }
 assert(out);cout<<"generated "<<q.size()<<", reachable "<<I.size()<<", rows "<<terms<<", distinct "<<J.size()<<", checks "<<edges<<endl;
}
