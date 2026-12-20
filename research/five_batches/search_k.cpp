#define MAIN
#include "hi.hpp"
#include <cassert>
struct St{int a;R x;int count;int to=-1;int next[2]={-1,-1};};
int main(int argc,char**argv){
  t=atoi(argv[1]);p=atoi(argv[2]);int e=atoi(argv[3]);int cap=atoi(argv[4]);int maxlen=atoi(argv[5]);
  init();int n;cin>>n;vector<array<int,2>> graph(n);for(auto &a:graph)cin>>a[0]>>a[1];
  // try to ensure 33*K >= (119*t-33*p)u-11*t H + e H
  vector<vector<int>> act(n);vector<St>q;
  auto ins=[&](int a,R x,int dep){
    auto &l=act[a];
    auto ge=[&](R y,R z){
     if(y.v<z.v)return false;
     auto &u=q3.q[y.i].a,&v=q3.q[z.i].a;
     for(auto t:v){
      bool ok=false;
      for(auto w:u)if(w.v+(y.v-z.v)/33>=t.v&&w.v+(y.v-z.v)/33-t.v>=d2(w.i,t.i)){ok=true;break;}
      if(!ok)return false;
     }return true;
    };
    for(int j:l)if(ge(x,q[j].x))return j;
    int m=0;
    for(int j:l)if(ge(q[j].x,x))q[j].to=q.size();else l[m++]=j;
    l.resize(m);l.push_back(q.size());q.push_back({a,x,dep});return int(q.size())-1;
  };
  for(int i=0;i<n;i++)ins(i,seed,0);
  int last=-1,lo=0;
  for(int i=0;i<q.size();i++){
    auto [a,x,dep,to,nn]=q[i];if(to>=0)continue;
    if(dep>last){
      int m=0,mx=0;for(auto &u:act){m+=u.size();mx=max(mx,int(u.size()));}
      cout<<dep<<" processed "<<i<<" new "<<q.size()-i<<" active "<<m<<" max "<<mx<<" lo "<<lo<<" status "<<status()<<endl;
      if(dep>maxlen)return 2;
      last=dep;
    }
    for(int b=0;b<2;b++)if(graph[a][b]>=0){
      R r=step3({x.i,0},b);
      auto v=q3.q[r.i].a;
      if((int)v.size()>cap){
       stable_sort(v.begin(),v.end(),[](R x,R y){return x.v>y.v;});
       v.resize(cap);r.i=q3.make(v).i;
      }
      r.v=33*r.v+x.v+11*t-b*(119*t-33*p)-e;
      lo=min(lo,r.v);
      q[i].next[b]=ins(graph[a][b],r,dep+1);
    }
  }
  cout<<"PASS "<<q.size()<<" "<<lo<<endl;

  auto dest=[&](int j){while(q.at(j).to>=0)j=q[j].to;return j;};
  Vec ids(q.size(),-1),S;
  auto use=[&](int j){j=dest(j);if(ids[j]<0){ids[j]=S.size();S.push_back(j);}return ids[j];};
  for(int i=0;i<n;i++)use(i);
  for(int k=0;k<S.size();k++)for(int j:q[S[k]].next)if(j>=0)use(j);
  ofstream out(argv[6]);
  auto list=[&](L l){out<<l.size();for(R x:l)out<<" "<<x.i<<" "<<x.v;out<<" ";};
  out<<nodes.size()<<" "<<q1.q.size()<<" "<<q2.q.size()<<" "<<S.size()<<"\n";
  for(auto &r:nodes){for(int x:r.a)out<<x<<" ";out<<"\n";}
  for(auto &r:q1.q){list(r.a);out<<"\n";}
  for(auto &r:q2.q){list(r.a);list(r.b);out<<"\n";}
  auto items=[&](R x){L l=q3.q[x.i].a;for(R &z:l)z.v=33*z.v+x.v;return l;};
  for(int k:S){
    auto &a=q[k];out<<a.a<<" ";list(items(a.x));
    for(int j:a.next)out<<(j<0?-1:use(j))<<" ";out<<"\n";
  }
  auto emit=[&](R src,R dst,int u){
    L a=items(src),b=items(dst);
    for(R y:b){
      bool ok=false;
      for(int j=0;j<a.size()&&!ok;j++)for(int l=0;l<=max(u,0);l++){
         R z=u<0?R{a[j].i,0}:step2({a[j].i,0},l);
         int v=a[j].v+33*z.v-y.v+(u<0?0:11*t-u*(119*t-33*p)-e);
         if(v>=0&&33*d2(z.i,y.i)<=v){out<<2*j+l<<" ";ok=true;break;}
      }
      assert(ok);
    }
    out<<"\n";
  };
  for(int i=0;i<n;i++)emit(seed,q[dest(i)].x,-1);
  for(int k:S)for(int u=0;u<2;u++)if(q[k].next[u]>=0)emit(q[k].x,q[dest(q[k].next[u])].x,u);
  assert(out);cerr<<"Live "<<S.size()<<endl;
}
