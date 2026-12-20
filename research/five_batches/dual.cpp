#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
using namespace std;
struct edge{int dst,w;};
struct st{int p[5],v[5];};
edge x[5][2000][2];
int hist[40][40][40];
int low[40][40],mn=30;
void visit(int n,int a,st f,int target,int N){
 if(n>=target){
  int w=f.v[0],u=f.v[1],k=f.v[2],l=f.v[3],b0=n-f.v[4];
  int p=100000,j=0;
  for(int b=0;b<=b0;b++){
   int R=max({w,(u+b+3)/4,(k+b+2)/3,(l+b+1)/2});
   if(70*a+63*b>2*n+162*R)hist[n][a][b]++;
   low[n][a]=max(low[n][a],2*(a+b)-5*R);
  }
 }
 if(n==N)return;
 for(int k=0;k<2;k++){
  st q=f;
  for(int i=0;i<5;i++){
    auto e=x[i][f.p[i]][k];
    q.p[i]=e.dst;q.v[i]+=e.w;
  }
  visit(n+1,a+k,q,target,N);
 }
}
int main(int argc,char**argv){
 for(int i=0;i<5;i++){int count;cin>>count;for(int j=0;j<count;j++)for(auto &e:x[i][j])cin>>e.dst>>e.w;}
 assert(cin);
 int n=atoi(argv[1]);visit(0,0,st{},1,n);
 for(int k=1;k<=n;k++)for(int a=0;a<=k;a++)for(int b=0;b<=k;b++)if(hist[k][a][b])cout<<k<<" "<<a<<" "<<b<<" "<<(164*k-70*a-63*b)/162+1<<" "<<hist[k][a][b]<<endl;
}
