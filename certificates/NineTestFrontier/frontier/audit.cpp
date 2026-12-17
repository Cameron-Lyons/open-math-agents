#include <algorithm>
#include <string>
#include <iostream>
#include <map>
#include <vector>
#include <cassert>
#include <ctime>
using namespace std;
using V=vector<int>;
V F[]={{1},{2},{4,3},{8,7,5,4},{16,15,12,10,9,7},
{32,31,27,24,22,19,17,15,14,12,11},
{64,63,58,54,50,46,42,38,36,33,31,29,27,25,24,22,21,20,19},
{128,127,121,116,109,104,97,91,87,82,77,73,69,66,63,60,58,55,53,51,49,47,45,43,41,40,38,37,36,35,34,33},
{256,255,248,242,231,225,214,206,198,189,182,174,168,161,155,150,144,139,135,130,126,122,118,115,111,108,105,102,100,97,94,92,89,87,85,83,81,79,77,76,74,72,71,69,68,66,65,64,62,61,60,59,58,57,56}};
V B[10],C[9][70000],cap[10];
map<V,bool>M[10];
int area(int t){return t/256*(t%256);}
int code(int a,int b){if(a<b)swap(a,b);return b?a*256+b:0;}
bool pass(int,V);
struct Act{int a,b,c,d;V w;};
map<int,vector<Act>> A[10];
V score(int h,int a,int b,int c,int d){
 V w;
 for(int i:{a,b})for(int t:C[h][i])w.push_back(t);
 for(int j=0;j<int(cap[h].size());j++)
  w.push_back(C[h][c][j]+C[h][d][j]);
 if(h>=3&&h<=6)for(int j=1;j<int(cap[h].size());j+=2)
  w.push_back(C[h][a][j]+C[h][b][j]+C[h][c][j+1]+C[h][d][j+1]);
 return w;
}
vector<Act>& acts(int k,int r){
 auto &v=A[k][r];
 if(!v.empty())return v;
 int h=k-1,u=r/256,t=r%256;
 for(int p=0;p<=u;p++)for(int q=0;q<=t;q++){
  int a=code(p,q),b=code(u-p,t-q),c=code(p,t-q),d=code(u-p,q);
  if(C[h][a].empty()||C[h][b].empty()||C[h][c].empty()||C[h][d].empty())continue;
  if(area(c)+area(d)>cap[h][0]||(k<=6&&!pass(h,{c,d})))continue;
  v.push_back({a,b,c,d,score(h,a,b,c,d)});
 }
 return v;
}
long long visits[10],n[10];
bool pass(int k,V s){
 int vol=0;
 for(int t:s)vol+=area(t);
 if(vol>cap[k][0])return false;
 sort(s.begin(),s.end());
 s.erase(s.begin(),upper_bound(s.begin(),s.end(),257));
 if(s.size()<=1)return true;
 auto &cache=M[k];if(cache.count(s))return cache.at(s);
 ++n[k];
 V S=s;
 sort(S.begin(),S.end(),[](int x,int y){return area(x)>area(y);});
 int l=S.size(),h=k-1;
 V U;
 for(int t=0;t<3;t++)U.insert(U.end(),cap[h].begin(),cap[h].end());
 if(k>=4&&k<=7)U.insert(U.end(),cap[k].begin()+1,cap[k].end());
 int D=U.size();
 vector<vector<Act*>> L(l);
 vector<V> room(l+1,U),sum(l+1,V(D));
 for(int i=l-1;i>=0;i--){
  V low(D,100000000);
  for(auto &a:acts(k,S[i])){
   if(!i&&a.a>a.b)continue;
   L[i].push_back(&a);
   for(int j=0;j<D;j++)low[j]=min(low[j],a.w[j]);
  }
  for(int j=0;j<D;j++){
   room[i][j]=room[i+1][j]-low[j];
   if(room[i][j]<0)return (cache[s]=false);
  }
 }
 int best=0;
 for(int j=0;j<D;j++)if(U[j]&&(long long)room[0][j]*U[best]<(long long)room[0][best]*U[j])best=j;
 for(int i=0;i<l;i++){
  auto &z=L[i];
  z.erase(remove_if(z.begin(),z.end(),[&](Act *x){
   for(int j=0;j<D;j++)if(x->w[j]>room[0][j]+room[i+1][j]-room[i][j])return true;
   return false;
  }),z.end());
  sort(z.begin(),z.end(),[&](Act*x,Act*y){return x->w[best]<y->w[best];});
 }
 V x(l),y(l),z(2*l);
 auto test=[&](auto&& self,int i)->bool{
  if(i==l){
   ++visits[k];
   if(k==8)return pass(h,z);
   return pass(h,x)&&pass(h,y)&&(k==7||pass(h,z));
  }
  auto &f=sum[i],&g=sum[i+1],&r=room[i+1];
  for(auto a:L[i]){
   if(f[best]+a->w[best]>r[best])break;
   int j=0;
   for(;j<D;j++)if((g[j]=f[j]+a->w[j])>r[j])break;
   if(j<D)continue;
   x[i]=a->a;y[i]=a->b;z[2*i]=a->c;z[2*i+1]=a->d;
   if(self(self,i+1))return true;
  }
  return false;
 };
 return (cache[s]=test(test,0));
}
int cnt=0;
void base(V&s,int m,int i){
 if(!pass(3,s))return;
 ++cnt;
 for(int j=1;j<=64;j++){
  int x=m*C[3][257][j];
  for(int r:s)x+=C[3][r][j];
  cap[3][j]=max(cap[3][j],x);
 }
 for(int t=i;t<int(B[3].size());t++){
  int r=B[3][t];if(area(r)>m)continue;
  s.push_back(r);base(s,m-area(r),t);s.pop_back();
 }
}
int main(){
 int vol=1;
 for(int k=0;k<=8;k++){
  cap[k]={vol};vol*=3;
  C[k][0]={0};
  for(int b=1;b<=int(F[k].size());b++)for(int a=b;a<=F[k][b-1];a++){
   int r=code(a,b);C[k][r]={a*b};B[k].push_back(r);
  }
  sort(B[k].begin(),B[k].end());
 }
 string alphabet="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_";
 for(int i=0;i<64;i++){
  string line;cin>>line;
  assert(line.size()==36);
  int q=0;
  for(int r:B[3]){
   int a=alphabet.find(line[q++]),b=alphabet.find(line[q++]);
   assert(a>=0&&b>=0);
   C[3][r].push_back(a*64+b);
  }
 }
 cap[3].resize(65);C[3][0].resize(65);
 V tmp;base(tmp,27,1);
 assert(cnt==5616);
 cout<<"Leaves "<<cnt<<endl;
 for(int k=4;k<=7;k++){
  auto &H=cap[k-1];
  for(int j=1;j<int(H.size());j+=2)cap[k].push_back(2*H[j]+H[j+1]);
  C[k][0].resize(cap[k].size());
  for(int r:B[k]){
   auto &p=C[k][r];
   p.resize(cap[k].size(),100000000);
   for(auto &a:acts(k,r))
    for(int j=1;j<int(p.size());j++)p[j]=min(p[j],a.w[3*H.size()+j-1]);
   for(int x:p)assert(x<100000000);
  }
 }
 int a=113,b=80;
 int n0=0,m0=0;
 for(int i=0;i<=a;i++)for(int j=0;j<=b;j++){
  int x=code(i,j),y=code(a-i,b-j),z=code(i,b-j),w=code(a-i,j);
  if(C[8][x].empty()||C[8][y].empty()||C[8][z].empty()||C[8][w].empty())continue;
  if(area(z)+area(w)>6561)continue;
  ++n0;
  if(pass(8,{z,w})){cout<<"Survives "<<i<<" "<<j<<endl;m0++;}
 }
 cout<<"Ordered cuts "<<n0<<" remaining "<<m0<<endl;
 for(int k=8;k>=4;k--)cout<<k<<" "<<n[k]<<" "<<visits[k]<<endl;
 cout<<double(clock())/CLOCKS_PER_SEC<<endl;
 return m0!=0;
}
