// Integer checker for a negative bound in adaptive two-defective testing.
// Compile with an optimizing C++17 compiler. No external libraries.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <unordered_set>
#include <vector>
using namespace std;
using I = int64_t;
using State = vector<int>;
void require(bool p) { if (!p) throw runtime_error("check failed"); }
const int volume[]={1,3,9,27,81,243,729,2187,6561,19683};
// Karpelevitch, arXiv:2609.38489, Table C.1. Index by the smaller shore.
const State frontier[] = {
 {0,1}, {0,2}, {0,4,3}, {0,8,7,5,4},
 {0,16,15,12,10,9,7},
 {0,32,31,27,24,22,19,17,15,14,12,11},
 {0,64,63,58,54,50,46,42,38,36,33,31,29,27,25,24,22,21,20,19},
 {0,128,127,121,116,109,104,97,91,87,82,77,73,69,66,63,60,58,55,53,51,49,47,45,43,41,40,38,37,36,35,34,33},
 {0,256,255,248,242,231,225,214,206,198,189,182,174,168,161,155,150,
  144,139,135,130,126,122,118,115,111,108,105,102,100,97,94,92,89,
  87,85,83,81,79,77,76,74,72,71,69,68,66,65,64,62,61,60,59,58,57,56}
};
using Rect = pair<int,int>;
vector<Rect> box[9];
vector<int> mass[9];
int ix[9][257][257];
void init() {
 for(int k=0;k<=8;k++){
  box[k].emplace_back(0,0); mass[k].push_back(0);
  for(int a=1;a<=frontier[k][1];a++) {
   for(int b=1;b<=a && b<int(frontier[k].size());b++){
    if(a>frontier[k][b])continue;
    ix[k][a][b]=ix[k][b][a]=int(box[k].size());
    box[k].emplace_back(a,b); mass[k].push_back(a*b);
   }
  }
  require(mass[k][1]==1);
 }
}
// p and q are the two pure children. u and v are disjoint parts of
// the mixed child. All indices refer to rectangles one level below.
struct Cut {int p,q,u,v;};
vector<Cut> cuts(int k, int a, int b) {
 set<array<int,4>> v;
 int h=k-1;
 require(1<=k&&k<=9&&a<=512&&b<=256);
 for(int i=max(0,a-256);i<=min(a,256);i++)for(int j=0;j<=b;j++){
  int p=ix[h][i][j],q=ix[h][a-i][b-j];
  int x=ix[h][i][b-j],y=ix[h][a-i][j];
  int m=mass[h][x]+mass[h][y];
  if(m>volume[h]||mass[h][p]+mass[h][q]+m!=a*b)continue;
  // Complementing a cut exchanges the pure children. Both assignments
  // will be tried when the components are assembled.
  v.insert({min(p,q),max(p,q),min(x,y),max(x,y)});
 }
 vector<Cut> out;
 for(auto el:v)out.push_back({el[0],el[1],el[2],el[3]});
 return out;
}
vector<vector<Cut>> options[8];
void initOptions(){
 for(int k=1;k<=7;k++){
  options[k].push_back({});
  for(size_t i=1;i<box[k].size();i++){
   auto [a,b]=box[k][i];
   options[k].push_back(cuts(k,a,b)); require(!options[k].back().empty());
  }
 }
}
// Dropping unit components is always a relaxation after checking volume.
// We use sorted multisets of rectangle indices as keys.
State reduced(State s){
 sort(s.begin(),s.end(),greater<int>());
 while(!s.empty()&&s.back()<=1)s.pop_back();
 return s;
}
map<State,bool> smallMemo[6];
bool small(int k,State s){
 int total=0;
 for(int a:s)total+=mass[k][a];
 if(total>volume[k])return false;
 s=reduced(s);
 if(s.size()<=1)return true;
 auto &seen=smallMemo[k];
 auto it=seen.find(s); if(it!=seen.end())return it->second;
 array<State,3> child;
 int room=volume[k-1];
 auto visit=[&](auto &&self,int t,int a,int b,int c)->bool{
  if(a<0||b<0||c<0)return false;
  if(t==int(s.size())){
   for(auto &x:child)if(!small(k-1,x))return false;
   return true;
  }
  for(auto z:options[k][s[t]]){
   for(int flip=0;flip<=int(t>0&&z.p!=z.q);flip++){
    if(flip)swap(z.p,z.q);
    child[0].push_back(z.p); child[1].push_back(z.q);
    child[2].push_back(z.u); child[2].push_back(z.v);
    const auto &m=mass[k-1];
    if(self(self,t+1,a-m[z.p],b-m[z.q],c-m[z.u]-m[z.v]))return true;
    child[0].pop_back(); child[1].pop_back();
    child[2].pop_back(); child[2].pop_back();
   }
  }
  return false;
 };
 bool answer=visit(visit,0,room,room,room);
 seen.emplace(s,answer);return answer;
}
vector<State> leaves;
void base(State &v,int i,int room) {
 if(!small(3,v))return;
 State s=v;
 s.insert(s.end(),room,1);
 leaves.push_back(s);
 for(int j=i;j<int(box[3].size());j++)if(mass[3][j]<=room){
   v.push_back(j);base(v,j,room-mass[3][j]);v.pop_back();
 }
}
// Each price object is one inequality. A feasible multiset has total
// cost at most cap. All costs and arithmetic here are integers.
struct Price { vector<I> cost; I cap; };
vector<Price> prices[8];
void readWeights(istream &in){
 State tmp; if(leaves.empty())base(tmp,2,27);
 require(leaves.size()==5616&&box[3].size()==19);
 int n=0;in>>n;require(1<=n&&n<=1024);
 for(int j=0;j<16*n;j++){
   Price p; p.cost.resize(19);
   for(int i=1;i<=18;i++){
    I x=-1;in>>x;require(0<=x&&x<=100000000);
    p.cost[i]=x;
   }
   p.cap=0;
   for(auto &s:leaves){I w=0;for(int i:s)w+=p.cost[i];p.cap=max(p.cap,w);}
   prices[3].push_back(p);
 }
 string tail; require(!(in>>tail));
}
void propagate() {
 for(int k=4;k<=7;k++){
  // It is safe to discard a cut whose mixed pieces alone fail.
  if(k<=6)for(auto &z:options[k]){
   z.erase(remove_if(z.begin(),z.end(),[&](Cut x){return !small(k-1,{x.u,x.v});}),z.end());
  }
  const auto &prev=prices[k-1];
  for(size_t i=0;i<prev.size();i+=2){
   const auto &p=prev[i],&m=prev[i+1];
   Price r; r.cap=2*p.cap+m.cap;r.cost.push_back(0);
   for(size_t a=1;a<box[k].size();a++){
    I best=numeric_limits<I>::max();
    for(auto z:options[k][a]){
     I w=p.cost[z.p]+p.cost[z.q]+m.cost[z.u]+m.cost[z.v];
     best=min(best,w);
    }
    require(best!=numeric_limits<I>::max());
    r.cost.push_back(best);
   }
   prices[k].push_back(r);
  }
 }
}

// Round prices down to a common unit for use as necessary conditions.
// f(x)=floor(UNIT*x/cap) gives sum f(x) <= UNIT on feasible children.
constexpr int UNIT=1000000;
int scale(I x,I cap){
 if(!cap){require(!x);return 0;}
 return int(min<I>(UNIT,x*UNIT/cap));
}
vector<State> table[8];
void makeTable(){
 for(int k=4;k<=7;k++){
  set<State> rows;
  State v;
  for(int a:mass[k])v.push_back(scale(a,volume[k]));
  rows.insert(v);
  for(auto &p:prices[k]){
   v.clear();
   for(I x:p.cost)v.push_back(scale(x,p.cap));
   rows.insert(v);
  }
  table[k].resize(mass[k].size());
  for(auto &row:rows)for(size_t j=0;j<row.size();j++)table[k][j].push_back(row[j]);
 }
}
struct Choice {Cut z; State w;};
struct List {vector<Choice> actions; State low;};
map<int,List> all[9];
const List &get(int k,int r) {
 auto [it,fresh]=all[k].emplace(r,List{});
 List &out=it->second;
 if(!fresh)return out;
 const auto &T=table[k-1];
 int D=int(T[0].size());
 int E=k<=7?int(prices[k].size()):0;
 // Fewer inequalities suffice for pruning when all children are checked.
 if(k<=6)E=min(E,12);
 out.low.assign(2*D+E,2*UNIT);
 auto add=[&](Cut z){
  State w(2*D+E);
  for(int d=0;d<D;d++){
   w[d]=T[z.u][d]+T[z.v][d];
   if(w[d]>UNIT)return;
   w[D+d]=(T[z.p][d]+T[z.q][d])/2;
  }
  // The last E bounds apply different price functions to the two
  // pure children and the mixed child, respectively.
  for(int e=0;e<E;e++){
   auto &p=prices[k-1][2*e].cost,&m=prices[k-1][2*e+1].cost;
   w[2*D+e]=scale(p[z.p]+p[z.q]+m[z.u]+m[z.v],prices[k][e].cap);
  }
  for(size_t d=0;d<w.size();d++)out.low[d]=min(out.low[d],w[d]);
  out.actions.push_back({z,std::move(w)});
 };
 if(k==8){
  auto [a,b]=box[k][r];
  for(Cut z:cuts(k,a,b))add(z);
 }else for(Cut z:options[k][r])add(z);
 return out;
}
struct Counts {
 I states=0,steps=0,complete=0,orientations=0,passed=0;
} stats[10];
map<State,bool> memo[9];
bool possible(int k,State s);
set<State> pending;
// A bounded memo table for the most frequent multiset lookups. Every entry
// stores the entire key, budget and result. A hash collision can at most
// trigger eviction and a repeated calculation. Larger keys use the map.
using U=uint64_t;
struct ExactCache {
 vector<U> slots;
 size_t mask=0;
 void init(){
   require(box[4].size()<=60&&box[5].size()<=180&&box[6].size()<=540);
   slots.assign(1u<<25,0);mask=slots.size()-1;
 }
 U encode(int k,const State&v)const{
    if(k>6||v.size()>size_t(k==4?10:k==5?8:6))return 0;
    U z=0,radix=k==4?60:k==5?180:540;
    // Entries are positive. The length is implicit in this radix.
    for(int u:v)z=z*radix+u;
    require(z>0&&z<(U(1)<<61));
    return (z<<3)|U((k-4)*2);
 }
 size_t slot(U z)const{
    z^=z>>30;z*=0xbf58476d1ce4e5b9ull;z^=z>>27;z*=0x94d049bb133111ebull;
    return size_t((z^(z>>31))&mask);
 }
 int read(U z)const{
    auto i=slot(z);
    for(int j=0;j<8;j++){
       U v=slots[(i+j)&mask];
       if((v&~U(1))==z)return int(v&1);
       if(!v)break;
    }
    return -1;
 }
 void put(U z,bool result){
    auto i=slot(z);
    for(int j=0;j<8;j++){
       U &v=slots[(i+j)&mask];
       if(!v||(v&~U(1))==z){v=z|U(result);return;}
    }
    slots[i]=z|U(result);
 }
} hot;
struct HashState{
 size_t operator()(const State&s)const noexcept{
    U h=s.size();for(int a:s)h=(h*U(0x9e3779b97f4a7c15))+a;
    return h^(h>>31);
 }
};
// A pending mixed list needs only one orientation with feasible pure children.
unordered_set<State,HashState> written;
// Transitions store the index of the sorted multiset after appending
// a rectangle. Zero means that it fails the three-test necessary test.
int trans[5700][19],largest[5700];
bool initialized=false;
void transitions(){
 map<State,int> pos;
 int n=0;
 for(auto v:leaves)require(pos.emplace(reduced(v),++n).second);
 require(pos.at({})==1);
 for(auto &[key,num]:pos){
  for(int r=0;r<=18;r++){
   auto v=key;v.push_back(r);v=reduced(v);
   auto it=pos.find(v);
   if(it!=pos.end()){
    trans[num][r]=it->second;
    largest[num]=max(largest[num],mass[3][r]);
   }
  }
 }
 initialized=true;
}
struct Four {
 State items;
 bool dfs(size_t i,int x,int y,int z,int a,int b,int c){
  if(i==items.size())return true;
  const auto &w=mass[3];
  for(auto s:options[4][items[i]]){
   if(w[s.u]+w[s.v]>c||w[s.u]>largest[z]||w[s.v]>largest[z])continue;
   int t=trans[trans[z][s.u]][s.v]; if(!t)continue;
   for(int f=0;f<=int(s.p!=s.q&&(x!=y||a!=b));f++){
    if(f)swap(s.p,s.q);
    if(w[s.p]>a||w[s.q]>b||w[s.p]>largest[x]||w[s.q]>largest[y])continue;
    int l=trans[x][s.p],r=trans[y][s.q];
    if(l&&r&&dfs(i+1,l,r,t,a-w[s.p],b-w[s.q],c-w[s.u]-w[s.v]))return true;
   }
  }
  return false;
 }
 bool accepts(const State &s){
  if(!initialized)transitions();
  items=s;
  sort(items.begin(),items.end(),[](int a,int b){return mass[4][a]>mass[4][b];});
  return dfs(0,1,1,1,27,27,27);
 }
};
// Test small children without a heap allocation on an exact cache hit.
unsigned char quick4[1<<24]{};
inline bool child(int k,const State &s){
  if(k>6||s.size()>10)return possible(k,s);
  int len=0,area=0;int buf[10];
  auto &m=mass[k];
  for(int a:s){
    area+=m[a];
    if(a>1){
       int j=len++;
       while(j>0&&a>buf[j-1]){buf[j]=buf[j-1];--j;}
       buf[j]=a;
    }
  }
  if(area>volume[k])return false;
  if(len<2)return true;
  if(k==4&&len<=4){
    int j=0;
    for(int i=0;i<len;i++)j=(j<<6)+buf[i];
    unsigned char &ans=quick4[j];
    if(!ans)ans=1+possible(4,s);
    return ans==2;
  }
  if(len>(k==4?10:k==5?8:6))return possible(k,s);
  U v=0,r=k==4?60:k==5?180:540;
  for(int j=0;j<len;j++)v=v*r+buf[j];
  int ans=hot.read((v<<3)|U((k-4)*2));
  if(ans>=0)return bool(ans);
  return possible(k,s);
}
// Necessary bound for lists ending in several stars. U_k(X,j) is the
// largest total length of j additional stars appendable to X (zeros allowed).
// For k=3 we use the finite transition table. For k=4 we enumerate the cuts
// of X and use the bound at k=3 on the three child lists. For a fixed cut,
// t stars are assigned to one pure answer, j-t to the other, and j to mixed.
// Each star length is counted once, as the sum of its two parts.
#include <unordered_map>
constexpr int NST=8;
using Limit=array<int,NST+1>;
Limit three[5700];
bool begun=false;
void seedLengths(){
 if(!initialized)transitions();
 int area[5700]={};
 int index=0;
 for(auto &v:leaves){
  ++index;
  for(int x:v)if(x>1)area[index]+=mass[3][x];
 }
 for(int t=1;t<=NST;t++)for(int i=1;i<=index;i++){
   int z=0;
   for(int a=0;a<=8;a++){
     int h=trans[i][ix[3][a][1]];
     if(h)z=max(z,a+three[h][t-1]);
   }
   three[i][t]=min(27-area[i],z);
 }
 begun=true;
}
struct ExtendFour {
 int *s,n;
 Limit top;
 void dfs(int j,int x,int y,int z,int a,int b,int c){
   if(j==n){
     top[0]=0;
     for(int r=1;r<=NST;r++){
       int u=0;
       for(int t=0;t<=r;t++)
         u=max(u,min(a,three[x][t])+min(b,three[y][r-t]));
       top[r]=max(top[r],u+min(c,three[z][r]));
     }
     return;
   }
   const auto &m=mass[3];
   for(auto h:options[4][s[j]]){
     int v=m[h.u]+m[h.v];if(v>c)continue;
     int f=trans[trans[z][h.u]][h.v];if(!f)continue;
     for(int flip=0;flip<=int(h.p!=h.q&&(x!=y||a!=b));flip++){
       if(flip)swap(h.p,h.q);
       if(m[h.p]>a||m[h.q]>b)continue;
       int l=trans[x][h.p],r=trans[y][h.q];
       if(l&&r)dfs(j+1,l,r,f,a-m[h.p],b-m[h.q],c-v);
     }
   }
 }
 Limit solve(int *v,int d){
    s=v;n=d;top.fill(-1);
    sort(s,s+n,[](int a,int b){return mass[4][a]>mass[4][b];});
    dfs(0,1,1,1,27,27,27);return top;
 }
};
unordered_map<U,Limit> fourCap;
Limit available(const State &s,int n){
  require(n>=0&&n<=10&&n<=int(s.size()));
  int v[10],j=0,r=81;
  for(int i=0;i<n;i++){
    int x=s[i];r-=mass[4][x];if(x>1)v[j++]=x;
  }
  Limit out;
  if(r<0){out.fill(-1);return out;}
  require(j<=10);
  sort(v,v+j);U u=0;for(int i=0;i<j;i++)u=60*u+v[i];
  auto [it,added]=fourCap.try_emplace(u);
  if(added)it->second=ExtendFour().solve(v,j);
  out=it->second;for(int &x:out)x=min(r,x);
  return out;
}
// In each order of pure answers, bound the sum of each prefix of the
// descending star lengths by the best possible assignment of that prefix.
struct AppendBound {
 int n=0,r=0,sum[NST+1]{};
 bool match(const Limit &x,const Limit &y,const Limit &z)const{
   for(int j=r;j>0;j--){
      int t=0;while(t<=j&&x[t]+y[j-t]+z[j]<sum[j])++t;
      if(t>j)return false;
   }
   return true;
 }
 bool flip(State &a,State &b,const Limit &z,int i=1)const{
    if(i>=n){
      auto x=available(a,n);if(x[0]<0)return false;
      auto y=available(b,n);if(y[0]<0)return false;
      return match(x,y,z);
    }
    if(flip(a,b,z,i+1))return true;
    if(a[i]==b[i])return false;
    swap(a[i],b[i]);bool ok=flip(a,b,z,i+1);swap(a[i],b[i]);return ok;
 }
 bool allowed(State&a,State&b,const State &h)const{
    if(!begun)seedLengths();
    auto z=available(h,2*n);
    return z[0]>=0&&flip(a,b,z);
 }
 void setup(State &s){
    for(int x:s)if(box[5][x].second==1)r++;
    n=int(s.size())-r;
    if(r<2||r>NST||n>2){n=-1;return;}
    stable_partition(s.begin(),s.end(),[](int x){return box[5][x].second>1;});
    for(int j=1;j<=r;j++)sum[j]=sum[j-1]+mass[5][s[n+j-1]];
 }
};

struct Search {
 AppendBound extra;
 int k,n,d;
 vector<vector<const Choice*>> act;
 vector<State> lower, partial;
 State pathA,pathB,mixed;
 int pivot=0;
 // Try both pure orientations of each cut, fixing the first up to global
 // complementation. A single pure price supplies early lower bounds.
 vector<int> same,chosen,must;
 int active;
 bool flips(int i,int left,int right){
  if(left<must[i]||right<must[i])return false;
  if(i==n)return orient(n);
  auto &T=table[k-1];
  int x=T[pathA[i]][active],y=T[pathB[i]][active];
  if(flips(i+1,left-x,right-y))return true;
  if(!i||pathA[i]==pathB[i])return false;
  swap(pathA[i],pathB[i]);
  bool found=flips(i+1,left-y,right-x);
  swap(pathA[i],pathB[i]);
  return found;
 }
 State mixedKey;
 bool flipSearch(){
  if(k==7){
    mixedKey=mixed;
    sort(mixedKey.begin(),mixedKey.end());
    mixedKey.erase(mixedKey.begin(),upper_bound(mixedKey.begin(),mixedKey.end(),0));
    if(written.count(mixedKey))return false;
  }
  if(n<4)return orient(0);
  auto &T=table[k-1];
  int bound=0,h=int(T[0].size());
  active=0;
  for(int j=0;j<h;j++){
   int p=partial[n][h+j];
   if(p>bound){bound=p;active=j;}
  }
  for(int i=n-1;i>=0;i--)
   must[i]=must[i+1]+min(T[pathA[i]][active],T[pathB[i]][active]);
  return flips(0,UNIT,UNIT);
 }
 bool orient(int i){
  if(i<n){
   if(orient(i+1))return true;
   if(i==0||pathA[i]==pathB[i])return false;
   swap(pathA[i],pathB[i]);
   bool ok=orient(i+1);
   swap(pathA[i],pathB[i]);
   return ok;
  }
  ++stats[k].orientations;
  if(k<=6){
    // At five and six tests the complete recursive check on the two
    // pure lists suffices. Their price bounds are optional pruning.
    if(!child(k-1,pathA)||!child(k-1,pathB))return false;
    ++stats[k].passed;
    return true;
  }
  const auto &T=table[k-1];
  for(size_t j=0;j<T[0].size();j++){
   int a=0,b=0;
   for(int t=0;t<n;t++){a+=T[pathA[t]][j];b+=T[pathB[t]][j];}
   if(a>UNIT||b>UNIT)return false;
  }
  ++stats[k].passed;
  // For the first stage, a solvable root would give either a trivial
  // survivor or some solvable six-test state in pending. Only recurse on
  // the mixed child at eight. At seven, when both pure children pass,
  // record the mixed child and continue enumerating.
  if(k==8)return true;
  if(!child(k-1,pathA)||!child(k-1,pathB))return false;
  if(k==7){
   const State &key=mixedKey;
   if(written.insert(key).second){
      require(pending.insert(key).second);
   }
   return true;
  }
  return true;
 }
 // Use the remaining slack of a strong inequality to condition all
 // suffix minima. Rounding the excess of each term down enlarges the
 // set over which we minimize, which is safe for a lower bound.
 int bin=0;
 vector<vector<State>> dp;
 vector<State> screen;
 void condition() {
  if(d<10||table[k-1][0].size()<2)return;
  if(!((k==7&&n>=4)||(k==6&&n>=5)||(k==5&&n>=7)))return;
  int slack=UNIT-lower[0][pivot];
  if(slack>75000)return;
  int size=k==5?12:48;
  bin=slack/size+1;
  int b=slack/bin;
  dp.resize(n+1);screen.resize(n+1);
  dp[n].assign(b+1,State(d));
  for(int i=n;i>=0;i--){
   if(i<n){
    auto &t=dp[i];
    t.assign(b+1,State(d,2*UNIT));
    int unit=lower[i][pivot]-lower[i+1][pivot];
    for(auto x:act[i]){
     auto &v=x->w;
     int step=(v[pivot]-unit)/bin;
     for(int q=step;q<=b;q++){
      auto &u=t[q];auto &e=dp[i+1][q-step];
      for(int j=0;j<d;j++)u[j]=min(u[j],v[j]+e[j]);
     }
    }
   }
   auto &ord=screen[i];ord.resize(d);
   for(int j=0;j<d;j++)ord[j]=j;
   int h=int(table[k-1][0].size());
   // Check the most binding member of each family first.
   State tight(d);
   for(int j=0;j<d;j++)tight[j]=lower[0][j]-lower[i][j]+dp[i][b/2][j];
   auto swapbest=[&](int a,int l,int r){
    auto it=max_element(ord.begin()+l,ord.begin()+r,[&](int x,int y){return tight[x]<tight[y];});
    iter_swap(ord.begin()+a,it);
   };
   swapbest(0,0,h);swapbest(1,h,2*h);swapbest(2,2*h,d);
   for(int j=3;j<9;j++)swapbest(j,j,d);
  }
 }
 bool visit(int i){
#ifndef NO_STAR_BOUND
  if(k==5&&i==extra.n&&!extra.allowed(pathA,pathB,mixed))return false;
#endif
  if(i==n){
   ++stats[k].complete;
   // The mixed child does not change with the orientation. Once both
   // pure children pass we need only one recursive test of that child.
   if(!flipSearch()||k==7)return false;
   return child(k-1,mixed);
  }
  auto &a=partial[i],&b=partial[i+1],&lo=lower[i+1];
  int start=same[i]?chosen[i-1]:0;
  for(int iter=start;iter<int(act[i].size());iter++){
   chosen[i]=iter;
   const Choice *x=act[i][iter];
   auto &w=x->w;
   int left=UNIT-a[pivot]-w[pivot]-lo[pivot];
   if(left<0)break;
   ++stats[k].steps;
   auto &remain=bin?dp[i+1][left/bin]:lo;
   if(bin){
    auto &t=screen[i+1];
    int a0=t[0],a1=t[1],a2=t[2];
    if(a[a0]+w[a0]+remain[a0]>UNIT||a[a1]+w[a1]+remain[a1]>UNIT||a[a2]+w[a2]+remain[a2]>UNIT)continue;
    int j=3;
    while(j<9&&a[t[j]]+w[t[j]]+remain[t[j]]<=UNIT)j++;
    if(j<9)continue;
   }
   int q=0;
   for(int j=0;j<d;j++){
    b[j]=a[j]+w[j];q=max(q,b[j]+remain[j]);
   }
   if(q>UNIT)continue;
   auto z=x->z;
   pathA[i]=z.p;pathB[i]=z.q;mixed[2*i]=z.u;mixed[2*i+1]=z.v;
   if(visit(i+1))return true;
  }
  return false;
 }
 bool run(int h,State s){
  if(h==5)extra.setup(s);
  k=h;n=int(s.size());require(2<=n&&n<=128);
  vector<const List*> ls;
  for(int r:s)ls.push_back(&get(k,r));
  d=int(ls[0]->low.size());
  lower.assign(n+1,State(d));
  for(int i=n-1;i>=0;i--)for(int j=0;j<d;j++){
   lower[i][j]=lower[i+1][j]+ls[i]->low[j];
   if(lower[i][j]>UNIT)return false;
  }
  act.resize(n);
  for(int i=0;i<n;i++){
   State room(d);
   for(int j=0;j<d;j++)room[j]=UNIT-lower[0][j]+ls[i]->low[j];
   for(auto &x:ls[i]->actions){
    int j=0;while(j<d&&x.w[j]<=room[j])++j;
    if(j==d)act[i].push_back(&x);
   }
   if(act[i].empty())return false;
  }
  for(int j=1;j<d;j++)if(lower[0][j]>lower[0][pivot])pivot=j;
  for(auto &v:act)sort(v.begin(),v.end(),[&](auto a,auto b){return a->w[pivot]<b->w[pivot];});
  same.assign(n,0);chosen.resize(n);must.resize(n+1);
  for(int i=1;i<n;i++)same[i]=int(s[i]==s[i-1]&&act[i]==act[i-1]);
  condition();
  partial.assign(n+1,State(d));
  pathA.resize(n);pathB.resize(n);mixed.resize(2*n);
  return visit(0);
 }
};
bool possible(int k,State s){
 int vol=0;
 for(int x:s)vol+=mass[k][x];
 if(vol>volume[k])return false;
 s=reduced(s);
 if(s.size()<2)return true;

 U packed=hot.encode(k,s);
 if(packed){
   int x=hot.read(packed);if(x>=0)return bool(x);
 }else{
   auto it=memo[k].find(s);if(it!=memo[k].end())return it->second;
 }
 ++stats[k].states;
 sort(s.begin(),s.end(),[&](int a,int b){return mass[k][a]>mass[k][b];});
 Search test;
 bool result=k==4?Four().accepts(s):test.run(k,s);
 if(packed)hot.put(packed,result);
 else {
   auto normalized=reduced(s);memo[k][normalized]=result;

 }
 return result;
}
void report(ostream &out){
 for(int k=8;k>=5;k--){
  auto x=stats[k];out<<k<<" "<<x.states<<" "<<x.steps<<" "<<x.complete<<" "<<x.orientations<<" "<<x.passed<<"\n";
 }
 out<<"seconds "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
void load(const char*name,size_t sets=1024){
 hot.init();
 fill(quick4,quick4+(1<<24),0);
 for(int k=3;k<=7;k++){prices[k].clear();table[k].clear();}
 for(int k=4;k<=8;k++){memo[k].clear();all[k].clear();stats[k]=Counts{};}
 ifstream in(name);readWeights(in);
 require(sets>=1);
 if(prices[3].size()>16*sets)prices[3].resize(16*sets);
 propagate();makeTable();
 cout<<"Base "<<leaves.size()<<", counts";
 for(int k=4;k<=7;k++)cout<<" "<<table[k][0].size();
 cout<<endl;
}
// Keep the full table for the six-test group proofs. In the initial
// census all five- and six-test children are checked by recursion, so
// taking a subset of the price inequalities only changes the running time.
void firstStage(){
 for(int j:{4,5})for(auto &v:table[j]){
    require(v.size()>=16);
    State w;
    for(size_t i=0;i<16;i++)w.push_back(v[i*(v.size()-1)/15]);
    v=std::move(w);
 }
}
void display(ostream &o,const State &s){
 for(int t:s)o<<" "<<box[6][t].first<<" "<<box[6][t].second;
 o<<endl;
}
#ifndef GROUPED_CHECKER
int main(int argc,char**argv){
 require(argc==5||argc==6);
 int a=stoi(argv[3]),b=stoi(argv[4]);require(a>=b&&a<=512&&b>=1);
 init();initOptions();
 load(argv[1]);firstStage();
 auto first=cuts(9,a,b);
 int n=0;
 cout<<"First cuts "<<first.size()<<endl;
 for(auto r:first){
  if(possible(8,{r.u,r.v})){
   cout<<"INCONCLUSIVE: immediate survivor"<<endl;
   return 1;
  }
  ++n;
  if(n%20==0||n==int(first.size())){
   cerr<<n<<" of "<<first.size()<<", pending "<<pending.size()<<endl;
   report(cerr);
  }
 }
 cout<<"Six-test states to check "<<pending.size()<<endl;report(cout);
 if(argc==6){
  ofstream out(argv[5]);
  for(auto &s:pending)display(out,s);
  require(out.good());
 }
 if(!pending.empty()){
  load(argv[2]);
  int j=0;
  for(auto &s:pending){
   if(possible(6,s)){
    cout<<"INCONCLUSIVE: survivor";display(cout,s);return 1;
   }
   ++j;
   if(j%20==0||j==int(pending.size())){
    cerr<<"Six-test state "<<j<<" of "<<pending.size()<<endl;
    report(cerr);
   }
  }
  report(cout);
 }
 cout<<"EXCLUDED "<<a<<" x "<<b<<" in nine tests"<<endl;
}
#endif
