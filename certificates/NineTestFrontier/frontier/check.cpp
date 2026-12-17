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
#include <utility>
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
 State tmp; base(tmp,2,27);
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
bool full=false;
struct Search {
 int k,n,d;
 vector<vector<const Choice*>> act;
 vector<State> lower, partial;
 State pathA,pathB,mixed;
 int pivot=0;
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
  const auto &T=table[k-1];
  for(size_t j=0;j<T[0].size();j++){
   int a=0,b=0;
   for(int t=0;t<n;t++){a+=T[pathA[t]][j];b+=T[pathB[t]][j];}
   if(a>UNIT||b>UNIT)return false;
  }
  ++stats[k].passed;
  // Relaxations: at eight retain just the mixed child for recursion.
  // At seven retain just the pure children unless full is requested.
  // All inequalities for discarded children have already been applied.
  if(k==8&&!possible(7,mixed))return false;
  if(k!=8){
   if(!possible(k-1,pathA)||!possible(k-1,pathB))return false;
  }
  if(k<=6||(k==7&&full))return possible(k-1,mixed);
  return true;
 }
 bool visit(int i){
  if(i==n){++stats[k].complete;return orient(0);}
  auto &a=partial[i],&b=partial[i+1],&lo=lower[i+1];
  for(auto x:act[i]){
   auto &w=x->w;
   if(a[pivot]+w[pivot]+lo[pivot]>UNIT)break;
   ++stats[k].steps;
   int q=0;
   for(int j=0;j<d;j++){
    b[j]=a[j]+w[j];q=max(q,b[j]+lo[j]);
   }
   if(q>UNIT)continue;
   auto z=x->z;
   pathA[i]=z.p;pathB[i]=z.q;mixed[2*i]=z.u;mixed[2*i+1]=z.v;
   if(visit(i+1))return true;
  }
  return false;
 }
 bool run(int h,const State&s){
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
 if(k<=4)return small(k,s);
 auto it=memo[k].find(s);if(it!=memo[k].end())return it->second;
 ++stats[k].states;
 sort(s.begin(),s.end(),[&](int a,int b){return mass[k][a]>mass[k][b];});
 Search test;
 bool result=test.run(k,s);
 memo[k][reduced(s)]=result;
 return result;
}
void report(ostream &out){
 for(int k=8;k>=5;k--){
  auto x=stats[k];out<<k<<" "<<x.states<<" "<<x.steps<<" "<<x.complete<<" "<<x.orientations<<" "<<x.passed<<"\n";
 }
 out<<"seconds "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int main(int argc,char **argv){
 if(argc<2)throw runtime_error("supply weights file");
 int a=argc>2?stoi(argv[2]):113,b=argc>3?stoi(argv[3]):80;
 require(1<=a&&a<=512&&1<=b&&b<=256);
 full=argc>4;
 init();initOptions();
 ifstream in(argv[1]);readWeights(in);propagate();makeTable();
 cout<<"Base states "<<leaves.size()<<". Price counts";
 for(int k=4;k<=7;k++)cout<<" "<<table[k][0].size();
 cout<<endl;
 auto root=cuts(9,a,b);
 cout<<"Root cuts "<<root.size()<<endl;
 int count=0,survive=0;
 for(auto z:root){
  bool ok=possible(8,{z.u,z.v});
  ++count;
  if(ok){
   ++survive;auto [c,d]=box[8][z.u];auto [e,f]=box[8][z.v];
   cout<<"Undecided "<<c<<" "<<d<<" "<<e<<" "<<f<<endl;
  }
  if(count%50==0){cerr<<"Cut "<<count<<" / "<<root.size()<<" of "<<a<<" x "<<b<<endl;report(cerr);}
 }
 cout<<"k states steps complete orientations passed\n";
 report(cout);
 cout<<"Unexcluded "<<survive<<endl;
 if(survive)return 1;
 cout<<"EXCLUDED "<<a<<" x "<<b<<" in nine tests"<<endl;
}

