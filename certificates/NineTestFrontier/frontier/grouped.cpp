// This verifier treats a list of one-row blocks as having unknown lengths
// with their original sum. It tests a superset of all legal continuations.
#define GROUPED_CHECKER
#include "census.cpp"
using namespace std;
vector<State> T;
// Remove isolated edges. Other stars contribute their count and total
// length. All other rectangles retain their two exact dimensions.
State key(const State &v){
 State z={0,0};
 for(int x:v)if(x>1){
   if(box[6][x].second==1){z[0]++;z[1]+=mass[6][x];}
   else z.push_back(x);
 }
 return z;
}
void boot(const char*first,const char*second,const char*last){
 for(auto f:{first,second,last}){
    load(f);
    if(T.empty())T=table[5];
    else for(size_t j=0;j<T.size();j++)
      T[j].insert(T[j].end(),table[5][j].begin(),table[5][j].end());
 }
}

// Upper bound for the total length of at most r independent one-row stars
// appended to a fixed list of rectangles. All prices apply simultaneously.
constexpr int R=6;
template<typename X>struct Budget{
 X value[7][193]{};
 template<class F>
 void set(F f){
   value[0][0]=0;
   for(int r=1;r<=R;r++){
     for(int length=0;length<=32*r;length++){
       X best=numeric_limits<X>::max();
       for(int j=max(0,length-32*(r-1));j<=min(32,length);j++)
           best=min(best,value[r-1][length-j]+f(j));
       value[r][length]=best;
     }
     for(int j=32*r-1;j>=0;j--)value[r][j]=min(value[r][j],value[r][j+1]);
   }
 }
 int ub(X cap,int r,int z){
   while(z>=0&&value[r][z]>cap)--z;
   return z;
 }
};
// Price vectors on the three-test rectangles are checked before use.
// Each block of eight vectors gives a pure and mixed price at five tests.
struct PairPrice {
 Price pure,mixed;
 Budget<I> x,y;
 vector<I> low;
 I room[R+1][385]{};
 void init(Price p,Price m,Price k){
   pure=std::move(p);mixed=std::move(m);low=std::move(k.cost);
   x.set([&](int j){return pure.cost[ix[5][j][1]];});
   y.set([&](int j){return mixed.cost[ix[5][j][1]];});
   for(int r=0;r<=R;r++)for(int s=0;s<=64*r;s++){
     I a=INT64_MAX;
     for(int j=max(0,s-32*r);j<=min(s,32*r);j++)
       a=min(a,x.value[r][j]+y.value[r][s-j]);
     room[r][s]=k.cap-a;
   }
 }
 I gap(int r,int s,const State &v)const{
   I g=room[r][s];for(int u:v)g-=low[u];return g;
 }
};
vector<PairPrice> family;

// Every price is certified independently. Use the smallest proportional
// slack to order the cuts. Only the unrounded tests can reject a group here.
int choose(const State &v){
  require(v.size()>=2);
  int r=v[0],s=v[1];
  require(0<=r&&r<=R&&0<=s&&s<=64*r&&int(v.size())-2+r<=8);
  I best=INT64_MAX;int option=-1;
  for(int j=0;j<int(family.size());j++){
     auto &o=family[j];
     I g=o.room[r][s];
     for(size_t i=2;i<v.size();i++)g-=o.low[v[i]];
     if(g<0)return -1;
     I cap=2*o.pure.cap+o.mixed.cap;
     if(cap>0&&g*UNIT/cap<best){best=g*UNIT/cap;option=j;}
  }
  require(option>=0);return option;
}

vector<Budget<int>> bt;
void bootStars(){
 family.resize(prices[6].size());
 for(size_t j=0;j<family.size();j++)
   family[j].init(prices[5][2*j],prices[5][2*j+1],prices[6][j]);
 int d=T[0].size();bt.resize(d);
 for(int j=0;j<d;j++)bt[j].set([&](int r){return T[ix[5][r][1]][j];});
}
struct Act{
 Cut c;I p,q,m,e;
};
struct Item{
 int id;
 vector<Act>v;
};
struct Stars{
 int n,d,r,s,vol;
 I cp=0,cm=0,slack=0;
 vector<I>P,M;
 Budget<I>bp,bm;
 vector<Item> item;
 I each[9]{},tested=0,pairs=0,kep=0,ok5=0,orients=0,survived=0,checks=0;
 State A,B,H;
 int chosen[8]{},same[8]{};
 bool prep(const State&v,const PairPrice &o){
   r=v[0];s=v[1];vol=s;d=T[0].size();
   State ids(v.begin()+2,v.end());
   n=ids.size();
   for(int x:ids)vol+=mass[6][x];
   if(vol>729)return false;
   cp=o.pure.cap;cm=o.mixed.cap;
   P=o.pure.cost;M=o.mixed.cost;
   bp=o.x;bm=o.y;
   slack=o.gap(r,s,ids);
   require(slack>=0);
   for(int x:ids){
      Item y{x,{}};
      for(auto c:options[6][x]){
         I w=P[c.p]+P[c.q]+M[c.u]+M[c.v];
         require(w>=o.low[x]);
         if(w-o.low[x]<=slack)
            y.v.push_back({c,P[c.p],P[c.q],M[c.u]+M[c.v],w-o.low[x]});
      }
      item.push_back(std::move(y));
   }
   for(auto&y:item){
      auto &v=y.v;
      sort(v.begin(),v.end(),[](auto x,auto y){return x.e<y.e;});
   }
   stable_sort(item.begin(),item.end(),[](auto &u,auto &v){return u.v.size()<v.v.size();});
   for(int j=1;j<n;j++)same[j]=int(item[j].id==item[j-1].id);
   A.resize(n);B.resize(n);H.resize(2*n);
   return true;
 }
 // Check actual star extensions for a pure child. The empty length counts
 // as an unused slot. Testing balanced stars first only changes the order.
 bool check(State&x,int t,int L,int prev=32){
    if(L<=0){++checks;return possible(5,x);}
    if(t==0||L>prev*t)return false;
    for(int j=(L+t-1)/t;j<=min(prev,L);j++){
       x.push_back(ix[5][j][1]);bool u=check(x,t-1,L-j,j);x.pop_back();
       if(u)return true;
    }
    return false;
 }
 int cap(State&x,int t,int y,int low){
    if(y<low||!check(x,t,low))return -1;
    while(low<y){
       int mid=(low+y+1)/2;
       if(check(x,t,mid))low=mid;else y=mid-1;
    }
    return low;
 }
 int bound(const State&x,int t,int y,int low){
    if(y<low)return -1;
    int ma=0;for(int u:x)ma+=mass[5][u];y=min(y,243-ma);
    if(y<low)return -1;
    auto rule=[&](int j){
      int v=UNIT;for(int u:x)v-=T[u][j];
      y=bt[j].ub(v,t,y);
      return y<low;
    };
    for(int j=0;j<d;j++)if(rule(j))return -1;
    return y;
 }
 // Allocate the r pure star pieces. Their total and the total in
 // the mixed child add up to the original combined star length.
 bool allocate(I a,I b,int m){
    ++orients;
    for(int t=0;t<=r;t++){
      int x=bp.ub(a,t,32*t),y=bp.ub(b,r-t,32*(r-t));
      if(x<0||y<0||x+y+m<s)continue;
      ++pairs;
      x=bound(A,t,x,max(0,s-y-m));if(x<0)continue;
      y=bound(B,r-t,y,max(0,s-x-m));if(y<0)continue;
      ++kep;
      if(t<=r-t){
        x=cap(A,t,x,max(0,s-y-m));if(x<0)continue;
        y=cap(B,r-t,y,max(0,s-x-m));if(y<0)continue;
      }else{
        y=cap(B,r-t,y,max(0,s-x-m));if(y<0)continue;
        x=cap(A,t,x,max(0,s-y-m));if(x<0)continue;
      }
      ++ok5;
      if(check(H,r,max(0,s-x-y))){++survived;return true;}
    }
    return false;
 }
 bool flip(int i,I a,I b,int m){
    if(a<0||b<0)return false;
    if(i==n)return allocate(a,b,m);
    int x=A[i],y=B[i];
    if(flip(i+1,a-P[x],b-P[y],m))return true;
    if(!i||x==y)return false;
    swap(A[i],B[i]);
    if(flip(i+1,a-P[y],b-P[x],m))return true;
    swap(A[i],B[i]);return false;
 }
 bool end(I a,I b){
   ++tested;
   int q=bp.ub(a,r,32*r),m=bm.ub(b,r,32*r);
   if(m<0||q<0||q+m<s)return false;
   int p=0;for(int i=0;i<n;i++)p+=mass[5][A[i]]+mass[5][B[i]];
   q=min(q,486-p);
   m=bound(H,r,m,max(0,s-q));if(m<0||q<0)return false;
   for(int j=0;j<d;j++){
      int v=2*UNIT;for(int i=0;i<n;i++)v-=T[A[i]][j]+T[B[i]][j];
      if(v<bt[j].value[r][max(0,s-m)])return false;
   }
   return flip(0,cp,cp,m);
 }
 bool rec(int i,I e,I p,I m){
   if(p<0||m<0)return false;
   if(i==n)return end(p,m);
   auto &g=item[i];
   for(int j=same[i]?chosen[i-1]:0;j<int(g.v.size());j++){
     auto&x=g.v[j];if(x.e>e)break;
     chosen[i]=j;
     auto c=x.c;A[i]=c.p;B[i]=c.q;H[2*i]=c.u;H[2*i+1]=c.v;
     if(rec(i+1,e-x.e,p-x.p-x.q,m-x.m))return true;
   }
   return false;
 }
};
bool exclusion(const State &v){
   int j=choose(v);
   if(j<0)return true;
   Stars f;
   return !f.prep(v,family[j])||!f.rec(0,f.slack,2*f.cp,f.cm);
}
// Add independently verified inequalities for the initial census.
// Retaining only a prefix here affects speed and the intermediate
// counts. At six tests we use the whole third file.
void accelerated(const char *first,const char *last){
  load(first);
  vector<State> prev[8];vector<Price> old[8];
  for(int j=3;j<=7;j++){
    old[j]=std::move(prices[j]);
    if(j>=6)prev[j]=std::move(table[j]);
  }
  load(last,30);
  for(int j=3;j<=7;j++){
    if(j>=6){
      require(table[j].size()==prev[j].size());
      for(size_t i=0;i<table[j].size();i++)
        table[j][i].insert(table[j][i].end(),prev[j][i].begin(),prev[j][i].end());
    }
    prices[j].insert(prices[j].end(),old[j].begin(),old[j].end());
    if(j>3)require(2*prices[j].size()==prices[j-1].size());
  }
}
// Supply three-test prices in files 1, 2 and 5. Arguments 3 and 4 are
// the two population sizes. Both the lists and the groups are regenerated.
int main(int argc,char**argv){
  require(argc==6||(argc==7&&string(argv[6])=="--counts"));
  int a=stoi(argv[3]),b=stoi(argv[4]);
  require(a>=b&&a<=512&&b>=1&&b<=256);
  init();initOptions();
  if(argc==7)load(argv[1]);else accelerated(argv[1],argv[5]);
  firstStage();
  auto first=cuts(9,a,b);
  cout<<"First cuts "<<first.size()<<endl;
  for(auto c:first)if(possible(8,{c.u,c.v})){
    cout<<"INCONCLUSIVE: immediate survivor"<<endl;return 1;
  }
  cout<<"Six-test states to check "<<pending.size()<<endl;
  set<State> need;
  for(const State &s:pending)need.insert(key(s));
  cout<<"Groups "<<need.size()<<endl;
  if(!need.empty()){boot(argv[1],argv[2],argv[5]);bootStars();}
  for(const auto &v:need)if(!exclusion(v)){
     cout<<"INCONCLUSIVE: group";for(int x:v)cout<<" "<<x;
     cout<<endl;return 1;
  }
  cout<<"EXCLUDED "<<a<<" x "<<b<<" in nine tests"<<endl;
  return 0;
}

