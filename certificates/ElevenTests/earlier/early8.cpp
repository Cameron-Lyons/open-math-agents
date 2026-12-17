// Establish the needed rectangle upper bounds, from zero tests onward.
// The candidate table is used only at lower budgets already checked.
// No assertion of attainability at lower budgets is required.
#define GROUPED_CHECKER
#include "census.cpp"
bool accepts(int k,const State &s){
  if(k<=3)return small(k,s);
  if(possible(k,s))return true;
  // At seven tests the standard first stage saves all mixed children
  // passing the necessary conditions, including both pure child tests.
  // Every such six-test list must also be excluded. A repeated key
  // in written has either already failed or is in this pending batch.
  if(k==7){
    for(const State &v:pending)if(possible(6,v))return true;
    pending.clear();
  }
  return false;
}
int main(int argc,char **argv){
  require(argc==2);
  init();initOptions();
  require(frontier[0]==State({0,1}));
  int excluded=0, total=0;
  for(int k=1;k<=8;k++){
    if(k==5)load(argv[1]);
    const auto &row=frontier[k];
    int last=int(row.size())-1;
    require(row[1]==(1<<k)&&row[0]==0&&row[last]>=last);
    for(int i=2;i<=last;i++)require(row[i]<=row[i-1]);
    // If one side consists of a single row there are only binary answers.
    // The extra square excludes all sizes whose smaller side is above last.
    for(int b=2;b<=last+1;b++){
      int a=b<=last?row[b]+1:b;
      require(a>=b&&a<=256);
      auto choices=cuts(k,a,b);
      for(auto c:choices){
        if(accepts(k-1,{c.u,c.v})){
          cout<<"INCONCLUSIVE "<<k<<" "<<a<<" x "<<b<<endl;return 1;
        }
      }
      total+=int(choices.size());
      cout<<"Excluded "<<a<<" x "<<b<<" at "<<k<<" in "<<choices.size()
          <<" first cuts."<<endl;
      excluded++;
    }
    cout<<"Verified through "<<k<<" tests."<<endl;
  }
  require(pending.empty());
  cout<<"Verified "<<excluded<<" exclusions, "<<total<<" first cuts, "
      <<written.size()<<" distinct six-test lists."<<endl;
  return 0;
}
