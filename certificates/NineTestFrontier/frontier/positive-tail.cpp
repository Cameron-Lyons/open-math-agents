 auto go=[&](auto&& self,int k,V s)->bool{
  int m=0;
  for(int r:s){
   if(k<9&&C[k][r].empty())return false;
   m+=area(r);
  }
  if(k<9&&m>cap[k][0])return false;
  sort(s.begin(),s.end());
  s.erase(s.begin(),upper_bound(s.begin(),s.end(),257));
  if(k<9&&s.size()<=1)return true;
  if(k==5)return pass(5,s);
  V x,y,w;
  for(int r:s){
   int a=r/256,b=r%256,i,j;
   if(!(cin>>i>>j)||i<0||i>a||j<0||j>b)return false;
   x.push_back(code(i,j));y.push_back(code(a-i,b-j));
   w.push_back(code(a-i,j));w.push_back(code(i,b-j));
  }
  return self(self,k-1,x)&&self(self,k-1,y)&&self(self,k-1,w);
 };
 int a,b;
 while(cin>>a>>b){
  if(!go(go,9,{code(a,b)}))return 1;
  cout<<"YES "<<a<<" "<<b<<endl;
 }
}
