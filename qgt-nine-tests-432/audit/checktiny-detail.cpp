#define main packaged_main
#include "proof/upper433.cpp"
#undef main
struct Exact{
 vector<array<unsigned,3>> masks;
 unordered_map<uint64_t,bool> memo;
 unsigned full;
 Exact(const vector<pair<int,int>>& p){
  vector<pair<int,int>> edges; int nv=0;
  for(auto[h,w]:p){for(int i=0;i<h;i++)for(int j=0;j<w;j++)edges.push_back({nv+i,nv+h+j}); nv+=h+w;}
  full=(1u<<edges.size())-1;
  for(unsigned t=1;t<(1u<<(nv-1));t++){
   array<unsigned,3>b{};
   for(unsigned i=0;i<edges.size();i++){auto[x,y]=edges[i];b[((t>>x)&1)+((t>>y)&1)]|=1u<<i;}
   masks.push_back(b);
  }
 }
 bool dec(unsigned m,int r){
  int n=__builtin_popcount(m);
  if(n<=1)return true;
  const int pow3[]={1,3,9,27,81};
  if(n>pow3[r])return false;
  uint64_t k=(uint64_t(m)<<3)|r;
  auto it=memo.find(k);if(it!=memo.end())return it->second;
  for(auto b:masks){auto x=m&b[0],y=m&b[1],z=m&b[2];if(x==m||y==m||z==m)continue;
   if(dec(x,r-1)&&dec(y,r-1)&&dec(z,r-1))return memo.emplace(k,true).first->second;}
  return memo.emplace(k,false).first->second;
 }
};
long total=0, exactyes=0, opt=0; vector<pair<int,int>> pf,types;
void rec(int start,int cost){
 if(!pf.empty()){
  Exact e(pf);
  for(int r=0;r<=4;r++){
   bool actual=e.dec(e.full,r); total++;exactyes+=actual;
   for(unsigned flip=0;flip<(1u<<pf.size());flip++){
    S s; unsigned i=0;
    for(auto [a,b]:pf){if((flip>>i++)&1)swap(a,b);s.add(a,b);}
    bool answer=solve(s,r);
    if(actual&&!answer){cerr<<"FALSE NEGATIVE "<<r<<" "<<flip;for(auto a:pf)cerr<<" ("<<a.first<<","<<a.second<<")";cerr<<endl;exit(4);}
    if(!actual&&answer){opt++;cerr<<"OPTIMISTIC "<<r<<" "<<flip;for(auto a:pf)cerr<<" ("<<a.first<<","<<a.second<<")";cerr<<endl;}
   }
  }
 }
 for(int i=start;i<(int)types.size();i++){auto [a,b]=types[i];if(cost+a+b>10)continue;pf.push_back(types[i]);rec(i,cost+a+b);pf.pop_back();}
}
int main(){
 init();for(int a=1;a<=5;a++)for(int b=a;a+b<=10;b++)types.emplace_back(a,b);
 rec(0,0);
 cout<<"literal-subset oracle: "<<total<<" shape/budget combinations, "<<exactyes<<" true cases, "<<opt<<" optimistic positives over orientations, zero false negatives"<<endl;
}
