#include <bits/stdc++.h>
using namespace std;
#include "fourcut_check.h"
using Key=__uint128_t;
struct Hash{size_t operator()(Key k)const{return (uint64_t)k+0x9e3779b97f4a7c15ULL*(uint64_t)(k>>64);}};
unordered_map<Key,bool,Hash>M[9];
map<Key,Key> moves[9];

volatile sig_atomic_t stop_search=0;
void stop_handler(int){stop_search=1;}
struct StopSearch{};vector<Key> domkeys7,domkeys6;
void load_cache(){
 const char* src=getenv("QGT_CACHE_IN");if(!src||!*src)return;ifstream f(src,ios::binary);if(!f)return;
 unsigned char r;uint64_t lo,hi;size_t ct=0;
 while(f.read((char*)&r,1)&&f.read((char*)&lo,8)&&f.read((char*)&hi,8)){
  assert(r>=4&&r<=7);Key k=(Key(hi)<<64)|lo;assert(k);if(r==7)domkeys7.push_back(k);if(r==6)domkeys6.push_back(k);int v[11],n=0,rows=0;
  for(Key t=k;t;t>>=12){assert(n<10);int z=t&4095;assert((z>>8)>=1&&(z&255)>=1);rows+=z>>8;v[n++]=z;}
  assert(rows<=10);sort(v,v+n,greater<int>());Key q=0;for(int i=0;i<n;i++)q=q*4096+v[i];M[r][q]=false;ct++;
 }
 cerr<<"CACHE_LOADED "<<ct<<endl;
}
void save_cache(){
 const char* dest=getenv("QGT_CACHE_OUT");if(!dest||!*dest)return;string tmp=string(dest)+".tmp";ofstream f(tmp,ios::binary|ios::trunc);size_t ct=0;
 for(unsigned char r=4;r<=7;r++)for(auto [k,yes]:M[r])if(!yes){
  int v[11],n=0;for(Key t=k;t;t>>=12)v[n++]=t&4095;sort(v,v+n,greater<int>());Key q=0;for(int i=0;i<n;i++)q=q*4096+v[i];
  uint64_t lo=q,hi=q>>64;f.write((char*)&r,1);f.write((char*)&lo,8);f.write((char*)&hi,8);ct++;
 }
 f.close();if(!f){cerr<<"CACHE_WRITE_FAILED"<<endl;return;}if(rename(tmp.c_str(),dest))cerr<<"CACHE_RENAME_FAILED"<<endl;else cerr<<"CACHE_SAVED "<<ct<<endl;
}
int U[][11]={{0,1,1,1,1,1,1,1,1,1,1},{0,2,2,2,2,2,2,2,2,2,2},{0,4,3,2,1,0,0,0,0,0,0},{0,8,7,5,4,3,2,2,1,0,0},{0,16,15,12,10,9,7,6,5,5,4},{0,32,31,27,24,22,19,17,15,14,12},{0,64,63,58,54,50,46,42,38,36,33},{0,128,127,121,116,109,104,97,91,87,82},{0,256,255,248,242,231,225,214,206,198,189}};
int P[9][11];
int paircap[7][11][11][65]; bool pairready[7]; uint64_t pairhits=0;

uint8_t tc[7][11][11][11][65*65];bool tr[7][11][11][11];uint64_t triplehits=0;
void loadtriple(){
 ifstream f("triplecaps-verified-dec25.tsv");int r,a,c,e,b,d,g,counts[7][11][11][11]={};
 while(f>>r>>a>>c>>e>>b>>d>>g){
  assert(4<=r&&r<=6&&1<=a&&a<=c&&c<=e&&a+c+e<=10&&1<=b&&b<=U[r][a]&&1<=d&&d<=U[r][c]&&0<=g&&g<=U[r][e]);
  counts[r][a][c][e]++;
  int H[]={a,c,e};int W[]={b,d,0};
  for(int m=1;m<=g;m++){W[2]=m;for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){int k=3-i-j;auto &v=tc[r][H[i]][H[j]][H[k]][65*W[i]+W[j]];v=max(v,(uint8_t)W[k]);}}
 }
 for(int r=4;r<=6;r++)for(int a=1;a<=10;a++)for(int c=a;c<=10-a;c++)for(int e=c;e<=10-a-c;e++)if(counts[r][a][c][e]){
  assert(counts[r][a][c][e]==U[r][a]*U[r][c]);int H[]={a,c,e};for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)tr[r][H[i]][H[j]][H[3-i-j]]=true;}
}
int troom(int r,int n,const int*x,int h){
 int cap=U[r][h];if(r<4||r>6||n<2)return cap;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int a=x[i]>>8,c=x[j]>>8;
 if(tr[r][a][c][h])cap=min(cap,(int)tc[r][a][c][h][65*(x[i]&255)+(x[j]&255)]);
 }return cap;
}


// Exact cached monotonic profile dominance with six or seven tests left.
struct Dom7{int n=0;array<int,4> h{};array<int,3> dim{},stride{};vector<uint8_t> cap;};
map<int,Dom7> domtables[8];Dom7* domlook[8][65536]={};uint64_t dhits=0,dhits6=0;
void initDomTable(int r,const vector<Key>&keys){
 auto&tab=domtables[r];
 for(Key k:keys){int v[11],n=0;for(;k;k>>=12){int z=k&4095,a=z>>8,b=z&255;if(a>b)swap(a,b);v[n++]=256*a+b;}if(n<2||n>4||(r==6&&n<3))continue;sort(v,v+n);int code=0;bool ok=true;for(int i=0;i<n;i++){int a=v[i]>>8,b=v[i]&255;code=code*16+a;if(b>U[r][a])ok=false;}if(!ok)continue;
  auto&g=tab[code];if(!g.n){g.n=n;int sz=1;for(int i=0;i<n;i++)g.h[i]=v[i]>>8;for(int j=n-2;j>=0;j--){g.stride[j]=sz;g.dim[j]=U[r][g.h[j]]+1;sz*=g.dim[j];}g.cap.assign(sz,255);}
  int at=0;for(int i=0;i<n-1;i++)at+=(v[i]&255)*g.stride[i];g.cap[at]=min(g.cap[at],(uint8_t)(v[n-1]&255));
 }
 size_t cells=0;for(auto &[code,g]:tab){domlook[r][code]=&g;cells+=g.cap.size();for(int j=0;j<g.n-1;j++)for(int at=0;at<(int)g.cap.size();at++)if((at/g.stride[j])%g.dim[j])g.cap[at]=min(g.cap[at],g.cap[at-g.stride[j]]);}
 cerr<<"DOM"<<r<<" "<<tab.size()<<" profiles "<<cells<<" cells "<<keys.size()<<" cached states"<<endl;
}
void initDom7(){initDomTable(6,domkeys6);initDomTable(7,domkeys7);}
bool domgood(int r,int n,const int*x){
 if(n<2||domtables[r].empty()||(r==6&&(n<3||n>6)))return true;
 int v[11];for(int i=0;i<n;i++){int a=x[i]>>8,b=x[i]&255;if(a>b)swap(a,b);if(b>U[r][a])return false;v[i]=256*a+b;}sort(v,v+n);
 auto test=[&](int a,int b,int c,int d){int z[]={a,b,c,d},q=d?4:c?3:2,code=0,ws[4];for(int i=0;i<q;i++){code=code*16+(z[i]>>8);ws[i]=z[i]&255;}auto*g=domlook[r][code];if(!g)return true;int at=0;for(int i=0;i<q-1;i++)at+=ws[i]*g->stride[i];if(ws[q-1]>=g->cap[at]){if(r==6)dhits6++;else dhits++;return false;}return true;};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  if(r==7&&!test(v[i],v[j],0,0))return false;
  for(int k=j+1;k<n;k++){if(!test(v[i],v[j],v[k],0))return false;for(int l=k+1;l<n;l++)if(!test(v[i],v[j],v[k],v[l]))return false;}
 }
 return true;
}

struct S{
 int n=0;int x[11]={};
 void add(int a,int b){if(a*b){assert(a>=1&&a<=10&&b>=1&&b<=255&&n<10);x[n++]=256*a+b;}}
 Key key(){Key k=0;for(int i=0;i<n;i++)k=k*4096+x[i];return k;}
 int room(int r,int j)const{
  int v[11],l=0;
  for(int i=0;i<n;i++)for(int t=x[i]>>8;t--;){
    int z=x[i]&255,p=l++;while(p&&v[p-1]<z){v[p]=v[p-1];p--;}v[p]=z;
  }
  assert(j+l<=10);int ans=P[r][j],sum=0;
  for(int i=0;i<l;i++){sum+=v[i];ans=min(ans,P[r][i+1+j]-sum);}
  return ans;
 }
 void fillRoom(int r,int*out)const{int v[11],l=0;for(int i=0;i<n;i++)for(int t=x[i]>>8;t--;){int z=x[i]&255,p=l++;while(p&&v[p-1]<z){v[p]=v[p-1];p--;}v[p]=z;}assert(l<=10);int pref[12]={};for(int i=0;i<l;i++)pref[i+1]=pref[i]+v[i];for(int j=0;j+l<=10;j++){out[j]=P[r][j];for(int i=1;i<=l;i++)out[j]=min(out[j],P[r][i+j]-pref[i]);}}
 bool good(int r)const{
  for(int i=0;i<n;i++){
   int a=x[i]>>8,b=x[i]&255;if(b>U[r][a])return false;
   if(r>=3&&r<8)for(int j=0;j<i;j++){
    int c=x[j]>>8,d=x[j]&255;
    if(min(b,U[r][c])+min(d,U[r][a])>U[r+1][a+c])return false;
    if(r<=6&&pairready[r]&&d>paircap[r][a][c][b]){pairhits++;return false;}
   }
  }
  return room(r,0)>=0&&fourgood(r,n,x)&&(r!=6&&r!=7||domgood(r,n,x));
 }
};
bool solve(S s,int r);
struct Engine{
 S s,A,B,C;int r;Key t=0;int rowChoice[11]={};int chosenA[11]={},chosenB[11]={};
 bool rowSplitGood(int i,int a){rowChoice[i]=a;int left[11],right[11],nl=0,nr=0;for(int j=0;j<=i;j++){int h=s.x[j]>>8,w=s.x[j]&255;for(int k=0;k<rowChoice[j];k++)left[nl++]=w;for(int k=rowChoice[j];k<h;k++)right[nr++]=w;}sort(left,left+nl,greater<int>());sort(right,right+nr,greater<int>());int sl[12]={},sr[12]={};for(int j=0;j<nl;j++)sl[j+1]=sl[j]+left[j];for(int j=0;j<nr;j++)sr[j+1]=sr[j]+right[j];for(int j=0;j<=nl;j++)for(int k=0;k<=nr;k++)if(sl[j]+sr[k]>P[r][j+k]+P[r][j]+P[r][k])return false;return true;}

 bool futureGood(int i){
  if(r<5||r>6||i+1>=s.n)return true;
  // Necessary: every later component must admit a split even against the
  // current partial child states alone (the omitted components can only hurt).
  auto bound=[&](const S& T,int h){
   int q=troom(r,T.n,T.x,h);for(int j=0;j<T.n;j++)q=min(q,paircap[r][T.x[j]>>8][h][T.x[j]&255]);return q;
  };
  for(int j=i+1;j<s.n;j++){
   int h=s.x[j]>>8,w=s.x[j]&255;bool any=false;
   for(int a=0;a<=h&&!any;a++){
    int cap=U[r][max(a,h-a)],lo=max(0,w-cap),hi=min(w,cap);
    if(h>a){lo=max(lo,w-bound(A,h-a));hi=min(hi,bound(B,h-a));}
    if(a){hi=min(hi,bound(C,a));lo=max(lo,w-bound(B,a));}
    for(int b=lo;b<=hi;b++){
     if(a&&h>a&&b&&w>b&&(w-b)>paircap[r][h-a][a][b])continue;
     bool ok=true;
     if(a&&h>a&&b&&w>b)for(int k=0;k<B.n;k++){
      int H=B.x[k]>>8,D=B.x[k]&255;
      if(tr[r][H][h-a][a]&&w-b>tc[r][H][h-a][a][65*D+b]){ok=false;break;}
     }
     if(ok){any=true;break;}
    }
   }
   if(!any)return false;
  }return true;
 }
 int fixedA=-1,fixedB=-1,fixedC=-1,fixedD=-1;
 bool rowMode=false;int fixedRows[11]={};
 bool minfutureGood(int start){
  S AA=A,BB=B,CC=C;
  for(int j=start;j<s.n;j++){
   int h=s.x[j]>>8,w=s.x[j]&255,a=fixedRows[j],cap=U[r][max(a,h-a)],lo=max(0,w-cap),hi=min(w,cap);
   if(j==0&&fixedB>=0)lo=max(lo,fixedB),hi=min(hi,fixedB);
   if(j==1&&fixedD>=0)lo=max(lo,fixedD),hi=min(hi,fixedD);
   if(fixedA<0&&fixedB<0&&fixedC<0&&fixedD<0){if(!j&&2*a==h)hi=min(hi,w/2);if(h==w)lo=max(lo,a);}
   if(lo>hi)return false;
   AA.add(h-a,w-hi);CC.add(a,lo);BB.add(h-a,lo);BB.add(a,w-hi);
  }
  return AA.good(r)&&BB.good(r)&&CC.good(r);
 }
 bool chooseRows(int i){
  if(stop_search)throw StopSearch{};
  if(i==s.n)return minfutureGood(0)&&go(0);
  int h=s.x[i]>>8;
  for(int a=0;a<=(i?h:h/2);a++){
   if(i==0&&fixedA>=0&&a!=fixedA)continue;if(i==1&&fixedC>=0&&a!=fixedC)continue;
   if(fixedA<0&&fixedB<0&&fixedC<0&&fixedD<0&&i&&s.x[i]==s.x[i-1]&&a<fixedRows[i-1])continue;
   if(!rowSplitGood(i,a))continue;fixedRows[i]=a;if(chooseRows(i+1))return true;
  }return false;
 }
 bool start(){if(r>=5&&s.n>=3){rowMode=true;return chooseRows(0);}return go(0);}

 bool go(int i){if(stop_search)throw StopSearch{};
  int h=s.x[i]>>8,w=s.x[i]&255;int ar[11],br[11],cr[11];A.fillRoom(r,ar);B.fillRoom(r,br);C.fillRoom(r,cr);
  if(h==1){
   int q=s.n-i,load=0;
   int ca[11],cc[11];
   ca[0]=cc[0]=0;
   for(int j=1;j<=q;j++){
    load+=s.x[i+j-1]&255;
    ca[j]=ar[j];cc[j]=cr[j];
    int mx=0;for(int k=0;k<=j;k++)mx=max(mx,ca[k]+cc[j-k]);
    if(load>mx+br[j])return false;
   }
  }

  if(h>1&&r>=3&&i>0){
   // For any subset of j future rows, its total width cannot exceed
   // the sum of the capacity of the mixed child and the two pure children.
   // Take the j largest widths; each such row can be restricted independently.
   int v[11],n=0;for(int k=i;k<s.n;k++)for(int q=0;q<(s.x[k]>>8);q++)v[n++]=s.x[k]&255;
   sort(v,v+n,greater<int>());
   auto cap1=[&](const S&T){int q=troom(r,T.n,T.x,1);if(r<=6&&pairready[r])for(int k=0;k<T.n;k++)q=min(q,paircap[r][T.x[k]>>8][1][T.x[k]&255]);return q;};
   int ca=cap1(A),cb=cap1(B),cc=cap1(C),load=0;
   for(int j=1;j<=n;j++){
    load+=v[j-1];int mx=0;
    for(int k=0;k<=j;k++)mx=max(mx,min(ar[k],k*ca)+min(cr[j-k],(j-k)*cc));
    if(load>mx+min(br[j],j*cb))return false;
   }
  }
  for(int a=0;a<=(i?h:h/2);a++){
   if(rowMode&&a!=fixedRows[i])continue;
   if(i==0&&fixedA>=0&&a!=fixedA)continue; if(i==1&&fixedC>=0&&a!=fixedC)continue;
   if(!rowSplitGood(i,a))continue;int cap=U[r][max(a,h-a)],lo=max(0,w-cap),hi=min(w,cap);
   if(h==1){
    int lim=(a?cr[1]:ar[1]);
    if(a)hi=min(hi,lim);else lo=max(lo,w-lim);
   }
   // Restrict column-count interval by exact row-subset capacities of every partial child.
   auto floordiv=[](int x,int y){return x>=0?x/y:-((-x+y-1)/y);};
   auto ceildiv=[&](int x,int y){return -floordiv(-x,y);};
   for(int k=1;k<=h-a;k++)lo=max(lo,w-floordiv(ar[k],k));
   for(int k=1;k<=a;k++)hi=min(hi,floordiv(cr[k],k));
   for(int k=0;k<=h-a;k++)for(int l=0;l<=a;l++)if(k+l){int capB=br[k+l],rhs=capB-l*w;if(k>l)hi=min(hi,floordiv(rhs,k-l));else if(k<l)lo=max(lo,ceildiv(-rhs,l-k));else if(rhs<0)lo=hi+1;}
   // Each already-fixed rectangle bounds the width of each new child rectangle.
   if(r>=3&&r<=6&&pairready[r]){
     for(int j=0;j<A.n&&h>a;j++){int C=A.x[j]>>8,D=A.x[j]&255;lo=max(lo,w-paircap[r][C][h-a][D]);}
     for(int j=0;j<C.n&&a;j++){int H=C.x[j]>>8,D=C.x[j]&255;hi=min(hi,paircap[r][H][a][D]);}
     for(int j=0;j<B.n;j++){int H=B.x[j]>>8,D=B.x[j]&255;
       if(h>a)hi=min(hi,paircap[r][H][h-a][D]);
       if(a)lo=max(lo,w-paircap[r][H][a][D]);
     }
   }
   if(r>=4&&r<=6){
    if(h>a){lo=max(lo,w-troom(r,A.n,A.x,h-a));hi=min(hi,troom(r,B.n,B.x,h-a));}
    if(a){hi=min(hi,troom(r,C.n,C.x,a));lo=max(lo,w-troom(r,B.n,B.x,a));}
   }
   // Whole-test complement fixes a half-height first component, leaving
   // one representative b<=w/2. A square component may transpose its two
   // item sets without affecting any outcome, so order a<=b. The first
   // block symmetry and identical-block ordering remain compatible.
   if(fixedA<0&&fixedB<0&&fixedC<0&&fixedD<0){if(i==0&&2*a==h)hi=min(hi,w/2);if(h==w)lo=max(lo,a);}
   if(lo>hi)continue;
   int na=A.n,nb=B.n,nc=C.n;
   auto pure=[&](int b){A.add(h-a,w-b);C.add(a,b);bool ok=solve(A,r)&&solve(C,r);A.n=na;C.n=nc;return ok;};
   for(int l=lo;l<=hi;l++){
    int b=2*a<=h?l:lo+hi-l;
    if(i==0&&fixedB>=0&&b!=fixedB)continue; if(i==1&&fixedD>=0&&b!=fixedD)continue;
    // Components with identical shape are interchangeable. Within each
    // identical block group order the selected (row count,column count)
    // lexicographically. For the first group global complement + a permutation
    // also ensures its first row count <= h/2. Do not apply to externally fixed cuts.
    if(fixedA<0&&fixedB<0&&fixedC<0&&fixedD<0&&i&&s.x[i]==s.x[i-1]&&make_pair(a,b)<make_pair(chosenA[i-1],chosenB[i-1]))continue;
    chosenA[i]=a;chosenB[i]=b;
    B.add(h-a,b);B.add(a,w-b);
    bool ok=B.good(r);
    if(ok&&i+1<s.n){
     int n=B.n;
     for(int j=i+1;j<s.n;j++){
      int p=s.x[j]>>8,m=(s.x[j]&255)-U[r][(p+1)/2];
      if(m>0)while(p--)B.add(1,m);
     }
     ok=B.good(r);B.n=n;
    }
    if(!ok){B.n=nb;if(h==1)break;continue;}
    if(r>=5&&r<=6&&i+1<s.n){A.add(h-a,w-b);C.add(a,b);bool f=futureGood(i);A.n=na;C.n=nc;if(!f){B.n=nb;continue;}}
    if(rowMode&&i+1<s.n){A.add(h-a,w-b);C.add(a,b);bool f=minfutureGood(i+1);A.n=na;C.n=nc;if(!f){B.n=nb;continue;}}
    if(r>=5&&i+1<s.n&&!solve(B,r)){B.n=nb;if(h==1)break;continue;}if(!pure(b)){B.n=nb;continue;}
    A.add(h-a,w-b);C.add(a,b);
    if(i+1==s.n?solve(B,r):go(i+1)){
     t|=Key(a*256+b)<<(12*(s.n-1-i));return true;}
    A.n=na;B.n=nb;C.n=nc;
    if(h==1&&i+1==s.n)break;
   }
  }
  return false;
 }
};

vector<S> knownpos[9];uint64_t knownhits=0;
void loadKnown(){
 ifstream f("moves419-full-hints.txt");int w,h,x,r,n;if(!(f>>w>>h>>x))return;
 while(f>>r>>n){S s;for(int i=0;i<n;i++){int a,b;f>>a>>b;s.add(min(a,b),max(a,b));}int a,b;for(int i=0;i<n;i++)f>>a>>b;if(r>=4&&r<=8){sort(s.x,s.x+s.n,greater<int>());knownpos[r].push_back(s);}}
}
bool knownFeasible(S s,int r){
 if(r<6||r>8||s.n>4)return false;
 for(const S &t:knownpos[r])if(s.n<=t.n){
  int allowed[11]={};bool ok=true;for(int i=0;i<s.n;i++){int h=s.x[i]>>8,w=s.x[i]&255;for(int j=0;j<t.n;j++)if(h<=t.x[j]>>8&&w<=(t.x[j]&255))allowed[i]|=1<<j;if(!allowed[i]){ok=false;break;}}
  if(!ok)continue;
  // Injective matching of each required rectangle into a known solvable one.
  sort(allowed,allowed+s.n,[](int a,int b){return __builtin_popcount((unsigned)a)<__builtin_popcount((unsigned)b);});
  auto match=[&](auto&&self,int i,int used)->bool{if(i==s.n)return true;for(int m=allowed[i]&~used;m;m&=m-1){int b=m&-m;if(self(self,i+1,used|b))return true;}return false;};
  if(match(match,0,0)){knownhits++;return true;}
 }return false;
}

uint64_t localDomHits=0;
bool localDomFalse(const S &s,int r){
 if(r<4||r>7||s.n<2)return false;
 // Exact downward neighbours: deleting a rectangle, one column, or one
 // row preserves feasibility if the original state is feasible.
 // Recanonicalize a neighbour before looking up a previously proved false.
 for(int i=0;i<s.n;i++){
  int h=s.x[i]>>8,w=s.x[i]&255;
  for(int mode=0;mode<3;mode++){
   int H=h,W=w;if(mode==0)W=0;else if(mode==1)W--;else H--;
   if(H<0||W<0||(mode!=0&&(!H||!W)))continue;
   S q;for(int j=0;j<s.n;j++)if(j!=i)q.add(s.x[j]>>8,s.x[j]&255);if(H&&W)q.add(min(H,W),max(H,W));
   if(!q.n)continue;sort(q.x,q.x+q.n,greater<int>());auto it=M[r].find(q.key());if(it!=M[r].end()&&!it->second){localDomHits++;return true;}
  }
 }return false;
}
bool solve(S s,int r){if(stop_search)throw StopSearch{};
 if(!s.n||!r||s.n==1)return s.good(r);
 if(!s.good(r))return false;
 for(int i=0;i<s.n;i++){int a=s.x[i]>>8,b=s.x[i]&255;if(a>b)s.x[i]=b*256+a;}
 sort(s.x,s.x+s.n,greater<int>());Key k=s.key();
 auto it=M[r].find(k);if(it!=M[r].end())return it->second;
 if(localDomFalse(s,r)){M[r][k]=false;return false;}
 if(r<7)return true; // unverified lower states treated optimistically
 Engine e{s,{},{},{},r-1};bool ok=e.start();
 
 return M[r].emplace(k,ok).first->second;
}
void init(){initFour();
 for(int r=0;r<=8;r++)for(int g=1;g<=10;g++){
 int c=1;for(int j=0;j<=r;j++){P[r][g]+=min(g,1<<j)*c;c=c*(r-j)/(j+1);}
 }}
void dump(){
 for(int r=1;r<=8;r++)for(auto [k,t]:moves[r]){
 int n=0;for(Key p=k;p;p>>=12)n++;
 cout<<r<<" "<<n;for(Key v:{k,t})for(int i=n-1;i>=0;i--){int z=(v>>(12*i))&4095;cout<<" "<<(z>>8)<<" "<<(z&255);}cout<<"\n";
 }}

set<pair<int,Key>> saved;
void exporttree(S s,int r){
 int count=0;
 for(int i=0;i<s.n;i++){int a=s.x[i]>>8,b=s.x[i]&255;count+=a*b;if(a>b)s.x[i]=b*256+a;}
 if(count<=1)return;
 assert(r>0);
 sort(s.x,s.x+s.n,greater<int>());Key key=s.key();
 if(!saved.emplace(r,key).second)return;
 Engine e{s,{},{},{},r-1};
 if(!e.start()){cerr<<"export failed "<<r<<endl;exit(2);}
 moves[r][key]=e.t;
 exporttree(e.A,r-1);exporttree(e.B,r-1);exporttree(e.C,r-1);
}

int run_main(int argc,char**argv){init();{ifstream f(argv[3],ios::binary);unsigned char r;uint64_t l,h;size_t n=0;while(f.read((char*)&r,1)&&f.read((char*)&l,8)&&f.read((char*)&h,8)){if(r>=7)continue;Key k=(Key(h)<<64)|l;M[r][k]=false;if(r==6)domkeys6.push_back(k);n++;}cerr<<"PROVEN LOWER "<<n<<endl;}initDom7();{ifstream f("paircaps-dec25.tsv");int r,a,c,b,d,ct[7]={};while(f>>r>>a>>c>>b>>d){assert(3<=r&&r<=6&&a>=1&&c>=1&&a+c<=10&&b>=1&&b<=U[r][a]&&d>=0&&d<=U[r][c]);paircap[r][a][c][b]=d;ct[r]++;}for(int r=3;r<=6;r++){int n=0;for(int a=1;a<10;a++)for(int c=1;c<=10-a;c++)n+=U[r][a];assert(ct[r]==n);pairready[r]=true;}}loadtriple();

int shard=atoi(argv[1]),shards=atoi(argv[2]);string res=argv[4];set<int> old;
{ifstream f(res);int id,ok;while(f>>id>>ok){assert(ok==0);old.insert(id);}}
ofstream out(res,ios::app);ifstream f("minimal-complete.qcache",ios::binary);
unsigned char r;uint64_t l,h;int index=0,ct=0;
while(f.read((char*)&r,1)&&f.read((char*)&l,8)&&f.read((char*)&h,8)){
 if(r!=7)continue;int id=index++;if(id%shards!=shard||old.count(id))continue;
 Key k=(Key(h)<<64)|l;S s;for(Key p=k;p;p>>=12){int z=p&4095;s.add(z>>8,z&255);}
 if(solve(s,7)){cerr<<"NOT_PROVED "<<id<<endl;continue;}
 out<<id<<" 0"<<endl;ct++;if(ct%100==0)cerr<<"NEW "<<ct<<endl;
}
cerr<<"FINISHED "<<ct<<endl;return 0;
}
int main(int argc,char** argv){signal(SIGTERM,stop_handler);signal(SIGINT,stop_handler);try{return run_main(argc,argv);}catch(const StopSearch&){return 124;}}
