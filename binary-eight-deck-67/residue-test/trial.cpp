#include <bits/stdc++.h>
using namespace std; using U=__uint128_t;
struct Hash{size_t operator()(U x)const{uint64_t a=x,b=x>>64;a^=b*0x9e3779b97f4a7c15ULL;a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}};
const int C[4][17][7]={
#include "labels.inc"
}; const int L[17][3]=
#include "labs.inc"
; const int F[4][17][3]={
#include "forecast.inc"
};
U mask=0;
U add(U a,U b){return (a+b)&mask;}
U neg(U a){return ((mask+(mask/2047))-a)&mask;}
U get(int r,int j){U q=0;for(int k=0;k<7;k++)q|=U(C[r][j][k])<<(12*k);return q;}
const int R[17][2]=
#include "residue.inc"
;
uint64_t fm=(524287ULL)|(524287ULL<<20)|(131071ULL<<40);
uint64_t fbase=(524288ULL)|(524288ULL<<20)|(131072ULL<<40);
uint64_t fadd(uint64_t a,uint64_t b){return (a+b)&fm;}
uint64_t fneg(uint64_t a){return (fbase-a)&fm;}
uint64_t fg(int r,int j){return uint64_t(F[r][j][0])|(uint64_t(F[r][j][1])<<20)|(uint64_t(F[r][j][2])<<40);}
const uint64_t lowmask=32767ULL|(32767ULL<<20)|(32767ULL<<40);
int high(uint64_t f){return (((f>>15)&15)<<6)|(((f>>35)&15)<<2)|((f>>55)&3);}
int wadd(int a,int b){return ((((a>>6)+(b>>6))&15)<<6)|(((((a>>2)&15)+((b>>2)&15))&15)<<2)|((a+b)&3);}
const uint64_t weights[67]=
#include "hashweights.inc"
;
struct Entry{uint64_t hash;uint32_t code;};
using V=vector<Entry>;
struct Group{uint32_t own=2048;uint64_t low=0;unordered_map<int,V> h;};
using GMap=unordered_map<U,Group,Hash>;

static uint32_t p3[18]={1}; int pos(int r,int j){return 4*j+2*(r%2)+r/2;}
struct Piece{U k=0;uint64_t f=0,h=0;uint32_t code=0;int a=0,b=0,e=0,u=0,v=0;};
Piece append(Piece x,int s,int j,int d){
 if(!d)return x;
 x.k=add(x.k,d>0?get(s,j):neg(get(s,j)));
 x.f=fadd(x.f,d>0?fg(s,j):fneg(fg(s,j)));
 x.h+=d*weights[pos(s,j)];x.code+=(d>0?1:2)*p3[j];
 x.a+=d*L[j][0];x.b+=d*L[j][1];x.e+=d*L[j][2];
 x.u+=d*R[j][0];x.v+=d*R[j][1];return x;
}
int idx(int u,int v){return ((u&127)<<3)|(v&7);}
int dictionary[6561][8];
GMap quarter(int s,int c){
 vector<Piece> B[1024];GMap g;size_t n=0;
 for(auto &w:dictionary){
  Piece y;for(int j=0;j<8;j++)y=append(y,s,8+j,w[j]);
  B[idx(y.u,y.v)].push_back(y);
 }
 for(auto &w:dictionary){
  if(s==0&&w[0]!=1)continue;
  Piece base;for(int j=0;j<8;j++)base=append(base,s,j,w[j]);
  for(int d=s==3?0:-1;d<=(s==3?0:1);d++){
   Piece x=append(base,s,16,d);
   for(const auto& y:B[idx(8*c-x.u,4*c-x.v)]){
    int a=(x.a+y.a)&255,b=(x.b+y.b)&255,e=(x.e+y.e)&63;
    assert(a==16*c&&!(b%16)&&!(e%16));
    uint32_t own=c*64+b/16*4+e/16;
    auto &z=g[add(x.k,y.k)];uint64_t f=fadd(x.f,y.f);
    assert(z.own==2048||(z.own==own&&z.low==(f&lowmask)));
    z.own=own;z.low=f&lowmask;z.h[high(f)].push_back({x.h+y.h,x.code+y.code});n++;
   }
  }
 }
 cerr<<" "<<n;return g;
}
struct Rect{const V *a,*b;};
using Routes=unordered_map<int,vector<Rect>>;
Routes pairjoin(GMap &a,GMap &b){
 Routes out;uint64_t total=0,loops=0;size_t keys=0;
 for(auto &[k,x]:a){auto it=b.find(neg(k)); if(it==b.end())continue;auto&y=it->second;keys++;
   auto lo=fadd(x.low,y.low);
   if(lo&lowmask){cerr<<"nonintegral forecast"<<endl;exit(3);}
   int carry=high(lo);
   for(auto &[u,v]:x.h)for(auto &[p,q]:y.h){int t=wadd(wadd(u,p),carry);uint64_t n=uint64_t(v.size())*q.size();out[x.own*1024+t].push_back({&v,&q});total+=n;loops++;}
 }
 if(false)cerr<<"pair total "<<total<<" routes "<<out.size()<<" exact keys "<<keys<<" histogram-product loops "<<loops<<endl;return out;
}
struct Record{uint64_t hash;uint32_t a,b;};
vector<Record> materialize(const vector<Rect>& r,bool negative){
 size_t n=0;for(auto x:r)n+=x.a->size()*x.b->size();
 vector<Record> out;out.reserve(n);
 for(auto x:r)for(auto a:*x.a)for(auto b:*x.b)out.push_back({negative?0-a.hash-b.hash:a.hash+b.hash,a.code,b.code});
 sort(out.begin(),out.end(),[](auto a,auto b){return a.hash<b.hash;});return out;
}
uint64_t binom[67][8];
bool exact(Record e, Record o){
 int d[67]={};uint32_t codes[4]={e.a,e.b,o.a,o.b};
 for(int r=0;r<4;r++)for(int j=0;pos(r,j)<67;j++){int v=codes[r]%3;codes[r]/=3;d[pos(r,j)]=(v==2?-1:v);}
 if(d[0]!=1){cerr<<"bad normalization";exit(4);}
 for(int k=0;k<8;k++){int64_t s=0;for(int i=k;i<67;i++)s+=int64_t(binom[i][k])*d[i];if(s)return false;}
 return true;
}
int main(){
 for(int i=1;i<=17;i++)p3[i]=p3[i-1]*3;
 for(int i=0;i<67;i++){binom[i][0]=1;for(int j=1;j<=7&&j<=i;j++)binom[i][j]=binom[i-1][j]+binom[i-1][j-1];}
 for(int i=0;i<7;i++)mask|=U(2047)<<(12*i);

 for(int i=0;i<6561;i++)for(int j=0;j<8;j++){int d=i/p3[j]%3;dictionary[i][j]=d==2?-1:d;}
 ofstream out("primitive-census.txt");ofstream stats("routes.csv");
 stats<<"c,own,opp,even,odd,matched\n";
 for(int c=0;c<16;c++){
 cerr<<"branch "<<c<<" factors";
 auto A=quarter(0,c),B=quarter(1,c),C=quarter(2,c),D=quarter(3,c);
 cerr<<endl;
 auto E=pairjoin(A,B),O=pairjoin(C,D);
 uint64_t e=0,o=0,rects=0,maxe=0,maxo=0,matches=0,valid=0;size_t shared=0;
 auto start=chrono::steady_clock::now();
 for(auto &[k,v]:E){auto it=O.find((k%1024)*1024+k/1024);if(it==O.end())continue;shared++;rects+=v.size()+it->second.size();
   uint64_t last=valid;assert(k/65536==c&&(k%1024)/64==c);
   auto x=materialize(v,false),y=materialize(it->second,true);
   e+=x.size();o+=y.size();maxe=max<uint64_t>(maxe,x.size());maxo=max<uint64_t>(maxo,y.size());
   size_t i=0,j=0;while(i<x.size()&&j<y.size()){
    if(x[i].hash<y[j].hash)i++;else if(y[j].hash<x[i].hash)j++;else{
       size_t i0=i,j0=j;while(i<x.size()&&x[i].hash==x[i0].hash)i++;while(j<y.size()&&y[j].hash==y[j0].hash)j++;
       matches+=(i-i0)*(j-j0);
       for(size_t m=i0;m<i;m++)for(size_t n=j0;n<j;n++)if(exact(x[m],y[n])){
         valid++;out<<x[m].a<<" "<<x[m].b<<" "<<y[n].a<<" "<<y[n].b<<"\n";
       }
    }
   }
   stats<<c<<","<<k/1024<<","<<k%1024<<","<<x.size()<<","<<y.size()<<","<<valid-last<<"\n";
   if(k==0){
    ofstream t("heavy.dat");for(auto side:{&v,&it->second}){t<<side->size()<<"\n";for(auto rr:*side){for(auto aa:{rr.a,rr.b}){t<<aa->size();for(auto x:*aa)t<<" "<<x.hash;t<<"\n";}}}
   }
   if(false)cerr<<"shared "<<shared<<" materialized "<<e+o<<" valid "<<valid<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"c "<<c<<" shared routes "<<shared<<" rectangles "<<rects<<" even records "<<e<<" odd records "<<o<<" max even group "<<maxe<<" max odd group "<<maxo<<" hash matches "<<matches<<" exact first-moment masks "<<valid<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
}
