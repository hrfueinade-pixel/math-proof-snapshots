#include <bits/stdc++.h>
using namespace std;using u128=__uint128_t;using R=pair<int,int>;using S=vector<R>;
const int U7[]={0,128,127,121,116,109,104,97,91,87,82,77};
const int U8[]={0,256,255,248,242,231,225,214,206,198,189,182};
int P[12];
S canon(S v){S t;for(auto [a,b]:v)if(a&&b)t.emplace_back(min(a,b),max(a,b));sort(t.begin(),t.end(),greater<R>());return t;}
bool basic(const S&s){
 vector<int>w;
 for(int i=0;i<(int)s.size();i++){auto[a,b]=s[i];if(a>11||b>U7[a])return false;for(int j=0;j<i;j++){auto[c,d]=s[j];if(a+c>11||min(b,U7[c])+min(d,U7[a])>U8[a+c])return false;}for(int j=0;j<a;j++)w.push_back(b);}
 if(w.size()>11)return false;
 sort(w.begin(),w.end(),greater<int>());int m=0;
 for(int i=0;i<(int)w.size();i++){m+=w[i];if(m>P[i+1])return false;}return true;
}
int prof(const S&s){int k=0;for(auto[a,b]:s)k=k*16+a;return k;}
struct Group{int n,L;vector<S>states;vector<uint64_t>bits;};
map<int,Group>groups;
void init(){
 for(int g=1;g<=11;g++){int c=1;for(int j=0;j<=7;j++){P[g]+=c*min(g,1<<j);c=c*(7-j)/(j+1);}}
 ifstream f("claims419.qcache",ios::binary);unsigned char r;uint64_t lo,hi;int count=0,eligible=0;
 while(f.read((char*)&r,1)&&f.read((char*)&lo,8)&&f.read((char*)&hi,8)){
  if(r!=7)continue;count++;u128 k=(u128(hi)<<64)|lo;S s;for(;k;k>>=12){int z=k&4095;s.emplace_back(z>>8,z&255);}s=canon(s);assert(s.size()&&s.size()<=10);if(s.size()>4||!basic(s))continue;
  groups[prof(s)].states.push_back(s);eligible++;
 }
 for(auto&[k,g]:groups){g.n=g.states[0].size();g.L=(g.states.size()+63)/64;g.bits.assign(g.n*129*g.L,0);
  for(int p=0;p<(int)g.states.size();p++)for(int j=0;j<g.n;j++){int w=g.states[p][j].second;assert(w<=128);g.bits[(j*129+w)*g.L+p/64]|=1ull<<(p%64);}
  for(int j=0;j<g.n;j++)for(int w=1;w<=128;w++)for(int l=0;l<g.L;l++)g.bits[(j*129+w)*g.L+l]|=g.bits[(j*129+w-1)*g.L+l];
 }
 cout<<"Loaded "<<count<<" prior r7 claims, "<<eligible<<" eligible "<<groups.size()<<" profiles"<<endl;
}
S lastWitness;
bool query(S t){
 if(t.empty())return false;sort(t.begin(),t.end(),greater<R>());auto it=groups.find(prof(t));if(it==groups.end())return false;auto&g=it->second;
 for(int l=0;l<g.L;l++){uint64_t m=~0ull;for(int j=0;j<g.n;j++)m&=g.bits[(j*129+t[j].second)*g.L+l];if(m){
   auto&s=g.states[l*64+__builtin_ctzll(m)];
   // Verify actual componentwise domination as a guard against index errors.
   assert(s.size()==t.size());for(int j=0;j<(int)s.size();j++)assert(s[j].first==t[j].first&&s[j].second<=t[j].second);
   lastWitness=s;return true;
  }}
 return false;
}
bool recurse(const S&s,S&t,int i){
 if(i==(int)s.size())return query(t);
 auto[a,b]=s[i];
 t.emplace_back(a,b);if(recurse(s,t,i+1))return true;t.pop_back();
 for(int h=a-1;h>=1;h--){t.emplace_back(h,b);if(recurse(s,t,i+1))return true;t.pop_back();}
 return recurse(s,t,i+1);
}
map<S,pair<bool,S>> cache;
bool inherited(const S&s){auto it=cache.find(s);if(it!=cache.end()){lastWitness=it->second.second;return it->second.first;}S t;lastWitness.clear();bool b=recurse(s,t,0);cache[s]={b,lastWitness};return b;}
int main(int argc,char**argv){init();int W=atoi(argv[1]),rows=argc>2?atoi(argv[2]):11;int optH=argc>3?atoi(argv[3]):-1;long long totalBasic=0,totalInherited=0,totalMiss=0;int roots=0,closed=0;ofstream cert("witness-"+to_string(rows)+"-"+to_string(W)+".txt");ofstream miss("missing-"+to_string(rows)+"-"+to_string(W)+".txt");
for(int h=0;h<=rows/2;h++){
 if(optH>=0&&h!=optH)continue;int H=rows-h,J=h;
 for(int x=0;x<=W;x++){
  if(H==J&&x<W-x)continue;int y=W-x;if(x>U8[H]||y>U8[H]||(J&&(x>U8[J]||y>U8[J])))continue;
  roots++;long long b0=0,b1=0,b2=0;
  for(int a=0;a<=H/2;a++)for(int b=max(0,x-U7[H-a]);b<=min(x,U7[H-a]);b++)
  for(int c=0;c<=J;c++)for(int d=max(0,y-U7[max(c,J-c)]);d<=min(y,U7[max(c,J-c)]);d++){
    S A=canon({{H-a,x-b},{J-c,y-d}}),B=canon({{H-a,b},{a,x-b},{J-c,d},{c,y-d}}),C=canon({{a,b},{c,d}});
    if(!basic(A)||!basic(B)||!basic(C)){b0++;continue;}
    if(inherited(A)||inherited(C)||inherited(B)){b1++;assert(!lastWitness.empty());cert<<h<<" "<<x<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<" : ";for(auto p:lastWitness)cert<<p.first<<","<<p.second<<" ";cert<<"\n";continue;}
    b2++;miss<<h<<" "<<x<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<" : ";for(auto p:B)miss<<p.first<<","<<p.second<<" ";miss<<"\n";
  }
  totalBasic+=b0;totalInherited+=b1;totalMiss+=b2;if(!b2)closed++;
  cout<<h<<" "<<x<<" "<<b0<<" "<<b1<<" "<<b2<<endl;
 }
}
cout<<"TOTAL roots "<<roots<<" closed "<<closed<<" basic "<<totalBasic<<" inherited "<<totalInherited<<" missing "<<totalMiss<<" unique cache "<<cache.size()<<endl;
}
