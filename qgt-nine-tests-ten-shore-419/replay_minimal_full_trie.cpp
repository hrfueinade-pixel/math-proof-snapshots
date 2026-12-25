#include <bits/stdc++.h>
using namespace std;
using Key=__uint128_t;
struct Hash{size_t operator()(Key k)const{return (uint64_t)k+0x9e3779b97f4a7c15ULL*(uint64_t)(k>>64);}};
unordered_map<Key,bool,Hash>M[9];
map<Key,Key> moves[9];
int U[][11]={{0,1,1,1,1,1,1,1,1,1,1},{0,2,2,2,2,2,2,2,2,2,2},{0,4,3,2,1,0,0,0,0,0,0},{0,8,7,5,4,3,2,2,1,0,0},{0,16,15,12,10,9,7,6,5,5,4},{0,32,31,27,24,22,19,17,15,14,12},{0,64,63,58,54,50,46,42,38,36,33},{0,128,127,121,116,109,104,97,91,87,82},{0,256,255,248,242,231,225,214,206,198,189}};
int P[9][11];int targetLevel=6;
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
 bool good(int r)const{
  for(int i=0;i<n;i++){
   int a=x[i]>>8,b=x[i]&255;if(b>U[r][a])return false;
   if(r>=3&&r<8)for(int j=0;j<i;j++){
    int c=x[j]>>8,d=x[j]&255;
    if(min(b,U[r][c])+min(d,U[r][a])>U[r+1][a+c])return false;
   }
  }
  return room(r,0)>=0;
 }
};
bool solve(S s,int r);
struct Engine{
 S s,A,B,C;int r;Key t=0;
 bool go(int i){
  int h=s.x[i]>>8,w=s.x[i]&255;
  if(h==1){
   int q=s.n-i,load=0;
   int ca[11],cc[11];
   ca[0]=cc[0]=0;
   for(int j=1;j<=q;j++){
    load+=s.x[i+j-1]&255;
    ca[j]=A.room(r,j);cc[j]=C.room(r,j);
    int mx=0;for(int k=0;k<=j;k++)mx=max(mx,ca[k]+cc[j-k]);
    if(load>mx+B.room(r,j))return false;
   }
  }
  for(int a=0;a<=(i?h:h/2);a++){
   int cap=U[r][max(a,h-a)],lo=max(0,w-cap),hi=min(w,cap);
   if(h==1){
    int lim=(a?C:A).room(r,1);
    if(a)hi=min(hi,lim);else lo=max(lo,w-lim);
   }
   // Necessary capacity of every subset of rows within each new block.
   // This shrinks only the legal column-count interval; it is not a solver oracle.
   auto floordiv=[](int x,int y){return x>=0?x/y:-((-x+y-1)/y);};
   auto ceildiv=[&](int x,int y){return -floordiv(-x,y);};
   for(int k=1;k<=h-a;k++)lo=max(lo,w-floordiv(A.room(r,k),k));
   for(int k=1;k<=a;k++)hi=min(hi,floordiv(C.room(r,k),k));
   for(int k=0;k<=h-a;k++)for(int l=0;l<=a;l++)if(k+l){
    int rhs=B.room(r,k+l)-l*w;
    if(k>l)hi=min(hi,floordiv(rhs,k-l));else if(k<l)lo=max(lo,ceildiv(-rhs,l-k));else if(rhs<0)lo=hi+1;
   }
   if(lo>hi)continue;
   int na=A.n,nb=B.n,nc=C.n;
   auto pure=[&](int b){A.add(h-a,w-b);C.add(a,b);bool ok=solve(A,r)&&solve(C,r);A.n=na;C.n=nc;return ok;};
   for(int l=lo;l<=hi;l++){
    int b=2*a<=h?l:lo+hi-l;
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

// Independent replay may use any earlier *verified* negative substate.
// This checks only three immediate deletion neighbours of each rectangle;
// no unchecked heuristic may reject a state.
bool knownSmallerBad(S s,int r){
 if(r<4||r>7||s.n<2)return false;
 for(int i=0;i<s.n;i++){
  int h=s.x[i]>>8,w=s.x[i]&255;
  for(int mode=0;mode<3;mode++){
   S t;int a=h,b=w;if(mode==0)b=0;else if(mode==1)a--;else b--;
   if(a<0||b<0)continue;
   for(int j=0;j<s.n;j++)if(j!=i)t.add(s.x[j]>>8,s.x[j]&255);
   if(a&&b)t.add(min(a,b),max(a,b));if(!t.n)continue;
   sort(t.x,t.x+t.n,greater<int>());auto it=M[r].find(t.key());if(it!=M[r].end()&&!it->second)return true;
  }
 }return false;
}

// Exact same-height-profile dominance of earlier verified minima.
// The trie is an index, not a new logical premise: every leaf comes
// from a minimum at a strictly smaller, already fully checked depth.
struct TrieNode {vector<pair<int,int>> e;};
vector<TrieNode> trie[8];unordered_map<uint64_t,int> roots[8];uint64_t trieHits=0;
uint64_t profile(const S& s){uint64_t p=0;for(int i=0;i<s.n;i++)p=p*16+(s.x[i]>>8);return p;}
void initTrie(const char*fn,int target){
 ifstream f(fn,ios::binary);unsigned char r;uint64_t l,h;size_t total=0;
 while(f.read((char*)&r,1)&&f.read((char*)&l,8)&&f.read((char*)&h,8)){if(r>=target)continue;Key k=(Key(h)<<64)|l;S s;for(Key p=k;p;p>>=12){int z=p&4095;s.add(z>>8,z&255);}sort(s.x,s.x+s.n,greater<int>());auto key=profile(s);int t;
  auto it=roots[r].find(key);if(it==roots[r].end()){t=trie[r].size();trie[r].push_back({});roots[r][key]=t;}else t=it->second;
  for(int i=0;i<s.n;i++){int w=s.x[i]&255,next=-1;for(auto [v,j]:trie[r][t].e)if(v==w){next=j;break;}if(next<0){next=trie[r].size();trie[r].push_back({});trie[r][t].e.push_back({w,next});}t=next;}total++;
 }
 for(int r=4;r<target;r++)for(auto&v:trie[r])sort(v.e.begin(),v.e.end());
 cerr<<"VERIFIED_TRIE "<<total<<endl;
}
bool trieRec(int r,int t,const S&s,int i){if(i==s.n)return true;for(auto [w,j]:trie[r][t].e){if(w>(s.x[i]&255))break;if(trieRec(r,j,s,i+1))return true;}return false;}
bool trieBad(S s,int r){if(r<4||r>=targetLevel)return false;auto it=roots[r].find(profile(s));if(it==roots[r].end())return false;if(trieRec(r,it->second,s,0)){trieHits++;return true;}return false;}
bool solve(S s,int r){
 if(!s.n||!r||s.n==1)return s.good(r);
 if(!s.good(r))return false;
 for(int i=0;i<s.n;i++){int a=s.x[i]>>8,b=s.x[i]&255;if(a>b)s.x[i]=b*256+a;}
 sort(s.x,s.x+s.n,greater<int>());Key k=s.key();
 auto it=M[r].find(k);if(it!=M[r].end())return it->second;
 if(trieBad(s,r)||knownSmallerBad(s,r)){M[r][k]=false;return false;}

 Engine e{s,{},{},{},r-1};bool ok=e.go(0);
 
 return M[r].emplace(k,ok).first->second;
}
void init(){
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
 if(!e.go(0)){cerr<<"export failed "<<r<<endl;exit(2);}
 moves[r][key]=e.t;
 exporttree(e.A,r-1);exporttree(e.B,r-1);exporttree(e.C,r-1);
}


int main(int argc,char**argv){
 init();int target=atoi(argv[2]),shard=atoi(argv[3]),shards=atoi(argv[4]);targetLevel=target;
 // Only prior depth claims are loaded, after the entire prior level was
 // independently verified up to monotonic deletion. No target claims trusted.
 ifstream base(argv[5],ios::binary);unsigned char r;uint64_t l,h;size_t loaded=0;
 while(base.read((char*)&r,1)&&base.read((char*)&l,8)&&base.read((char*)&h,8)){if(r<target){M[r][(Key(h)<<64)|l]=false;loaded++;}}
 cerr<<"LOADED_VERIFIED_LOWER "<<loaded<<endl;initTrie(argv[1],target);
 string res=argv[6];unordered_map<int,int>old;{ifstream f(res);int id,ok;while(f>>id>>ok)old[id]=ok;}
 ofstream out(res,ios::app);ifstream f(argv[1],ios::binary);int index=0,ct=0,np=0;
 while(f.read((char*)&r,1)&&f.read((char*)&l,8)&&f.read((char*)&h,8)){
  if(r!=target)continue;int id=index++;if(id%shards!=shard)continue;
  if(old.count(id)){if(old[id]==0)ct++;else np++;continue;}
  Key k=(Key(h)<<64)|l;S s;for(Key p=k;p;p>>=12){int z=p&4095;s.add(z>>8,z&255);}bool yes=solve(s,r);if(!yes)out<<id<<" "<<yes<<endl;
  if(yes){np++;cerr<<"NOT_PROVED "<<target<<" "<<id;for(int i=0;i<s.n;i++)cerr<<" "<<(s.x[i]>>8)<<","<<(s.x[i]&255);cerr<<endl;}
  else ct++;
  if((ct+np)%1000==0)cerr<<"VERIFIED "<<target<<" "<<shard<<" "<<ct<<" "<<np<<endl;
 }
 cerr<<"FINISHED "<<target<<" "<<shard<<" "<<ct<<" NOT_PROVED "<<np<<" OF "<<(index+shards-1-shard)/shards<<endl;return 0;
}
