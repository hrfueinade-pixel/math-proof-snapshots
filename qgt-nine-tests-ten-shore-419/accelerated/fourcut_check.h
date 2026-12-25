#include "fourcut_data.h"
struct FourGroup{int r; array<int,4> h; vector<uint8_t> cap;};
static vector<FourGroup> fourgroups[9];
static constexpr int FB=65;
static int fidx(int a,int b,int c){return (a*FB+b)*FB+c;}
static uint64_t fourhits=0;
static void initFour(){
 for(auto &p:fourdata){int r=p[0];array<int,4> h{p[1],p[2],p[3],p[4]};auto &v=fourgroups[r];auto it=find_if(v.begin(),v.end(),[&](auto& g){return g.h==h;});if(it==v.end()){v.push_back({r,h,vector<uint8_t>(FB*FB*FB,255)});it=prev(v.end());}auto j=fidx(p[5],p[6],p[7]);it->cap[j]=min(it->cap[j],uint8_t(p[8]));}
 for(auto &v:fourgroups)for(auto &g:v)for(int a=0;a<FB;a++)for(int b=0;b<FB;b++)for(int c=0;c<FB;c++){auto &u=g.cap[fidx(a,b,c)];if(a)u=min(u,g.cap[fidx(a-1,b,c)]);if(b)u=min(u,g.cap[fidx(a,b-1,c)]);if(c)u=min(u,g.cap[fidx(a,b,c-1)]);}
}
static bool fourgood(int r,int n,const int*x){
 if(n<4||fourgroups[r].empty())return true;
 int by[11][11],cnt[11]={};for(int i=0;i<n;i++){int a=x[i]>>8,b=x[i]&255;if(a>b)swap(a,b);int j=cnt[a]++;while(j&&by[a][j-1]<b){by[a][j]=by[a][j-1];j--;}by[a][j]=b;}
 for(auto &g:fourgroups[r]){int w[4];bool ok=true;for(int i=0;i<4;){int j=i+1;while(j<4&&g.h[j]==g.h[i])j++;int a=g.h[i],k=j-i;if(cnt[a]<k){ok=false;break;}for(int l=0;l<k;l++)w[i+l]=min(FB-1,by[a][k-1-l]);i=j;}if(ok&&w[3]>=g.cap[fidx(w[0],w[1],w[2])]){fourhits++;return false;}}
 return true;
}
