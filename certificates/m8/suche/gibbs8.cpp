// Local search (heat bath with decreasing temperature) for drawings of K_{8,n} on three pages with few crossings.
// Call: gibbs8 n seconds seed goal [first temperature] [last temperature] [steps per round]. Prints the best list of types (gap, pages).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <chrono>
using namespace std;
const int M=8, P=6561, T=M*P;
static uint8_t mask[P][3], dig[P][M], before_[M][M], after_[M][M];
static inline int cr_dir(int g,int f,int h,int k){
  int c=0; int dh=(h-g+M)%M;
  for(int i=0;i<M;i++){ int p=dig[f][i]; int di=(i-g+M)%M;
    c+=__builtin_popcount((di<dh?before_[g][i]:after_[g][i])&mask[k][p]); }
  return c;
}
static inline int cr(int s,int t){ int g=s/P,f=s%P,h=t/P,k=t%P; if(g!=h) return cr_dir(g,f,h,k); return min(cr_dir(g,f,h,k),cr_dir(h,k,g,f)); }
int main(int argc,char**argv){
  int n=atoi(argv[1]); double secs=atof(argv[2]); int seed=atoi(argv[3]); int goal=atoi(argv[4]); double T1=argc>5?atof(argv[5]):1.5,T0=argc>6?atof(argv[6]):0.25; int steps=argc>7?atoi(argv[7]):4000;
  for(int x=0;x<P;x++){int y=x; for(int i=0;i<3;i++)mask[x][i]=0; for(int i=0;i<M;i++){dig[x][i]=y%3; mask[x][y%3]|=1<<i; y/=3;}}
  for(int g=0;g<M;g++)for(int i=0;i<M;i++){ int b=0; for(int j=g;j!=i;j=(j+1)%M) b|=1<<j; before_[g][i]=b; int a=0; for(int j=(i+1)%M;j!=g;j=(j+1)%M) a|=1<<j; after_[g][i]=a; }
  mt19937 rng(seed); uniform_real_distribution<double> U(0,1);
  vector<int> F(T); vector<int> L; long cost=0;
  auto add=[&](int s,int sg){ int h=s/P,k=s%P;
    static uint8_t tab[3][256];
    for(int g=0;g<M;g++){ int*Fg=&F[g*P];
      if(g==h){ for(int f=0;f<P;f++) Fg[f]+=sg*min(cr_dir(g,f,h,k),cr_dir(h,k,g,f)); }
      else { int dh=(h-g+M)%M; for(int p=0;p<3;p++){ int w[8]; for(int i=0;i<M;i++){int di=(i-g+M)%M; w[i]=__builtin_popcount((di<dh?before_[g][i]:after_[g][i])&mask[k][p]);} tab[p][0]=0; for(int x=1;x<256;x++) tab[p][x]=tab[p][x&(x-1)]+w[__builtin_ctz(x)]; }
        for(int f=0;f<P;f++) Fg[f]+=sg*(tab[0][mask[f][0]]+tab[1][mask[f][1]]+tab[2][mask[f][2]]); }
    } };
  auto t0=chrono::steady_clock::now();
  auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long gbest=1L<<60; vector<int> gb; int rounds=0;
  while(el()<secs && gbest>goal){ rounds++;
    fill(F.begin(),F.end(),0); L.clear(); cost=0; for(int i=0;i<n;i++){int t=rng()%T; cost+=F[t]; L.push_back(t); add(t,1);} 
    long rb=1L<<60;
    for(int st=0;st<steps && el()<secs;st++){ double Te=T1*pow(T0/T1,(double)st/steps);
      int i=rng()%n; int t=L[i]; add(t,-1); cost-=F[t];
      int mn=1<<30; for(int x=0;x<T;x++) mn=min(mn,F[x]);
      static double ex[4096]; for(int d=0;d<4096;d++) ex[d]=exp(-d/Te);
      double Z=0; for(int x=0;x<T;x++) {int d=F[x]-mn; if(d<60) Z+=ex[d];}
      double r=U(rng)*Z; int c=-1; for(int x=0;x<T;x++){int d=F[x]-mn; if(d<60){ r-=ex[d]; if(r<=0){c=x;break;} }} if(c<0){for(int x=0;x<T;x++) if(F[x]==mn){c=x;break;}}
      L[i]=c; cost+=F[c]; add(c,1);
      if(cost<rb) rb=cost;
      if(cost<gbest){gbest=cost; gb=L; if(gbest<=goal) break;}
    }
    fprintf(stderr,"n=%d seed=%d round %d: end %ld, best of round %ld, best %ld, %.0f s\n",n,seed,rounds,cost,rb,gbest,el());
  }
  sort(gb.begin(),gb.end());
  printf("{\"n\": %d, \"crossings\": %ld, \"types\": [",n,gbest);
  for(size_t i=0;i<gb.size();i++){ printf("%s[%d, \"",i?", ":"",gb[i]/P); for(int j=0;j<M;j++) printf("%d",dig[gb[i]%P][j]); printf("\"]"); }
  printf("]}\n");
}
