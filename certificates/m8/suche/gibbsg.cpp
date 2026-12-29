// Local search (heat bath with decreasing temperature) for drawings of K_{m,n} on three pages with few crossings, m <= 9, with vertices of the second part only in the given gaps.
// A vertex in gap g lies between a_(g-1) and a_g. Two vertices in the same gap have the smaller cost of the two orders.
// Call: gibbsg m n seconds seed gaps [first temperature] [last temperature] [steps per round], for example gibbsg 8 16 14 1 04. Prints the best list of types (gap, pages),
// the number of rounds and how many rounds reached this number of crossings.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <chrono>
using namespace std;
int M,P; static uint16_t mask_[20000][3]; static uint8_t dig[20000][9]; static int before_[9][9],after_[9][9];
static inline int cr_dir(int g,int f,int h,int k){int c=0;int dh=(h-g+M)%M;for(int i=0;i<M;i++){int p=dig[f][i];int di=(i-g+M)%M;c+=__builtin_popcount((di<dh?before_[g][i]:after_[g][i])&mask_[k][p]);}return c;}
int main(int argc,char**argv){
  M=atoi(argv[1]);int n=atoi(argv[2]);double secs=atof(argv[3]);int seed=atoi(argv[4]);vector<int>ga;for(char*c=argv[5];*c;c++)ga.push_back(*c-'0');double T1=argc>6?atof(argv[6]):1.5,T0=argc>7?atof(argv[7]):0.25;int steps=argc>8?atoi(argv[8]):4000;
  P=1;for(int i=0;i<M;i++)P*=3;
  for(int x=0;x<P;x++){int y=x;for(int i=0;i<3;i++)mask_[x][i]=0;for(int i=0;i<M;i++){dig[x][i]=y%3;mask_[x][y%3]|=1<<i;y/=3;}}
  for(int g=0;g<M;g++)for(int i=0;i<M;i++){int b=0;for(int j=g;j!=i;j=(j+1)%M)b|=1<<j;before_[g][i]=b;int a=0;for(int j=(i+1)%M;j!=g;j=(j+1)%M)a|=1<<j;after_[g][i]=a;}
  mt19937 rng(seed);uniform_real_distribution<double>U(0,1);int G=ga.size();int T=G*P;vector<int>F(T);vector<int>L;long cost=0;
  auto add=[&](int s,int sg){int hi=s/P,h=ga[hi],k=s%P;static int tab[3][512];
    for(int gi=0;gi<G;gi++){int g=ga[gi];int*Fg=&F[gi*P];
      if(g==h){for(int f=0;f<P;f++)Fg[f]+=sg*min(cr_dir(g,f,h,k),cr_dir(h,k,g,f));}
      else{int dh=(h-g+M)%M;for(int p=0;p<3;p++){int w[9];for(int i=0;i<M;i++){int di=(i-g+M)%M;w[i]=__builtin_popcount((di<dh?before_[g][i]:after_[g][i])&mask_[k][p]);}tab[p][0]=0;for(int x=1;x<(1<<M);x++)tab[p][x]=tab[p][x&(x-1)]+w[__builtin_ctz(x)];}
        for(int f=0;f<P;f++)Fg[f]+=sg*(tab[0][mask_[f][0]]+tab[1][mask_[f][1]]+tab[2][mask_[f][2]]);}}};
  auto t0=chrono::steady_clock::now();auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long gbest=1L<<60;vector<int>gb;int rounds=0,hit=0;
  while(el()<secs){rounds++;fill(F.begin(),F.end(),0);L.clear();cost=0;for(int i=0;i<n;i++){int t=rng()%T;cost+=F[t];L.push_back(t);add(t,1);}
    long rb=1L<<60;
    for(int st=0;st<steps&&el()<secs;st++){double Te=T1*pow(T0/T1,(double)st/steps);int i=rng()%n;int t=L[i];add(t,-1);cost-=F[t];
      int mn=1<<30;for(int x=0;x<T;x++)mn=min(mn,F[x]);static double ex[4096];for(int d=0;d<4096;d++)ex[d]=exp(-d/Te);
      double Z=0;for(int x=0;x<T;x++){int d=F[x]-mn;if(d<60)Z+=ex[d];}
      double r=U(rng)*Z;int c=-1;for(int x=0;x<T;x++){int d=F[x]-mn;if(d<60){r-=ex[d];if(r<=0){c=x;break;}}}if(c<0)for(int x=0;x<T;x++)if(F[x]==mn){c=x;break;}
      L[i]=c;cost+=F[c];add(c,1);if(cost<rb)rb=cost;if(cost<gbest){gbest=cost;gb=L;hit=0;}}
    if(rb==gbest)hit++;}
  sort(gb.begin(),gb.end());printf("{\"m\": %d, \"n\": %d, \"crossings\": %ld, \"rounds\": %d, \"hit\": %d, \"types\": [",M,n,gbest,rounds,hit);
  for(size_t i=0;i<gb.size();i++){printf("%s[%d, \"",i?", ":"",ga[gb[i]/P]);for(int j=0;j<M;j++)printf("%d",dig[gb[i]%P][j]);printf("\"]");}printf("]}\n");
}
