// Heat-bath annealing for drawings of K_{m,n} on K pages (compile with -DK=4 for four pages). It starts from the construction of de Klerk, Pasechnik and Salazar:
// remove a vertex, reinsert it with exact heat-bath probabilities over (gap, pages). Same method as ../stable/search/nsearch.cpp.
// Call: ksearch m n seconds seed T1 T0 steps_per_vertex (used: T1 = 1.2, T0 = 0.2, 100 steps per vertex)
// Output: m n K crossings | the vertices in the order of the spine, a or b followed by the pages of the edges to the a-vertices
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <chrono>
#include <algorithm>
#include <cstring>
using namespace std;
#ifndef K
#define K 4
#endif
const int MAXV=160;
int m,n,N; int ord_[MAXV]; int pos_[MAXV]; unsigned char pg[MAXV][MAXV]; // vertices 0..m-1 = a, m..m+n-1 = b
static inline bool isA(int v){return v<m;}
long total(){ long c=0; for(int i=0;i<N;i++)pos_[ord_[i]]=i;
  for(int s=0;s<m;s++)for(int t=s+1;t<m;t++)for(int v=m;v<N;v++)for(int w=m;w<N;w++) if(v!=w && pg[s][v]==pg[t][w]){ int a=pos_[s],b=pos_[v],x=pos_[t],y=pos_[w]; if(a>b)swap(a,b); bool ix=a<x&&x<b, iy=a<y&&y<b; if(ix!=iy)c++; } return c; }
int main(int argc,char**argv){
  m=atoi(argv[1]);n=atoi(argv[2]);double secs=atof(argv[3]);int seed=atoi(argv[4]);double T1=argc>5?atof(argv[5]):1.2,T0=argc>6?atof(argv[6]):0.2;int spv=argc>7?atoi(argv[7]):100;N=m+n;
  mt19937 rng(seed); uniform_real_distribution<double> U(0,1);
  auto t0=chrono::steady_clock::now(); auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long gbest=1L<<60; int bo[MAXV]; static unsigned char bp[MAXV][MAXV]; int rounds=0; vector<long> hist;
  auto half=[&](int v){int q=v/K,r=v%K;return (long)r*(q+1)*q/2+(long)(K-r)*q*(q-1)/2;}; long Um=half(m)*half(n);
  static int cost[MAXV][MAXV][K];
  while(el()<secs){ rounds++;
    { int sa[K],sb[K]; for(int i=0;i<K;i++){sa[i]=m/K;sb[i]=n/K;} int o1=rng()%K,o2=rng()%K; for(int i=0;i<m%K;i++)sa[(o1+i)%K]++; for(int i=0;i<n%K;i++)sb[(o2+i)%K]++;
      if(rng()%2==0){ int i=rng()%K,j=rng()%K; if(sa[j]>0){sa[i]++; sa[j]--;} } if(rng()%2==0){ int i=rng()%K,j=rng()%K; if(sb[j]>0){sb[i]++; sb[j]--;} }
      int gA[MAXV],gB[MAXV]; int na=0,nb0=m,k=0; for(int g=0;g<K;g++){ for(int i=0;i<sb[g];i++){ gB[nb0]=g; ord_[k++]=nb0++; } for(int i=0;i<sa[g];i++){ gA[na]=g; ord_[k++]=na++; } }
      for(int s=0;s<m;s++)for(int v=m;v<N;v++)pg[s][v]=pg[v][s]=(gA[s]+gB[v])%K; }
    long c=total(), rb=c; double T1r=T1*(0.4+0.6*U(rng)); long steps=(long)spv*N;
    for(long st=0;st<steps;st++){ double Te=T1r*pow(T0/T1r,(double)st/steps);
      int x=rng()%N; int L[MAXV],k=0; int px=-1; for(int i=0;i<N;i++) if(ord_[i]!=x) L[k++]=ord_[i]; else px=i; int R=N-1;
      // old cost: gap px (before L[px]) 
      // for every neighbour s: sweep the gap around the circle starting just after s
      for(int i=0;i<R;i++)pos_[L[i]]=i;
      int nb=0; int nbl[MAXV];
      for(int i=0;i<R;i++){ int s=L[i]; if(isA(s)==isA(x)) continue; nbl[nb]=s; int cur[K]={0};
        // gap index g = position before L[g], g in 0..R-1. gap right after s is (i+1)%R
        static bool in[MAXV]; memset(in,0,sizeof(in));
        int g=(i+1)%R; for(int q=0;q<R;q++){ for(int l=0;l<K;l++) cost[g][nb][l]=cur[l]; if(q==R-1)break; int y=L[g]; // move gap past y
          // y enters the arc (s,gap)
          int lo=isA(y)?m:0, hi=isA(y)?N:m; for(int z=lo;z<hi;z++){ if(z==s||z==x)continue; int l=pg[y][z]; if(in[z])cur[l]--; else cur[l]++; }
          in[y]=true; g=(g+1)%R; }
        nb++; }
      int oldc=0; {int g=px%R; for(int j=0;j<nb;j++) oldc+=cost[g][j][pg[x][nbl[j]]];}
      static double lw[MAXV]; double mx=-1e300; static double ex[3000]; for(int d=0;d<3000;d++) ex[d]=exp(-d/Te);
      for(int g=0;g<R;g++){ double w=0; for(int j=0;j<nb;j++){ int*z=cost[g][j]; int mn=*min_element(z,z+K); double S=0; for(int l=0;l<K;l++)S+=ex[z[l]-mn]; w+=-mn/Te+log(S);} lw[g]=w; mx=max(mx,w);}
      double Z=0; for(int g=0;g<R;g++) Z+=exp(lw[g]-mx); double r=U(rng)*Z; int G=R-1; for(int g=0;g<R;g++){ r-=exp(lw[g]-mx); if(r<=0){G=g;break;} }
      int newc=0; for(int j=0;j<nb;j++){ int*z=cost[G][j]; int mn=*min_element(z,z+K); double S=0; for(int l=0;l<K;l++)S+=ex[z[l]-mn]; double q=U(rng)*S; int l=0; while(l<K-1&&(q-=ex[z[l]-mn])>0)l++; pg[x][nbl[j]]=pg[nbl[j]][x]=l; newc+=z[l]; }
      for(int i=0,j=0;i<N;i++){ if(i==G) ord_[i]=x; else ord_[i]=L[j++]; }
      c+=newc-oldc; if(c<rb)rb=c; if(c<gbest){gbest=c;memcpy(bo,ord_,sizeof(bo));memcpy(bp,pg,sizeof(bp));}
      if((st&1023)==0&&el()>secs)break;
    }
    hist.push_back(rb-Um);
  }
  memcpy(ord_,bo,sizeof(bo));memcpy(pg,bp,sizeof(bp)); long chk=total();
  fprintf(stderr,"m=%d n=%d pages=%d KPS=%ld best=%ld (check %ld) diff=%ld rounds=%d %.0fs hist:",m,n,K,Um,gbest,chk,gbest-Um,rounds,el()); sort(hist.begin(),hist.end()); for(size_t i=0;i<hist.size()&&i<12;i++)fprintf(stderr," %ld",hist[i]); fprintf(stderr,"\n");
  printf("%d %d %d %ld |",m,n,K,gbest); for(int i=0;i<N;i++){ int v=ord_[i]; if(v<m) printf(" a"); else { printf(" b"); for(int q=0;q<N;q++) if(ord_[q]<m) printf("%d",pg[v][ord_[q]]); } } printf("\n");
}
