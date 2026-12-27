// Heat-bath annealing that starts from the construction of de Klerk, Pasechnik and Salazar, for 3-page drawings of K_{m,n}: remove a vertex, reinsert it with exact heat-bath probabilities over (gap, pages).
// Call: nsearch m n seconds seed goal T1 T0 steps_per_vertex (used: goal 0 or -99999, T1 = 1.2, T0 = 0.2, 100 steps per vertex)
// Five more arguments x_0 ... x_4: start from the drawing with these multiplicities of the types s_0, ..., s_4 in Section 3 of the paper instead (used with T1 = 0.7).
// One more argument, 1 or 2: in this drawing the edges between the vertices of type s_0 and the third or the second block are moved to their normal page.
// Instead of these five numbers, one more argument: start from the drawing in this file, one token per vertex in the order of the spine as in the output (see start.py).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <random>
#include <chrono>
#include <algorithm>
#include <cstring>
using namespace std;
const int K=3, MAXV=128;
int m,n,N; int ord_[MAXV]; int pos_[MAXV]; unsigned char pg[MAXV][MAXV]; // vertices 0..m-1 = a, m..m+n-1 = b
static inline bool isA(int v){return v<m;}
long total(){ long c=0; for(int i=0;i<N;i++)pos_[ord_[i]]=i;
  for(int s=0;s<m;s++)for(int t=s+1;t<m;t++)for(int v=m;v<N;v++)for(int w=m;w<N;w++) if(v!=w && pg[s][v]==pg[t][w]){ int a=pos_[s],b=pos_[v],x=pos_[t],y=pos_[w]; if(a>b)swap(a,b); bool ix=a<x&&x<b, iy=a<y&&y<b; if(ix!=iy)c++; } return c; }
int main(int argc,char**argv){
  m=atoi(argv[1]);n=atoi(argv[2]);double secs=atof(argv[3]);int seed=atoi(argv[4]);long goal=atol(argv[5]);double T1=argc>6?atof(argv[6]):1.5,T0=argc>7?atof(argv[7]):0.25;int spv=argc>8?atoi(argv[8]):300;N=m+n;
  mt19937 rng(seed); uniform_real_distribution<double> U(0,1);
  auto t0=chrono::steady_clock::now(); auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long gbest=1L<<60; int bo[MAXV]; static unsigned char bp[MAXV][MAXV]; int rounds=0; long Um=(long)((m-1)*(m-2)/6)*((n-1)*(n-2)/6); vector<long> hist;
  static int cost[MAXV][MAXV][K];
  while(el()<secs&&gbest>goal){ rounds++;
    { int sa[3]={m/3,m/3,m/3},sb[3]={n/3,n/3,n/3}; int ra=m%3,rb_=n%3; int o1=rng()%3,o2=rng()%3; for(int i=0;i<ra;i++)sa[(o1+i)%3]++; for(int i=0;i<rb_;i++)sb[(o2+i)%3]++;
      if(rng()%4==0){ int i=rng()%3,j=rng()%3; sa[i]++; sa[j]--; } if(rng()%4==0){ int i=rng()%3,j=rng()%3; sb[i]++; sb[j]--; }
      int gA[MAXV],gB[MAXV]; int na=0,nb0=m,k=0; for(int g=0;g<3;g++){ for(int i=0;i<sb[g];i++){ gB[nb0]=g; ord_[k++]=nb0++; } for(int i=0;i<sa[g];i++){ gA[na]=g; ord_[k++]=na++; } }
      for(int s=0;s<m;s++)for(int v=m;v<N;v++)pg[s][v]=pg[v][s]=(gA[s]+gB[v])%3; }
    if(argc>13){ // start from the five types
      int xx[5]; for(int i=0;i<5;i++) xx[i]=atoi(argv[9+i]); int aa=m/3; int gr[7]={aa-1,1,1,aa-1,1,aa-1,1}; const char* S[5]={"1002201","2200112","2000112","0001122","0011122"}; int lu[5]={2,5,5,6,6};
      int na=0,nb0=m,k=0; int blk[MAXV],ty[MAXV]; for(int i=0;i<7;i++){ for(int q=0;q<gr[i];q++){ blk[na]=i; ord_[k++]=na++; } for(int t=0;t<5;t++) if(lu[t]==i+1) for(int q=0;q<xx[t];q++){ ty[nb0]=t; ord_[k++]=nb0++; } }
      if(na!=m||nb0!=N){fprintf(stderr,"multiplicities\n");return 1;}
      for(int s=0;s<m;s++)for(int v=m;v<N;v++)pg[s][v]=pg[v][s]=S[ty[v]][blk[s]]-'0';
      int var=argc>14?atoi(argv[14]):0; // 1: edges between s_0 and the third block on the normal page, 2: the same for the second block
      for(int s=0;s<m;s++)for(int v=m;v<N;v++) if(ty[v]==0){ if((var&1)&&blk[s]==2) pg[s][v]=pg[v][s]=2; if((var&2)&&blk[s]==1) pg[s][v]=pg[v][s]=1; } }
    if(argc==10){ // start from a drawing in a file: one token per vertex in the order of the spine, a or b followed by the pages of the edges to the a-vertices
      static vector<string> tk; if(tk.empty()){ FILE*f=fopen(argv[9],"r"); static char w[4096]; if(!f) return 1; while(fscanf(f,"%4095s",w)==1) tk.push_back(w); fclose(f); }
      if((int)tk.size()!=N){fprintf(stderr,"file\n");return 1;}
      int na=0,nb0=m; for(int i=0;i<N;i++) ord_[i]=tk[i][0]=='a'?na++:nb0++; if(na!=m){fprintf(stderr,"file\n");return 1;}
      for(int i=0;i<N;i++) if(tk[i][0]=='b') for(int s=0;s<m;s++) pg[s][ord_[i]]=pg[ord_[i]][s]=tk[i][1+s]-'0'; }
    long c=total(), rb=c; double T1r=T1*(0.4+0.6*U(rng)); long steps=(long)spv*N;
    for(long st=0;st<steps;st++){ double Te=T1r*pow(T0/T1r,(double)st/steps);
      int x=rng()%N; int L[MAXV],k=0; int px=-1; for(int i=0;i<N;i++) if(ord_[i]!=x) L[k++]=ord_[i]; else px=i; int R=N-1;
      // old cost: gap px (before L[px]) 
      // for every neighbour s: sweep the gap around the circle starting just after s
      for(int i=0;i<R;i++)pos_[L[i]]=i;
      int nb=0; int nbl[MAXV];
      for(int i=0;i<R;i++){ int s=L[i]; if(isA(s)==isA(x)) continue; nbl[nb]=s; int cur[K]={0,0,0};
        // gap index g = position before L[g], g in 0..R-1. gap right after s is (i+1)%R
        static bool in[MAXV]; memset(in,0,sizeof(in));
        int g=(i+1)%R; for(int q=0;q<R;q++){ for(int l=0;l<K;l++) cost[g][nb][l]=cur[l]; if(q==R-1)break; int y=L[g]; // move gap past y
          // y enters the arc (s,gap)
          int lo=isA(y)?m:0, hi=isA(y)?N:m; for(int z=lo;z<hi;z++){ if(z==s||z==x)continue; int l=pg[y][z]; if(in[z])cur[l]--; else cur[l]++; }
          in[y]=true; g=(g+1)%R; }
        nb++; }
      int oldc=0; {int g=px%R; for(int j=0;j<nb;j++) oldc+=cost[g][j][pg[x][nbl[j]]];}
      static double lw[MAXV]; double mx=-1e300; static double ex[3000]; for(int d=0;d<3000;d++) ex[d]=exp(-d/Te);
      for(int g=0;g<R;g++){ double w=0; for(int j=0;j<nb;j++){ int*z=cost[g][j]; int mn=min(z[0],min(z[1],z[2])); double S=ex[z[0]-mn]+ex[z[1]-mn]+ex[z[2]-mn]; w+=-mn/Te+log(S);} lw[g]=w; mx=max(mx,w);}
      double Z=0; for(int g=0;g<R;g++) Z+=exp(lw[g]-mx); double r=U(rng)*Z; int G=R-1; for(int g=0;g<R;g++){ r-=exp(lw[g]-mx); if(r<=0){G=g;break;} }
      int newc=0; for(int j=0;j<nb;j++){ int*z=cost[G][j]; int mn=min(z[0],min(z[1],z[2])); double p0=ex[z[0]-mn],p1=ex[z[1]-mn],p2=ex[z[2]-mn]; double q=U(rng)*(p0+p1+p2); int l=q<p0?0:(q<p0+p1?1:2); pg[x][nbl[j]]=pg[nbl[j]][x]=l; newc+=z[l]; }
      for(int i=0,j=0;i<N;i++){ if(i==G) ord_[i]=x; else ord_[i]=L[j++]; }
      if(G==0&&0){}
      c+=newc-oldc; if(c<rb)rb=c; if(c<gbest){gbest=c;memcpy(bo,ord_,sizeof(bo));memcpy(bp,pg,sizeof(bp)); if(gbest<=goal)break;}
      if((st&1023)==0&&el()>secs)break;
    }
    hist.push_back(rb-Um);
  }
  memcpy(ord_,bo,sizeof(bo));memcpy(pg,bp,sizeof(bp)); long chk=total();
  fprintf(stderr,"m=%d n=%d U=%ld best=%ld (check %ld) diff=%ld rounds=%d %.0fs hist:",m,n,Um,gbest,chk,gbest-Um,rounds,el()); sort(hist.begin(),hist.end()); for(size_t i=0;i<hist.size()&&i<12;i++)fprintf(stderr," %ld",hist[i]); fprintf(stderr,"\n");
  printf("%d %d %ld %ld |",m,n,Um,gbest); for(int i=0;i<N;i++){ int v=ord_[i]; if(v<m) printf(" a"); else { printf(" b"); int first=-1; for(int q=0;q<N;q++) if(ord_[q]<m) printf("%d",pg[v][ord_[q]]); } } printf("\n");
}
