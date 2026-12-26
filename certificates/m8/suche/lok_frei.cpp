// Lokale Suche: min x'Cx ueber Verteilungen auf T_8, ohne optimale Tripel im Traeger (InImDyn, danach Ganzzahligkeit egal).
// Verbot: entweder alle optimalen Typen (modus 0) oder je Cluster ein zufaelliger Teil (modus 1) oder nichts (modus 2)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cmath>
#include <random>
#include <algorithm>
#include <cstring>
using namespace std;
const int M=8,N2=256,N3=6561,NT=8*6561; int c[8][N2][N2]; int msk[N3][3]; int KL[NT],CL[NT];
static inline int cw(int d,int f,int h){ return c[d][msk[f][0]][msk[h][0]]+c[d][msk[f][1]][msk[h][1]]+c[d][msk[f][2]][msk[h][2]]; }
static inline int co(int s,int t){ int gs=s/N3,gt=t/N3,fs=s%N3,ft=t%N3,d=((gt-gs)%8+8)%8; if(d==0) return min(cw(0,fs,ft),cw(0,ft,fs)); return cw(d,fs,ft); }
int main(int ac,char**av){
  int modus=atoi(av[1]); int laeufe=atoi(av[2]); unsigned seed=atoi(av[3]); double grenze=atof(av[4]);
  for(int d=0;d<8;d++) for(int S=0;S<N2;S++) for(int T=0;T<N2;T++){ int z=0; for(int i=0;i<8;i++) if(S>>i&1) for(int jj=0;jj<8;jj++) if(T>>jj&1){ int j=(d+jj)%8; if(i!=j && ((i>=d)!=(j<i))) z++; } c[d][S][T]=z; }
  for(int f=0;f<N3;f++){ int x=f; msk[f][0]=msk[f][1]=msk[f][2]=0; for(int i=0;i<8;i++){ msk[f][x%3]|=1<<i; x/=3; } }
  FILE*fi=fopen("kl.txt","r"); for(int i=0;i<NT;i++) if(fscanf(fi,"%d %d",&KL[i],&CL[i])!=2) return 1; fclose(fi);
  mt19937 rng(seed); vector<double> Cx(NT); vector<double> x(NT); vector<int> diag(NT); for(int t=0;t<NT;t++) diag[t]=co(t,t); vector<int> col(NT);
  for(int l=0;l<laeufe;l++){
    vector<char> verb(NT,0); if(modus==0){ for(int t=0;t<NT;t++) verb[t]=KL[t]>=0; } else if(modus==1){ int w[48]; vector<vector<int>> teile(48); for(int t=0;t<NT;t++) if(KL[t]>=0){ auto&v=teile[CL[t]]; if(find(v.begin(),v.end(),KL[t])==v.end()) v.push_back(KL[t]); } for(int k=0;k<48;k++) w[k]=teile[k][rng()%3]; for(int t=0;t<NT;t++) if(KL[t]>=0&&KL[t]==w[CL[t]]) verb[t]=1; }
    fill(x.begin(),x.end(),0.0); fill(Cx.begin(),Cx.end(),0.0); int k=3+rng()%20; auto addcol=[&](int j,double w){ for(int t=0;t<NT;t++) Cx[t]+=w*co(t,j); };
    for(int i=0;i<k;i++){ int j; do j=rng()%NT; while(verb[j]||diag[j]>9); x[j]+=1.0/k; addcol(j,1.0/k); }
    double q=0; for(int t=0;t<NT;t++) if(x[t]>0) q+=x[t]*Cx[t];
    for(int it=0;it<20000;it++){
      // bester Typ zum Aufnehmen, schlechtester im Traeger
      int a=-1,b=-1; double ma=1e9,mb=-1e9; for(int t=0;t<NT;t++) if(!verb[t]&&Cx[t]<ma-1e-13){ ma=Cx[t]; a=t; } for(int t=0;t<NT;t++) if(x[t]>0&&Cx[t]>mb){ mb=Cx[t]; b=t; }
      if(mb-ma<1e-9) break;
      // Masse von b nach a: q(e)=q+2e(Cx_a-Cx_b)+e^2(Caa+Cbb-2Cab)
      double h=diag[a]+diag[b]-2*co(a,b); double e=h>1e-12?min(x[b],(mb-ma)/h):x[b]; q+=2*e*(ma-mb)+e*e*h; x[b]-=e; if(x[b]<1e-14) x[b]=0; x[a]+=e; addcol(a,e); addcol(b,-e);
    }
    double qq=0; int n=0; for(int t=0;t<NT;t++) if(x[t]>1e-9){ qq+=x[t]*Cx[t]; n++; }
    if(qq<grenze){ printf("%.7f %d :",qq,n); vector<pair<double,int>> v; for(int t=0;t<NT;t++) if(x[t]>1e-9) v.push_back({-x[t],t}); sort(v.begin(),v.end()); for(auto&p:v){ printf(" %d|",p.second/N3); int f=p.second%N3; for(int i=0;i<8;i++){ printf("%d",f%3); f/=3; } printf(":%.4f%s",-p.first,KL[p.second]>=0?"*":""); } printf("\n"); fflush(stdout); }
  } }
