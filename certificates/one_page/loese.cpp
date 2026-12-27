// Eine Seite, Zeichnungen von K_{p,q}, mehrere Typen mit eigenem Rang. Erweiterte Lagrange-Funktion ueber ALLE Bedingungen, Newton-Schritte mit konjugierten Gradienten.
// Aufruf: ./loese tafel.bin "R1,R2,.." k ziel schritte aus.bin [start.bin]     Umgebung: CGMAX (60), ZEIT, OHNEM, STREU (Startwerte fehlender Typen), MULT (Multiplikatorschritt alle .. Schritte)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <array>
#include <string>
#include <immintrin.h>
#include <omp.h>
#include <chrono>
using namespace std;
typedef vector<float> VF;
double jetzt(){ return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
struct Typ{ int nr,nu,nG,nT,NZ,NR,R; size_t off; vector<int> spT; vector<vector<int>> spR,spZ; };
struct Name{ int y,t,G1,G2; size_t c1,c2; vector<int> eu,ev,er,l1,h1,l2,h2,ml,mh; };
struct Wort{ vector<Name> N; vector<int> P; vector<vector<int>> U; int no; vector<int> orb; int uoff; };
int p,q,E,nW,h0,nl,nh; vector<Typ> Y; double k,ziel,EPS=1e-7,skal=3.0; vector<Wort> W; size_t nF,nu_ges,nx,G; vector<VF> cw; vector<vector<char>> kan;
static float* neu(size_t n){ size_t b=(n*4+127)/64*64; float*a=(float*)aligned_alloc(64,b); memset(a,0,b); return a; }
void lade(const char*f,vector<int> R){
  FILE*fp=fopen(f,"rb"); vector<int> A; int x; while(fread(&x,4,1,fp)==1) A.push_back(x); fclose(fp); size_t z=0; auto n=[&](){return A[z++];};
  p=n();q=n();E=n();int nY=n();nW=n(); h0=E/2; nl=1<<h0; nh=1<<(E-h0); size_t pos=0; G=(size_t)1<<E;
  for(int i=0;i<nY;i++){ Typ y; y.R=R[i]; y.nr=n();y.nu=n();y.nG=n();y.nT=n(); y.NZ=y.nG<<y.nu; y.NR=1<<y.nr; y.off=pos; pos+=(size_t)y.nT*y.NR*y.NZ*y.R; y.spT.resize(y.nT);y.spR.resize(y.nT);y.spZ.resize(y.nT); for(int t=0;t<y.nT;t++){ y.spT[t]=n(); for(int j=0;j<y.NR;j++) y.spR[t].push_back(n()); for(int j=0;j<y.NZ;j++) y.spZ[t].push_back(n()); } Y.push_back(y); }
  W.resize(nW); nu_ges=0;
  for(auto&w:W){ int m; for(int yy=0;yy<nY;yy++){ m=n(); int nr=Y[yy].nr,nu=Y[yy].nu,NZ=Y[yy].NZ,NR=Y[yy].NR; for(int ii=0;ii<m;ii++){ w.N.emplace_back(); Name&a=w.N.back(); a.y=yy; a.t=n();a.G1=n();a.G2=n(); for(int i=0;i<nu;i++)a.eu.push_back(n()); for(int i=0;i<nu;i++)a.ev.push_back(n()); for(int i=0;i<nr;i++)a.er.push_back(n());
      vector<int> w1(E,0),w2(E,0),wm(E,0); for(int i=0;i<nr;i++){ w1[a.er[i]]=w2[a.er[i]]=NZ<<i; wm[a.er[i]]=1<<(2*nu+i);} for(int i=0;i<nu;i++){ w1[a.eu[i]]=1<<i; w2[a.ev[i]]=1<<i; wm[a.eu[i]]=1<<(nu+i); wm[a.ev[i]]=1<<i; }
      a.c1=(size_t)a.t*NR*NZ+((size_t)a.G1<<nu); a.c2=(size_t)a.t*NR*NZ+((size_t)a.G2<<nu); auto taf=[&](vector<int>&g,int off,int len,vector<int>&o){ o.assign(1<<len,0); for(int s=1;s<(1<<len);s++){ int b=__builtin_ctz(s); o[s]=o[s&(s-1)]+g[off+b]; } };
      taf(w1,0,h0,a.l1);taf(w1,h0,E-h0,a.h1);taf(w2,0,h0,a.l2);taf(w2,h0,E-h0,a.h2);taf(wm,0,h0,a.ml);taf(wm,h0,E-h0,a.mh); } }
    m=n(); for(int i=0;i<2*m;i++) w.P.push_back(n()); m=n(); w.U.resize(m); for(auto&u:w.U) for(int i=0;i<E;i++) u.push_back(n()); w.no=n(); for(int i=0;i<E;i++) w.orb.push_back(n()); w.uoff=nu_ges; nu_ges+=w.no; }
  nF=pos; nx=nF+nu_ges;
}
double BAL=0; void ziele(){ BAL=getenv("BAL")?atof(getenv("BAL")):0; cw.assign(nW,VF(G)); kan.assign(nW,vector<char>(G,1)); double nc=p*(p-1)/2.0*q*(q-1)/2.0;
  #pragma omp parallel for schedule(dynamic)
  for(int w=0;w<nW;w++){ auto&P=W[w].P; for(size_t g=0;g<G;g++){ int s=0; for(size_t i=0;i<P.size();i+=2) s+=(g>>P[i])&(g>>P[i+1])&1; double yy=0; if(BAL!=0){ for(int i=0;i<p;i++){ int d=__builtin_popcount((g>>(q*i))&((1<<q)-1)); yy+=d*(d-1)/(double)(p*q*(q-1)); } for(int j=0;j<q;j++){ int d=0; for(int i=0;i<p;i++) d+=(g>>(q*i+j))&1; yy+=d*(d-1)/(double)(q*p*(p-1)); } } cw[w][g]=(float)(s/nc*k*k*k-BAL*(yy-2.0/(k*k))); for(auto&u:W[w].U){ size_t h=0; for(int e=0;e<E;e++) h|=((g>>e)&1)<<u[e]; if(h<g){kan[w][g]=0;break;} } } } }
void uvek(const float*u,int w,vector<float>&ue,float&c){ auto&a=W[w]; vector<int> z(a.no,0); for(int e=0;e<E;e++) z[a.orb[e]]++; ue.assign(E,0); c=0; for(int e=0;e<E;e++) ue[e]=u[a.uoff+a.orb[e]]*skal/z[a.orb[e]]; for(int o=0;o<a.no;o++) c-=u[a.uoff+o]*skal/k; }
// dicht: V_w[g] = Summe der Terme <F,F> (D=0) oder <F,D>+<D,F>, dazu der u-Anteil
void dicht(const float*F,const float*D,vector<VF>&V,const float*u){
  int mM=0,mR=0; for(auto&y:Y){ mR=max(mR,y.R<<y.nu); mM=max(mM,1<<(y.nr+2*y.nu)); }
  #pragma omp parallel
  { float*M=neu(mM), *BT=neu(mR), *BT2=neu(mR);
    #pragma omp for schedule(dynamic)
    for(int w=0;w<nW;w++){ float*v=V[w].data(); memset(v,0,G*4);
      for(auto&a:W[w].N){ auto&T=Y[a.y]; const int nU=1<<T.nu,NR=T.NR,NZ=T.NZ,R=T.R; const float*Fy=F+T.off,*Dy=D?D+T.off:0;
        for(int r=0;r<NR;r++){ const float*A=Fy+(a.c1+(size_t)r*NZ)*R,*B=Fy+(a.c2+(size_t)r*NZ)*R; const float*A2=D?Dy+(a.c1+(size_t)r*NZ)*R:0,*B2=D?Dy+(a.c2+(size_t)r*NZ)*R:0; float*m=M+(size_t)r*nU*nU;
          if(!D){ for(int x=0;x<nU;x++) for(int s=0;s<R;s++) BT[s*nU+x]=B[x*R+s];
            for(int y=0;y<nU;y++){ float*mm=m+y*nU; for(int x=0;x<nU;x++) mm[x]=0; for(int s=0;s<R;s++){ float f=A[y*R+s]; const float*b=BT+s*nU; for(int x=0;x<nU;x++) mm[x]+=f*b[x]; } } }
          else { for(int x=0;x<nU;x++) for(int s=0;s<R;s++){ BT[s*nU+x]=B[x*R+s]; BT2[s*nU+x]=B2[x*R+s]; }
            for(int y=0;y<nU;y++){ float*mm=m+y*nU; for(int x=0;x<nU;x++) mm[x]=0; for(int s=0;s<R;s++){ float f=A[y*R+s],g=A2[y*R+s]; const float*b=BT+s*nU,*b2=BT2+s*nU; for(int x=0;x<nU;x++) mm[x]+=f*b2[x]+g*b[x]; } } } }
        for(int hi=0;hi<nh;hi++){ __m512i bh=_mm512_set1_epi32(a.mh[hi]); float*vv=v+((size_t)hi<<h0); for(int lo=0;lo<nl;lo+=16){ __m512i ix=_mm512_add_epi32(bh,_mm512_loadu_si512(&a.ml[lo])); _mm512_storeu_ps(vv+lo,_mm512_add_ps(_mm512_loadu_ps(vv+lo),_mm512_i32gather_ps(ix,M,4))); } } }
      if(u){ vector<float> ue; float c; uvek(u,w,ue,c); vector<float> L(nl,0),H(nh,0); for(int s=1;s<nl;s++) L[s]=L[s&(s-1)]+ue[__builtin_ctz(s)]; for(int s=1;s<nh;s++) H[s]=H[s&(s-1)]+ue[h0+__builtin_ctz(s)]; for(int hi=0;hi<nh;hi++){ float x=H[hi]+c; float*vv=v+((size_t)hi<<h0); for(int lo=0;lo<nl;lo++) vv[lo]+=x+L[lo]; } } }
    free(M);free(BT);free(BT2); } }
struct Menge{ vector<vector<int>> g; vector<size_t> off; size_t n; };
template<int R> static inline float sp2(const float*a,const float*b,const float*c,const float*d){
  if(R==8) { __m256 s=_mm256_mul_ps(_mm256_load_ps(a),_mm256_load_ps(b)); s=_mm256_fmadd_ps(_mm256_load_ps(c),_mm256_load_ps(d),s); __m128 t=_mm_add_ps(_mm256_castps256_ps128(s),_mm256_extractf128_ps(s,1)); t=_mm_add_ps(t,_mm_movehl_ps(t,t)); t=_mm_add_ss(t,_mm_shuffle_ps(t,t,1)); return _mm_cvtss_f32(t); }
  __m512 s=_mm512_setzero_ps(); for(int i=0;i<R;i+=16){ s=_mm512_fmadd_ps(_mm512_load_ps(a+i),_mm512_load_ps(b+i),s); s=_mm512_fmadd_ps(_mm512_load_ps(c+i),_mm512_load_ps(d+i),s);} return _mm512_reduce_add_ps(s); }
template<int R> void dkern(const Name&a,const float*F,const float*D,const int*g,int n,float*o){ const float*F1=F+a.c1*R,*F2=F+a.c2*R,*D1=D+a.c1*R,*D2=D+a.c2*R; const int*l1=a.l1.data(),*H1=a.h1.data(),*l2=a.l2.data(),*H2=a.h2.data();
  for(int i=0;i<n;i++){ int lo=g[i]&(nl-1),hi=g[i]>>h0; size_t x=(size_t)(l1[lo]+H1[hi])*R,y=(size_t)(l2[lo]+H2[hi])*R; o[i]+=sp2<R>(F1+x,D2+y,D1+x,F2+y); } }
template<int R> void rkern(const Name&a,const float*F,const float*K,float*Q,const int*g,int n,const float*yy,const float*y1){ const float*F1=F+a.c1*R,*F2=F+a.c2*R; float*G1=Q+a.c1*R,*G2=Q+a.c2*R; const int*l1=a.l1.data(),*H1=a.h1.data(),*l2=a.l2.data(),*H2=a.h2.data(); const float*K1=K?K+a.c1*R:0,*K2=K?K+a.c2*R:0;
  for(int i=0;i<n;i++){ int lo=g[i]&(nl-1),hi=g[i]>>h0; size_t x=(size_t)(l1[lo]+H1[hi])*R,z=(size_t)(l2[lo]+H2[hi])*R; const float c=yy[i],e=K?y1[i]:0;
    if(R==8){ __m256 C=_mm256_set1_ps(c),D=_mm256_set1_ps(e); __m256 f1=_mm256_mul_ps(C,_mm256_load_ps(F1+x)),f2=_mm256_mul_ps(C,_mm256_load_ps(F2+z)); if(K){ f1=_mm256_fmadd_ps(D,_mm256_load_ps(K1+x),f1); f2=_mm256_fmadd_ps(D,_mm256_load_ps(K2+z),f2);} _mm256_store_ps(G1+x,_mm256_add_ps(f2,_mm256_load_ps(G1+x))); _mm256_store_ps(G2+z,_mm256_add_ps(f1,_mm256_load_ps(G2+z))); }
    else { __m512 C=_mm512_set1_ps(c),D=_mm512_set1_ps(e); for(int s=0;s<R;s+=16){ __m512 f1=_mm512_mul_ps(C,_mm512_load_ps(F1+x+s)),f2=_mm512_mul_ps(C,_mm512_load_ps(F2+z+s)); if(K){ f1=_mm512_fmadd_ps(D,_mm512_load_ps(K1+x+s),f1); f2=_mm512_fmadd_ps(D,_mm512_load_ps(K2+z+s),f2);} _mm512_store_ps(G1+x+s,_mm512_add_ps(f2,_mm512_load_ps(G1+x+s))); _mm512_store_ps(G2+z+s,_mm512_add_ps(f1,_mm512_load_ps(G2+z+s))); } } } }
#define WAHL(R,f,...) switch(R){case 8:f<8>(__VA_ARGS__);break;case 16:f<16>(__VA_ARGS__);break;case 32:f<32>(__VA_ARGS__);break;case 48:f<48>(__VA_ARGS__);break;case 64:f<64>(__VA_ARGS__);break;default:abort();}
const int BL=4096;
vector<array<int,3>> bloecke(const Menge&S){ vector<array<int,3>> J; for(int w=0;w<nW;w++) for(size_t a=0;a<S.g[w].size();a+=BL) J.push_back({w,(int)a,(int)min(S.g[w].size(),a+BL)}); return J; }
void duenn(const float*F,const float*D,const Menge&S,float*out,const float*u){ auto J=bloecke(S);   // <F,D>+<D,F>
  #pragma omp parallel for schedule(dynamic)
  for(size_t j=0;j<J.size();j++){ int w=J[j][0]; const int*g=S.g[w].data()+J[j][1]; int n=J[j][2]-J[j][1]; float*o=out+S.off[w]+J[j][1]; for(int i=0;i<n;i++) o[i]=0;
    for(auto&a:W[w].N){ auto&T=Y[a.y]; WAHL(T.R,dkern,a,F+T.off,D+T.off,g,n,o) }
    vector<float> ue; float c; uvek(u,w,ue,c); for(int i=0;i<n;i++){ float s=c; for(int e=0;e<E;e++) if((g[i]>>e)&1) s+=ue[e]; o[i]+=s; } } }
vector<float*> TG;
void rueck(const float*F,const Menge&S,const float*y,float*Gr,const float*F0,const float*y0){ int T=omp_get_max_threads(); while((int)TG.size()<T-1) TG.push_back(neu(nx)); auto J=bloecke(S);
  #pragma omp parallel
  { int id=omp_get_thread_num(); float*Q=id?TG[id-1]:Gr; memset(Q,0,nx*4);
    #pragma omp barrier
    #pragma omp for schedule(dynamic)
    for(size_t j=0;j<J.size();j++){ int w=J[j][0]; const int*g=S.g[w].data()+J[j][1]; int n=J[j][2]-J[j][1]; const float*yy=y+S.off[w]+J[j][1],*y1=y0?y0+S.off[w]+J[j][1]:0;
      for(auto&a:W[w].N){ auto&T=Y[a.y]; WAHL(T.R,rkern,a,F+T.off,F0?F0+T.off:0,Q+T.off,g,n,yy,y1) }
      vector<double> es(E,0); double su=0; for(int i=0;i<n;i++){ su+=yy[i]; for(int e=0;e<E;e++) if((g[i]>>e)&1) es[e]+=yy[i]; }
      auto&b=W[w]; vector<int> z(b.no,0); for(int e=0;e<E;e++) z[b.orb[e]]++; for(int e=0;e<E;e++) Q[nF+b.uoff+b.orb[e]]+=es[e]*skal/z[b.orb[e]]; for(int o=0;o<b.no;o++) Q[nF+b.uoff+o]-=su*skal/k; }
    #pragma omp for schedule(static)
    for(size_t i=0;i<nx;i++) for(int t=1;t<T;t++) Gr[i]+=TG[t-1][i]; } }
struct Basis{ size_t off; int NZ,R,d; vector<float> B; }; vector<Basis> BA; size_t gleich=0;
void projiziere(float*x){
  #pragma omp parallel for schedule(dynamic)
  for(size_t b=0;b<BA.size();b++){ auto&Q=BA[b]; float*X=x+Q.off; vector<float> C((size_t)Q.d*Q.R,0.f); for(int rep=0;rep<2;rep++){ fill(C.begin(),C.end(),0.f); for(int z=0;z<Q.NZ;z++){ const float*bz=&Q.B[(size_t)z*Q.d],*xz=X+(size_t)z*Q.R; for(int i=0;i<Q.d;i++){ float f=bz[i]; if(f!=0) for(int s=0;s<Q.R;s++) C[(size_t)i*Q.R+s]+=f*xz[s]; } }
      for(int z=0;z<Q.NZ;z++){ const float*bz=&Q.B[(size_t)z*Q.d]; float*xz=X+(size_t)z*Q.R; for(int i=0;i<Q.d;i++){ float f=bz[i]; if(f!=0) for(int s=0;s<Q.R;s++) xz[s]-=f*C[(size_t)i*Q.R+s]; } } } } }
void flaeche(const char*f){ FILE*fp=fopen(f,"rb"); int n; if(fread(&n,4,1,fp)!=1) abort(); for(int i=0;i<n;i++){ int a[2]; if(fread(a,4,2,fp)!=2) abort(); if(!kan[a[0]][a[1]]){ printf("nicht kanonisch\n"); abort(); } kan[a[0]][a[1]]=2; gleich++; }
  for(auto&y:Y) for(int t=0;t<y.nT;t++) for(int r=0;r<y.NR;r++){ int d; if(fread(&d,4,1,fp)!=1) abort(); if(d){ Basis b; b.off=y.off+(size_t)(t*y.NR+r)*y.NZ*y.R; b.NZ=y.NZ;b.R=y.R;b.d=d;b.B.resize((size_t)y.NZ*d); if(fread(b.B.data(),4,b.B.size(),fp)!=b.B.size()) abort(); BA.push_back(b);} } fclose(fp); }
void sym(float*x){ static float*y=0; if(!y) y=neu(nF);
  for(auto&Q:Y){ const int R=Q.R; float*X=x+Q.off,*Z=y+Q.off;
  #pragma omp parallel for collapse(2)
  for(int t=0;t<Q.nT;t++) for(int r=0;r<Q.NR;r++){ for(int z=0;z<Q.NZ;z++){ const float*a=X+((size_t)(t*Q.NR+r)*Q.NZ+z)*R,*b=X+((size_t)(Q.spT[t]*Q.NR+Q.spR[t][r])*Q.NZ+Q.spZ[t][z])*R; float*c=Z+((size_t)(t*Q.NR+r)*Q.NZ+z)*R; for(int s=0;s<R;s+=2){ c[s]=0.5f*(a[s]+b[s]); c[s+1]=0.5f*(a[s+1]-b[s+1]); } } } }
  #pragma omp parallel for schedule(static)
  for(size_t i=0;i<nF;i+=65536) memcpy(x+i,y+i,min((size_t)65536,nF-i)*4);
  if(BA.size()) projiziere(x); }
double skp(const float*a,const float*b){ double s=0;
  #pragma omp parallel for reduction(+:s) schedule(static)
  for(size_t i=0;i<nx;i+=4096){ float t=0; size_t e=min(nx,i+4096); for(size_t j=i;j<e;j++) t+=a[j]*b[j]; s+=t; } return s; }
int main(int argc,char**argv){
  double t0=jetzt(); vector<int> R; { string s=argv[2]; size_t i=0; while(i<s.size()){ size_t j=s.find(',',i); if(j==string::npos) j=s.size(); R.push_back(atoi(s.substr(i,j-i).c_str())); i=j+1; } }
  lade(argv[1],R); k=atof(argv[3]); ziel=atof(argv[4]); int schritte=atoi(argv[5]); string aus=argv[6]; int cgmax=getenv("CGMAX")?atoi(getenv("CGMAX")):60,mult=getenv("MULT")?atoi(getenv("MULT")):3; double zeit=getenv("ZEIT")?atof(getenv("ZEIT")):1e18; ziele(); if(getenv("FACE")) flaeche(getenv("FACE"));
  float*x=neu(nx),*g=neu(nx),*d=neu(nx),*r=neu(nx),*s=neu(nx),*Hs=neu(nx); vector<VF> V(nW,VF(G)),V1(nW,VF(G)),V2(nW,VF(G)),mm(nW,VF(G,0));   // V = Wert der Bedingung (<=0 erfuellt), ohne Multiplikator
  double streu=getenv("STREU")?atof(getenv("STREU")):0.02; srand48(1); auto normal=[&](){return sqrt(-2*log(drand48()+1e-300))*cos(2*M_PI*drand48());};
  if(argc>7){ FILE*f=fopen(argv[7],"rb"); float kopf[4]; if(fread(kopf,4,4,f)!=4) return 1; int nr=(int)kopf[3]; if(nr==0) nr=1; size_t lies=0; for(int i=0;i<nr&&i<(int)Y.size();i++) lies+=(size_t)Y[i].nT*Y[i].NR*Y[i].NZ*Y[i].R; size_t l=fread(x,4,lies,f); if(l!=lies){printf("Start zu kurz\n");return 1;} if(fread(x+nF,4,nu_ges,f)!=nu_ges){printf("u fehlt\n");return 1;}
    double gr=0; for(size_t i=0;i<lies;i++) gr+=x[i]*x[i]; gr=sqrt(gr/lies); for(size_t i=lies;i<nF;i++) x[i]=streu*gr*normal(); double k0=kopf[0]; if(fabs(k0-k)>1e-6){ for(size_t i=0;i<nF;i++) x[i]*=pow(k/k0,1.5); for(size_t i=nF;i<nx;i++) x[i]*=pow(k/k0,3);} else if(!getenv("OHNEM")) for(int w=0;w<nW;w++) if(fread(mm[w].data(),4,G,f)!=G) break; fclose(f); }
  else { for(size_t i=0;i<nF;i++) x[i]=normal(); sym(x); dicht(x,0,V,0); double a=0; for(auto&v:V) for(float z:v) a+=fabs(z); a/=(double)G*nW; double fk=sqrt(0.05*k*k*k/a); for(size_t i=0;i<nF;i++) x[i]*=fk; }
  sym(x); double D=getenv("DSTART")?atof(getenv("DSTART")):1e4; printf("K_%d,%d k=%g ziel=%g Raenge %s Unbekannte %zu Bedingungen %zu %.0fs\n",p,q,k,ziel,argv[2],nx,G*nW,jetzt()-t0); fflush(stdout); double cgz=0,dz=0,f=0; long cgn=0,neg=0; bool raus=false; int aus_alle=getenv("AUS")?atoi(getenv("AUS")):10; double al=0;
  auto speich=[&](){ FILE*fa=fopen((aus+".tmp").c_str(),"wb"); float kopf[4]={(float)k,(float)Y[0].R,(float)ziel,(float)Y.size()}; fwrite(kopf,4,4,fa); fwrite(x,4,nx,fa); for(int w=0;w<nW;w++) fwrite(mm[w].data(),4,G,fa); fclose(fa); rename((aus+".tmp").c_str(),aus.c_str()); };
  auto ziel_f=[&](double a){ double su=0;
    #pragma omp parallel for reduction(+:su) schedule(dynamic)
    for(int w=0;w<nW;w++){ const float*v=V[w].data(),*v1=V1[w].data(),*v2=V2[w].data(),*m=mm[w].data(); const char*ka=kan[w].data(); float a1=a,a2=a*a; for(size_t i=0;i<G;i+=4096){ float t=0; for(size_t j=i;j<min(G,i+4096);j++){ float z=v[j]+a1*v1[j]+a2*v2[j]+m[j]; z=(z>0||ka[j]==2)?z:0; t+=ka[j]?z*z:0.f; } su+=t; } } return 0.5*su; };
  auto werte=[&](){ dicht(x,0,V,x+nF);
    #pragma omp parallel for schedule(dynamic)
    for(int w=0;w<nW;w++) for(size_t i=0;i<G;i++) V[w][i]+=(float)ziel-cw[w][i]; };
  werte(); for(auto&v:V1) fill(v.begin(),v.end(),0.f); for(auto&v:V2) fill(v.begin(),v.end(),0.f); f=ziel_f(0)+0.5*EPS*skp(x,x);
  for(int it=0;it<=schritte;it++){
    if(it%aus_alle==0||it==schritte||raus){ double mx=-1e9,qs=0,sm=0,sc=0,s1=0,s2=0,gl=0,gq=0; size_t anz=0,am=0; for(int w=0;w<nW;w++) for(size_t i=0;i<G;i++) if(kan[w][i]){ float roh=V[w][i],mi=mm[w][i]; if(kan[w][i]==2){ gl=max(gl,fabs((double)roh)); gq+=(double)roh*roh; sm+=mi; sc+=(double)mi*cw[w][i]; continue; } if(roh>mx) mx=roh; if(roh>0){qs+=(double)roh*roh;anz++;s1+=roh;s2+=(double)roh*cw[w][i];} if(mi>0){ sm+=mi; sc+=(double)mi*cw[w][i]; am++; } }
      printf("Schritt %d %.0fs Gleichheit %.4f %.3e Verletzung max %.4f Quadratsumme %.3e Anzahl %zu Mult %zu Summe m %.0f Schranke %.5f (aus Verletzung %.5f, %.5f) D %.1e Weite %.2f cg %ld (%.0fs) neg %ld dicht %.0fs\n",it,jetzt()-t0,gl,gq,mx,qs,anz,am,sm,sc/max(sm,1e-9),s2/max(s1,1e-9),ziel-qs/max(s1,1e-9),D,al,cgn,cgz,neg,dz); fflush(stdout);
      static double gut=getenv("GUT")?atof(getenv("GUT")):1e-6; bool fertig=(mx<=gut&&gl<1e-5)||it==schritte||raus; if(it%(4*aus_alle)==0||fertig) speich(); if(fertig) break; }
    if(it&&it%mult==0){
      #pragma omp parallel for schedule(dynamic)
      for(int w=0;w<nW;w++) for(size_t i=0;i<G;i++) if(kan[w][i]) mm[w][i]=kan[w][i]==2?V[w][i]+mm[w][i]:max(V[w][i]+mm[w][i],0.f);
      for(auto&v:V1) v[0]=v[0]; f=0; { vector<VF> leer; double su=0;
        #pragma omp parallel for reduction(+:su) schedule(dynamic)
        for(int w=0;w<nW;w++){ double t=0; for(size_t i=0;i<G;i++) if(kan[w][i]){ float z=V[w][i]+mm[w][i]; if(z>0||kan[w][i]==2) t+=(double)z*z; } su+=t; } f=0.5*su+0.5*EPS*skp(x,x); } }
    Menge Q; Q.g.assign(nW,{}); Q.off.assign(nW,0); Q.n=0; vector<float> y; for(int w=0;w<nW;w++){ Q.off[w]=Q.n; for(size_t i=0;i<G;i++) if(kan[w][i]){ float z=V[w][i]+mm[w][i]; if(z>0||kan[w][i]==2){ Q.g[w].push_back(i); y.push_back(z); Q.n++; } } }
    double t1=jetzt(); rueck(x,Q,y.data(),g,0,0);
    #pragma omp parallel for schedule(static)
    for(size_t i=0;i<nx;i++) g[i]=-(g[i]+(float)EPS*x[i]);
    sym(g); memset(d,0,nx*4); memcpy(r,g,nx*4); memcpy(s,g,nx*4); double rs=skp(r,r),r00=rs; int n=0; float reg=EPS+D; vector<float> h(Q.n);
    while(n<cgmax&&rs>1e-4*r00){ duenn(x,s,Q,h.data(),s+nF); rueck(x,Q,h.data(),Hs,s,y.data());
      #pragma omp parallel for schedule(static)
      for(size_t i=0;i<nx;i++) Hs[i]+=reg*s[i];
      sym(Hs); double kr=skp(s,Hs); if(kr<=1e-12*rs){ neg++; if(n==0) memcpy(d,s,nx*4); break; } double a=rs/kr; float af=a;
      #pragma omp parallel for schedule(static)
      for(size_t i=0;i<nx;i++){ d[i]+=af*s[i]; r[i]-=af*Hs[i]; }
      double rn=skp(r,r); float b=rn/rs;
      #pragma omp parallel for schedule(static)
      for(size_t i=0;i<nx;i++) s[i]=r[i]+b*s[i];
      rs=rn; n++; }
    cgn+=n; cgz+=jetzt()-t1; t1=jetzt(); dicht(x,d,V1,d+nF); dicht(d,0,V2,0); double xx=skp(x,x),xd=skp(x,d),dd=skp(d,d); double fb=1e300; al=0; for(double a:{3.0,2.0,1.4,1.0,0.7,0.5,0.35,0.25,0.12,0.05,0.015,0.004}){ double fa=ziel_f(a)+0.5*EPS*(xx+2*a*xd+a*a*dd); if(fa<fb){fb=fa;al=a;} else if(fb<f) break; }
    if(fb<f){
      #pragma omp parallel for schedule(static)
      for(size_t i=0;i<nx;i++) x[i]+=(float)al*d[i];
      #pragma omp parallel for schedule(dynamic)
      for(int w=0;w<nW;w++) for(size_t i=0;i<G;i++) V[w][i]+=(float)al*V1[w][i]+(float)(al*al)*V2[w][i];
      f=fb; if(it%25==24){ sym(x); werte(); } } else al=0;
    dz+=jetzt()-t1; if(D>1e7) D=1e7; D=al==0?D*10:al>=1.4?max(D/2.5,1e-7):al>=1?max(D/1.5,1e-7):al>=0.5?D:D*2; if(jetzt()-t0>zeit) raus=true; }
}
