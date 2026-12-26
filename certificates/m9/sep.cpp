// Schneller Kern fuer die Ungleichungen  sum_p R1_d(S_p,T_p) - sum_{p!=q} K2_d(S_p,T_q) >= lam  (Koordinaten relativ zur Luecke)
// f' wird als Zahl zur Basis 3 gefuehrt, Stelle i = Position i = Bit i. Die unteren drei Stellen laufen ueber Permutationen in einem AVX-512-Register.
#include <immintrin.h>
#include <omp.h>
#include <stdint.h>
#include <string.h>
#include <vector>
#include <algorithm>
#include <math.h>
typedef float R;
struct Geo { int m,n2,n3,nh; std::vector<int> hi[3]; __m512i p0[3],p1[3]; std::vector<int> msk[3]; };
static Geo G;
extern "C" void init(int m){
  G.m=m; G.n2=1<<m; G.n3=1; for(int i=0;i<m;i++) G.n3*=3; G.nh=G.n3/27;
  for(int q=0;q<3;q++){ G.hi[q].assign(G.nh,0); G.msk[q].assign(G.n3,0); }
  for(int f=0;f<G.n3;f++){ int x=f; for(int i=0;i<m;i++){ G.msk[x%3][f]|=1<<i; x/=3; } }
  for(int h=0;h<G.nh;h++){ int x=h; for(int i=3;i<m;i++){ G.hi[x%3][h]|=1<<i; x/=3; } }
  for(int q=0;q<3;q++){ alignas(64) int a[32]; memset(a,0,sizeof a); for(int l=0;l<27;l++){ int x=l,s=0; for(int i=0;i<3;i++){ if(x%3==q) s|=1<<i; x/=3; } a[l]=s; } G.p0[q]=_mm512_load_si512(a); G.p1[q]=_mm512_load_si512(a+16); } }
static inline void zeile(const R*R1,const R*K2,const int*S,R*rq){ // rq[3][n2]
  int n=G.n2; const R*a[3],*b[3]; for(int p=0;p<3;p++){ a[p]=R1+(size_t)S[p]*n; b[p]=K2+(size_t)S[p]*n; }
  for(int q=0;q<3;q++){ int p1=(q+1)%3,p2=(q+2)%3; R*o=rq+q*n; for(int t=0;t<n;t++) o[t]=a[q][t]-b[p1][t]-b[p2][t]; } }
// kleinster Wert je Zeile und Liste aller Paare mit Wert < schw. Zeilen: f aus reps, d aus 0..nd-1. Rueckgabe: Zahl der Paare
extern "C" long paare(int nd,const R*R1,const R*K2,int nr,const int*reps,R lam,R schw,long mx,int*od,int*ofs,int*oft,R*ov,R*zmin,int*zarg){
  int nt=omp_get_max_threads(); std::vector<std::vector<int>> I(nt),J(nt),Dd(nt); std::vector<std::vector<R>> V(nt); size_t nn=(size_t)G.n2*G.n2;
#pragma omp parallel
  { int me=omp_get_thread_num(); std::vector<R> buf(3*G.n2+32); R*rq=buf.data();
#pragma omp for schedule(dynamic,32)
    for(int z=0;z<nd*nr;z++){ int d=z/nr,f=reps[z%nr]; int S[3]={G.msk[0][f],G.msk[1][f],G.msk[2][f]}; zeile(R1+nn*d,K2+nn*d,S,rq); const R*r0=rq,*r1=rq+G.n2,*r2=rq+2*G.n2; for(int t=0;t<G.n2;t++) rq[t]-=lam;
      __m512 mi=_mm512_set1_ps(1e9f),sw=_mm512_set1_ps(schw); R best=1e9f; int arg=-1;
      for(int h=0;h<G.nh;h++){ __m512 a=_mm512_castps256_ps512(_mm256_loadu_ps(r0+G.hi[0][h])),b=_mm512_castps256_ps512(_mm256_loadu_ps(r1+G.hi[1][h])),c=_mm512_castps256_ps512(_mm256_loadu_ps(r2+G.hi[2][h]));
        __m512 x=_mm512_add_ps(_mm512_add_ps(_mm512_permutexvar_ps(G.p0[0],a),_mm512_permutexvar_ps(G.p0[1],b)),_mm512_permutexvar_ps(G.p0[2],c));
        __m512 y=_mm512_add_ps(_mm512_add_ps(_mm512_permutexvar_ps(G.p1[0],a),_mm512_permutexvar_ps(G.p1[1],b)),_mm512_permutexvar_ps(G.p1[2],c));
        __mmask16 mx1=_mm512_cmp_ps_mask(x,mi,_CMP_LT_OQ),my1=_mm512_mask_cmp_ps_mask(0x7FF,y,mi,_CMP_LT_OQ);
        if(mx1|my1){ R v=std::min(_mm512_reduce_min_ps(x),_mm512_mask_reduce_min_ps(0x7FF,y)); if(v<best){ best=v; mi=_mm512_set1_ps(v); __mmask16 e=_mm512_cmp_ps_mask(x,mi,_CMP_LE_OQ); if(e) arg=h*27+__builtin_ctz(e); else { e=_mm512_mask_cmp_ps_mask(0x7FF,y,mi,_CMP_LE_OQ); arg=h*27+16+__builtin_ctz(e); } } }
        unsigned t=(unsigned)_mm512_cmp_ps_mask(x,sw,_CMP_LT_OQ)|((unsigned)_mm512_mask_cmp_ps_mask(0x7FF,y,sw,_CMP_LT_OQ)<<16);
        if(t && (long)I[me].size()<mx){ alignas(64) R w[32]; _mm512_store_ps(w,x); _mm512_store_ps(w+16,y); while(t){ int k=__builtin_ctz(t); t&=t-1; Dd[me].push_back(d); I[me].push_back(f); J[me].push_back(h*27+k); V[me].push_back(w[k]); } } }
      zmin[z]=best; zarg[z]=arg; } }
  long c=0; for(int t=0;t<nt;t++) for(size_t e=0;e<I[t].size();e++){ if(c<mx){ od[c]=Dd[t][e]; ofs[c]=I[t][e]; oft[c]=J[t][e]; ov[c]=V[t][e]; } c++; } return c; }
// Werte sum_p A1_d(S_p,T_p) + sum_{p!=q} A2_d(S_p,T_q) an einer Liste (double)
extern "C" void werte(long n,const int*d,const int*fs,const int*ft,const double*A1,const double*A2,double*o){ size_t nn=(size_t)G.n2*G.n2;
#pragma omp parallel for schedule(static)
  for(long e=0;e<n;e++){ const double*a=A1+nn*d[e],*b=A2+nn*d[e]; double s=0; for(int p=0;p<3;p++) for(int q=0;q<3;q++) s+=(p==q?a:b)[(size_t)G.msk[p][fs[e]]*G.n2+G.msk[q][ft[e]]]; o[e]=s; } }
// Adjungierte: G1_d(S_p,T_p) += y, G2_d(S_p,T_q) += y (p != q)
extern "C" void adj(long n,int nd,const int*d,const int*fs,const int*ft,const double*y,double*G1,double*G2){ size_t nn=(size_t)G.n2*G.n2; memset(G1,0,nn*nd*8); memset(G2,0,nn*nd*8);
  for(long e=0;e<n;e++){ double*a=G1+nn*d[e],*b=G2+nn*d[e]; for(int p=0;p<3;p++) for(int q=0;q<3;q++) (p==q?a:b)[(size_t)G.msk[p][fs[e]]*G.n2+G.msk[q][ft[e]]]+=y[e]; } }
// Genaue Pruefung in 64-Bit-Zahlen: Wert = sum_q G_d(S_q,T_q) + sum_{q!=p} H_d(S_q,T_p) + konst ueber alle f aus reps, alle f'. Rueckgabe je d: Minimum, Zahl der Nullen, Zahl der negativen, kleinster Wert ueber 0
extern "C" void pruef64(int nd,const int64_t*Gt,const int64_t*Ht,int nr,const int*reps,int64_t konst,int64_t*aus,int*wo){ size_t nn=(size_t)G.n2*G.n2; std::vector<int> p0(27*3); for(int q=0;q<3;q++) for(int l=0;l<27;l++){ int x=l,s=0; for(int i=0;i<3;i++){ if(x%3==q) s|=1<<i; x/=3; } p0[q*27+l]=s; }
  alignas(64) int64_t ix[3][4][8]; for(int q=0;q<3;q++) for(int l=0;l<32;l++) ix[q][l/8][l%8]=l<27?p0[q*27+l]:0; __m512i I[3][4]; for(int q=0;q<3;q++) for(int k=0;k<4;k++) I[q][k]=_mm512_load_si512(ix[q][k]);
  for(int d=0;d<nd;d++){ int64_t mi=INT64_MAX,nz=0,ng=0,pos=INT64_MAX; int wf=-1,wh=-1;
#pragma omp parallel
    { int n=G.n2; std::vector<int64_t> r(3*n); int64_t m1=INT64_MAX,z1=0,g1=0,p1_=INT64_MAX; int xf=-1,xh=-1;
#pragma omp for schedule(dynamic,32)
      for(int z=0;z<nr;z++){ int f=reps[z]; const int64_t*a[3],*b[3]; for(int p=0;p<3;p++){ a[p]=Gt+nn*d+(size_t)G.msk[p][f]*n; b[p]=Ht+nn*d+(size_t)G.msk[p][f]*n; }
        for(int q=0;q<3;q++){ int s=(q+1)%3,t=(q+2)%3; for(int x=0;x<n;x++) r[q*n+x]=a[q][x]+b[s][x]+b[t][x]+(q==0?konst:0); }
        for(int h=0;h<G.nh;h++){ __m512i A=_mm512_loadu_si512(&r[G.hi[0][h]]),B=_mm512_loadu_si512(&r[n+G.hi[1][h]]),C=_mm512_loadu_si512(&r[2*n+G.hi[2][h]]);
          for(int k=0;k<4;k++){ __mmask8 mm=k<3?0xFF:0x07; __m512i v=_mm512_add_epi64(_mm512_add_epi64(_mm512_permutexvar_epi64(I[0][k],A),_mm512_permutexvar_epi64(I[1][k],B)),_mm512_permutexvar_epi64(I[2][k],C)); int64_t w=_mm512_mask_reduce_min_epi64(mm,v);
            if(w<=0){ z1+=__builtin_popcount(_mm512_mask_cmp_epi64_mask(mm,v,_mm512_setzero_si512(),_MM_CMPINT_EQ)); g1+=__builtin_popcount(_mm512_mask_cmp_epi64_mask(mm,v,_mm512_setzero_si512(),_MM_CMPINT_LT)); __mmask8 gr=_mm512_mask_cmp_epi64_mask(mm,v,_mm512_setzero_si512(),_MM_CMPINT_NLE); if(gr) p1_=std::min(p1_,(int64_t)_mm512_mask_reduce_min_epi64(gr,v)); } else p1_=std::min(p1_,w);
            if(w<m1){ m1=w; alignas(64) int64_t t[8]; _mm512_store_si512(t,v); for(int l=0;l<8;l++) if((mm>>l&1)&&t[l]==w){ xf=f; xh=h*27+k*8+l; break; } } } } }
#pragma omp critical
      { nz+=z1; ng+=g1; pos=std::min(pos,p1_); if(m1<mi){ mi=m1; wf=xf; wh=xh; } } }
    aus[4*d]=mi; aus[4*d+1]=nz; aus[4*d+2]=ng; aus[4*d+3]=pos; wo[2*d]=wf; wo[2*d+1]=wh; } }
