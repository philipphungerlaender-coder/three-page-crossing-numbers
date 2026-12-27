// P(x,y) = Summe_h <U[h x], U[h y]>, U als [NT][KB] float, KB = 8 oder 16. Wert und Gradient ueber Paarlisten, volle Suche nach Paaren mit kleinem Schlupf
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <omp.h>
#include <immintrin.h>
using namespace std;
extern "C" void pwert(long N,const int32_t*x,const int32_t*y,int H,const int32_t*B,long NT,int KB,const float*U,float*out){
#pragma omp parallel for schedule(static,256)
  for(long e=0;e<N;e++){ __m512 s=_mm512_setzero_ps(); const int32_t*bx=B+(long)x[e]*H,*by=B+(long)y[e]*H; if(KB==16) for(int h=0;h<H;h++) s=_mm512_fmadd_ps(_mm512_loadu_ps(U+(long)bx[h]*16),_mm512_loadu_ps(U+(long)by[h]*16),s);
    else { __m256 t=_mm256_setzero_ps(); for(int h=0;h<H;h++) t=_mm256_fmadd_ps(_mm256_loadu_ps(U+(long)bx[h]*8),_mm256_loadu_ps(U+(long)by[h]*8),t); s=_mm512_castps256_ps512(t); s=_mm512_mask_mov_ps(_mm512_setzero_ps(),0x00FF,s); } out[e]=_mm512_reduce_add_ps(s); } }
extern "C" void pgrad(long N,const int32_t*x,const int32_t*y,const float*g,int H,const int32_t*B,long NT,int KB,const float*U,float*dU){
  int T=omp_get_max_threads(); vector<vector<float>> A(T);
#pragma omp parallel
  { int me=omp_get_thread_num(); A[me].assign((size_t)NT*KB,0.f); float*D=A[me].data();
#pragma omp for schedule(static,256)
    for(long e=0;e<N;e++){ if(g[e]==0) continue; const int32_t*bx=B+(long)x[e]*H,*by=B+(long)y[e]*H; if(KB==16){ __m512 w=_mm512_set1_ps(g[e]); for(int h=0;h<H;h++){ float*px=D+(long)bx[h]*16,*py=D+(long)by[h]*16; _mm512_storeu_ps(px,_mm512_fmadd_ps(w,_mm512_loadu_ps(U+(long)by[h]*16),_mm512_loadu_ps(px))); _mm512_storeu_ps(py,_mm512_fmadd_ps(w,_mm512_loadu_ps(U+(long)bx[h]*16),_mm512_loadu_ps(py))); } }
      else { __m256 w=_mm256_set1_ps(g[e]); for(int h=0;h<H;h++){ float*px=D+(long)bx[h]*8,*py=D+(long)by[h]*8; _mm256_storeu_ps(px,_mm256_fmadd_ps(w,_mm256_loadu_ps(U+(long)by[h]*8),_mm256_loadu_ps(px))); _mm256_storeu_ps(py,_mm256_fmadd_ps(w,_mm256_loadu_ps(U+(long)bx[h]*8),_mm256_loadu_ps(py))); } } }
#pragma omp for schedule(static)
    for(long i=0;i<NT*KB;i++){ float s=0; for(int t=0;t<T;t++) s+=A[t][i]; dU[i]=s; } } }

static inline __mmask8 msk(int KB,int k){ int r=KB-k; return r>=8?0xFF:(__mmask8)((1<<r)-1); }
extern "C" void pwertd(long N,const int32_t*x,const int32_t*y,int H,const int32_t*B,long NT,int KB,const double*U,double*out){
#pragma omp parallel for schedule(static,256)
  for(long e=0;e<N;e++){ const int32_t*bx=B+(long)x[e]*H,*by=B+(long)y[e]*H; __m512d s=_mm512_setzero_pd(); for(int h=0;h<H;h++){ const double*a=U+(long)bx[h]*KB,*b=U+(long)by[h]*KB; for(int k=0;k<KB;k+=8){ __mmask8 q=msk(KB,k); s=_mm512_fmadd_pd(_mm512_maskz_loadu_pd(q,a+k),_mm512_maskz_loadu_pd(q,b+k),s);} } out[e]=_mm512_reduce_add_pd(s); } }
extern "C" void pgradd(long N,const int32_t*x,const int32_t*y,const double*g,int H,const int32_t*B,long NT,int KB,const double*U,double*dU){
  int T=omp_get_max_threads(); vector<vector<double>> A(T);
#pragma omp parallel
  { int me=omp_get_thread_num(); A[me].assign((size_t)NT*KB,0.0); double*D=A[me].data();
#pragma omp for schedule(static,256)
    for(long e=0;e<N;e++){ if(g[e]==0) continue; const int32_t*bx=B+(long)x[e]*H,*by=B+(long)y[e]*H; __m512d w=_mm512_set1_pd(g[e]); for(int h=0;h<H;h++){ double*px=D+(long)bx[h]*KB,*py=D+(long)by[h]*KB; const double*ux=U+(long)bx[h]*KB,*uy=U+(long)by[h]*KB; for(int k=0;k<KB;k+=8){ __mmask8 q=msk(KB,k); _mm512_mask_storeu_pd(px+k,q,_mm512_fmadd_pd(w,_mm512_maskz_loadu_pd(q,uy+k),_mm512_maskz_loadu_pd(q,px+k))); _mm512_mask_storeu_pd(py+k,q,_mm512_fmadd_pd(w,_mm512_maskz_loadu_pd(q,ux+k),_mm512_maskz_loadu_pd(q,py+k))); } } }
#pragma omp for schedule(static)
    for(long i=0;i<NT*KB;i++){ double s=0; for(int t=0;t<T;t++) s+=A[t][i]; dU[i]=s; } } }
