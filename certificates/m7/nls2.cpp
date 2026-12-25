// Hilfen fuer das Newton-Verfahren mit niedrigem Rang (K_{7,n}, Fall 2).
// paare: alle vertraeglichen Paare (Code ohne Bit 6 und ohne Bit 7) mit N = C - lam + (u v' + v u')/2 - P < rand_i*rand_j + band
// J, JT: Linearisierung N -> dN = -(dZ_i.Z_j + Z_i.dZ_j) + (v_i du_j + v_j du_i)/2
#include <immintrin.h>
#include <omp.h>
#include <stdint.h>
#include <string.h>
#include <vector>
#include <algorithm>
typedef float R;
extern "C" long paare(int n,int q,const uint8_t*Kn,const int*s0,const int*s1,const int*s2,const R*S,const R*u,const R*v,R lam,const int*cls,const R*tab,R band,long mx,int*oi,int*oj,R*on,double*kenn){
  int nt=omp_get_max_threads(); std::vector<std::vector<int>> I(nt),J(nt); std::vector<std::vector<R>> V(nt); double kl=1e9; long nv=0; const __m512 klam=_mm512_set1_ps(lam),bd=_mm512_set1_ps(band);
#pragma omp parallel reduction(min:kl) reduction(+:nv)
  { int me=omp_get_thread_num(); std::vector<R> a(q+16);
#pragma omp for schedule(dynamic,16)
    for(int i=0;i<n;i++){ size_t z0=(size_t)i*n-(size_t)i*(i-1)/2-i; const uint8_t*k=Kn+z0; const R*x0=S+(size_t)s0[i]*q,*x1=S+(size_t)s1[i]*q,*x2=S+(size_t)s2[i]*q; for(int b=0;b<q;b++) a[b]=x0[b]+x1[b]+x2[b];
      const __m512 us=_mm512_set1_ps(u[i]*0.5f),vs=_mm512_set1_ps(v[i]*0.5f),_dummy_=_mm512_setzero_ps(); (void)_dummy_; const R*tz=tab+4*cls[i]; __m512 mk=_mm512_set1_ps(1e9f);
      for(int j=i;j<n;j+=16){ int rest=n-j; __mmask16 m=rest>=16?0xFFFF:(__mmask16)((1u<<rest)-1); __m512i kk=_mm512_cvtepu8_epi32(_mm_maskz_loadu_epi8(m,k+j)); __mmask16 ok=m&~_mm512_test_epi32_mask(kk,_mm512_set1_epi32(192)); if(!ok) continue;
        const __m512i g0=_mm512_maskz_loadu_epi32(m,s0+j),g1=_mm512_maskz_loadu_epi32(m,s1+j),g2=_mm512_maskz_loadu_epi32(m,s2+j);
        __m512 p=_mm512_add_ps(_mm512_add_ps(_mm512_i32gather_ps(g0,a.data(),4),_mm512_i32gather_ps(g1,a.data(),4)),_mm512_i32gather_ps(g2,a.data(),4));
        __m512 c=_mm512_cvtepi32_ps(_mm512_and_si512(kk,_mm512_set1_epi32(31))),vj=_mm512_maskz_loadu_ps(m,v+j),uj=_mm512_maskz_loadu_ps(m,u+j);
        __m512 w=_mm512_fmadd_ps(vs,uj,_mm512_fmadd_ps(us,vj,_mm512_sub_ps(_mm512_sub_ps(c,klam),p))); mk=_mm512_mask_min_ps(mk,ok,mk,w); __m512 rj=_mm512_i32gather_ps(_mm512_maskz_loadu_epi32(m,cls+j),tz,4);
        nv+=__builtin_popcount(_mm512_mask_cmp_ps_mask(ok,w,_mm512_setzero_ps(),_CMP_LT_OQ));
        __mmask16 t=_mm512_mask_cmp_ps_mask(ok,w,_mm512_add_ps(rj,bd),_CMP_LT_OQ); if(t){ alignas(64) R wa[16]; _mm512_store_ps(wa,w); while(t){ int b=__builtin_ctz(t); t&=t-1; I[me].push_back(i); J[me].push_back(j+b); V[me].push_back(wa[b]); } } }
      kl=std::min(kl,(double)_mm512_reduce_min_ps(mk)); } }
  long c=0; for(int t=0;t<nt;t++) for(size_t e=0;e<I[t].size();e++){ if(c<mx){ oi[c]=I[t][e]; oj[c]=J[t][e]; on[c]=V[t][e]; } c++; } kenn[0]=kl; kenn[1]=(double)nv; return c; }
extern "C" void J(long m,int r,const int*I,const int*Jx,const R*Z,const R*v,const R*dZ,const R*du,R*o){
#pragma omp parallel for schedule(static)
  for(long e=0;e<m;e++){ int i=I[e],j=Jx[e]; const R*a=Z+(size_t)i*r,*b=Z+(size_t)j*r,*da=dZ+(size_t)i*r,*db=dZ+(size_t)j*r; __m512 s=_mm512_setzero_ps(); int k=0; for(;k+16<=r;k+=16) s=_mm512_fmadd_ps(_mm512_loadu_ps(a+k),_mm512_loadu_ps(db+k),_mm512_fmadd_ps(_mm512_loadu_ps(da+k),_mm512_loadu_ps(b+k),s));
    if(k<r){ __mmask16 mm=(1u<<(r-k))-1; s=_mm512_fmadd_ps(_mm512_maskz_loadu_ps(mm,a+k),_mm512_maskz_loadu_ps(mm,db+k),_mm512_fmadd_ps(_mm512_maskz_loadu_ps(mm,da+k),_mm512_maskz_loadu_ps(mm,b+k),s)); } o[e]=-_mm512_reduce_add_ps(s)+0.5f*(v[i]*du[j]+v[j]*du[i]); } }
extern "C" void JT(long m,int n,int r,const int*I,const int*Jx,const R*Z,const R*v,const R*y,R*G,R*gu){
  int nt=omp_get_max_threads(); std::vector<std::vector<R>> Gt(nt),gt(nt);
#pragma omp parallel
  { int me=omp_get_thread_num(); Gt[me].assign((size_t)n*r,0.f); gt[me].assign(n,0.f); R*g=Gt[me].data(),*h=gt[me].data();
#pragma omp for schedule(static)
    for(long e=0;e<m;e++){ R w=y[e]; if(w==0.f) continue; int i=I[e],j=Jx[e]; const R*a=Z+(size_t)i*r,*b=Z+(size_t)j*r; R*ga=g+(size_t)i*r,*gb=g+(size_t)j*r; __m512 ww=_mm512_set1_ps(-w); int k=0;
      for(;k+16<=r;k+=16){ _mm512_storeu_ps(ga+k,_mm512_fmadd_ps(ww,_mm512_loadu_ps(b+k),_mm512_loadu_ps(ga+k))); _mm512_storeu_ps(gb+k,_mm512_fmadd_ps(ww,_mm512_loadu_ps(a+k),_mm512_loadu_ps(gb+k))); }
      if(k<r){ __mmask16 mm=(1u<<(r-k))-1; _mm512_mask_storeu_ps(ga+k,mm,_mm512_fmadd_ps(ww,_mm512_maskz_loadu_ps(mm,b+k),_mm512_maskz_loadu_ps(mm,ga+k))); _mm512_mask_storeu_ps(gb+k,mm,_mm512_fmadd_ps(ww,_mm512_maskz_loadu_ps(mm,a+k),_mm512_maskz_loadu_ps(mm,gb+k))); }
      h[i]+=0.5f*v[j]*w; h[j]+=0.5f*v[i]*w; }
#pragma omp for schedule(static)
    for(int i=0;i<n;i++){ R*o=G+(size_t)i*r; memset(o,0,sizeof(R)*r); R s=0; for(int t=0;t<nt;t++){ if(Gt[t].empty()) continue; const R*x=Gt[t].data()+(size_t)i*r; for(int k=0;k<r;k++) o[k]+=x[k]; s+=gt[t][i]; } gu[i]=s; } } }
