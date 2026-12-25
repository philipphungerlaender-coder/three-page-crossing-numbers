// ADMM-Durchlauf fuer K_{7,n}, Fall 2, zeilenweise ueber das obere Dreieck (gepackt), AVX-512.
// Code je Paar: Bits 0-4 Kosten, Bit 6 unvertraeglich (keine Bedingung), Bit 7 vorgeschriebene Null.
// X = C - lam + (u v' + v u')/2 - (1+tau) P - L',  Y = max(rand - X, 0) bzw. -X bei Null, P = Phi S Phi'.
// modus 0: nur ev = Y v.   modus 1: dazu H (Phi' Y Phi = H + H'), Kennzahlen des wahren Abstands und L' <- (1-tau) L' - tau^2 P + tau Y.
#include <immintrin.h>
#include <omp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <vector>
#include <algorithm>
typedef float R;
extern "C" void lauf(int n,int q,const uint8_t*Kn,R*L,const int*s0,const int*s1,const int*s2,const R*S,const R*u,const R*v,R lam,const R*rand_i,R tau,int modus,double*ev,R*H,double*kenn){
  int nt=omp_get_max_threads(); std::vector<std::vector<double>> evt(nt,std::vector<double>(n,0.0)); std::vector<std::vector<R>> Ht(nt);
  double kl=1e9,nu=0,yy=0; long nz=0; const __m512 klam=_mm512_set1_ps(lam),et=_mm512_set1_ps(1+tau),nul=_mm512_setzero_ps(),emt=_mm512_set1_ps(1-tau),t2=_mm512_set1_ps(tau*tau),tt=_mm512_set1_ps(tau);
#pragma omp parallel reduction(min:kl) reduction(max:nu) reduction(+:nz,yy)
  { int me=omp_get_thread_num(); double*evl=evt[me].data(); if(modus) Ht[me].assign((size_t)q*q,0.f); R*Hm=modus?Ht[me].data():0;
    std::vector<R> a(q+16),z(q+16),evf(n+16,0.f); std::vector<int> ix(n+16); std::vector<R> yw(n+16);
#pragma omp for schedule(dynamic,16)
    for(int i=0;i<n;i++){ size_t z0=(size_t)i*n-(size_t)i*(i-1)/2-i; const uint8_t*k=Kn+z0; R*l=L+z0;     // Element (i,j) steht bei z0+j
      const R*x0=S+(size_t)s0[i]*q,*x1=S+(size_t)s1[i]*q,*x2=S+(size_t)s2[i]*q; for(int b=0;b<q;b++) a[b]=x0[b]+x1[b]+x2[b];
      const __m512 us=_mm512_set1_ps(u[i]*0.5f),vs=_mm512_set1_ps(v[i]*0.5f),vi=_mm512_set1_ps(v[i]),ri=_mm512_set1_ps(rand_i[i]); double es=0; __m512 mk=_mm512_set1_ps(1e9f),mn=nul; int cnt=0; __m512d ea=_mm512_setzero_pd();
      for(int j=i;j<n;j+=16){ int rest=n-j; __mmask16 m=rest>=16?0xFFFF:(__mmask16)((1u<<rest)-1); if(j==i&&0){} 
        __m512i kk=_mm512_cvtepu8_epi32(_mm_maskz_loadu_epi8(m,k+j)); __mmask16 frei=_mm512_test_epi32_mask(kk,_mm512_set1_epi32(64)),nl=_mm512_test_epi32_mask(kk,_mm512_set1_epi32(128)); __mmask16 ok=m&~frei,ung=ok&~nl; nl&=ok; if(!ok) continue;
        __m512 p=_mm512_add_ps(_mm512_add_ps(_mm512_i32gather_ps(_mm512_maskz_loadu_epi32(m,s0+j),a.data(),4),_mm512_i32gather_ps(_mm512_maskz_loadu_epi32(m,s1+j),a.data(),4)),_mm512_i32gather_ps(_mm512_maskz_loadu_epi32(m,s2+j),a.data(),4));
        __m512 c=_mm512_cvtepi32_ps(_mm512_and_si512(kk,_mm512_set1_epi32(31))),vj=_mm512_maskz_loadu_ps(m,v+j),uj=_mm512_maskz_loadu_ps(m,u+j),lj=_mm512_maskz_loadu_ps(m,l+j);
        __m512 au=_mm512_fmadd_ps(vs,uj,_mm512_fmadd_ps(us,vj,_mm512_sub_ps(c,klam))); __m512 x=_mm512_sub_ps(_mm512_fnmadd_ps(et,p,au),lj);
        __m512 rj=_mm512_mul_ps(ri,_mm512_maskz_loadu_ps(m,rand_i+j)); __m512 y=_mm512_maskz_max_ps(ung,_mm512_sub_ps(rj,x),nul); y=_mm512_mask_sub_ps(y,nl,nul,x);
        if(j==i){ // Diagonale zaehlt einmal
          alignas(64) R ya[16]; _mm512_store_ps(ya,y); evl[i]+=ya[0]*v[i]; __mmask16 od=m&~1; ea=_mm512_add_pd(ea,_mm512_cvtps_pd(_mm512_castps512_ps256(_mm512_maskz_mul_ps(od,y,vj)))); ea=_mm512_add_pd(ea,_mm512_cvtps_pd(_mm256_castpd_ps(_mm512_extractf64x4_pd(_mm512_castps_pd(_mm512_maskz_mul_ps(od,y,vj)),1))));
          _mm512_mask_storeu_ps(evf.data()+j,od,_mm512_fmadd_ps(y,vi,_mm512_loadu_ps(evf.data()+j)));
        } else { __m512 yv=_mm512_mul_ps(y,vj); ea=_mm512_add_pd(ea,_mm512_cvtps_pd(_mm512_castps512_ps256(yv))); ea=_mm512_add_pd(ea,_mm512_cvtps_pd(_mm256_castpd_ps(_mm512_extractf64x4_pd(_mm512_castps_pd(yv),1))));
          _mm512_mask_storeu_ps(evf.data()+j,m,_mm512_fmadd_ps(y,vi,_mm512_loadu_ps(evf.data()+j))); }
        if(modus){ __m512 w=_mm512_sub_ps(au,p); mk=_mm512_mask_min_ps(mk,ung,mk,w); mn=_mm512_mask_max_ps(mn,nl,mn,_mm512_abs_ps(w));
          _mm512_mask_storeu_ps(l+j,ok,_mm512_fmadd_ps(tt,y,_mm512_fnmadd_ps(t2,p,_mm512_mul_ps(emt,lj))));
          __mmask16 ne=_mm512_cmp_ps_mask(y,nul,_CMP_NEQ_UQ); if(ne){ _mm512_storeu_ps(yw.data()+cnt,_mm512_maskz_compress_ps(ne,y)); _mm512_storeu_si512(ix.data()+cnt,_mm512_maskz_compress_epi32(ne,_mm512_add_epi32(_mm512_set1_epi32(j),_mm512_set_epi32(15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0)))); cnt+=__builtin_popcount(ne); } }
      }
      es=_mm512_reduce_add_pd(ea); evl[i]+=es;
      if((i&63)==63){ for(int j=0;j<n;j++){ evl[j]+=evf[j]; evf[j]=0; } }
      if(modus){ kl=std::min(kl,(double)_mm512_reduce_min_ps(mk)); nu=std::max(nu,(double)_mm512_reduce_max_ps(mn)); nz+=cnt;
        if(cnt){ memset(z.data(),0,sizeof(R)*q); double s2q=0; for(int c=0;c<cnt;c++){ int j=ix[c]; R y=yw[c]; s2q+=(double)y*y; if(j==i) y*=0.5f; z[s0[j]]+=y; z[s1[j]]+=y; z[s2[j]]+=y; } yy+=s2q;
          for(int f:{s0[i],s1[i],s2[i]}){ R*h=Hm+(size_t)f*q; for(int b=0;b<q;b++) h[b]+=z[b]; } } }
    }
    for(int j=0;j<n;j++) evl[j]+=evf[j];
  }
  memset(ev,0,sizeof(double)*n); for(auto&e:evt) for(int i=0;i<n;i++) ev[i]+=e[i];
  if(modus){ memcpy(H,Ht[0].data(),sizeof(R)*q*(size_t)q); for(int t=1;t<nt;t++) if(!Ht[t].empty()) for(size_t b=0;b<(size_t)q*q;b++) H[b]+=Ht[t][b]; kenn[0]=kl; kenn[1]=nu; kenn[2]=(double)nz; kenn[3]=yy; }
}
