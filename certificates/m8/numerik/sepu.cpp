// Suche ueber alle Paare mit Typgewichten w und Nachbarbedingungen u (eine Kante wechselt die Seite):
// Wert = (w_f+w_f')/2 (C - lam) - P(f,f') - 1/2 sum_{i,q} U(f;i,q) X_d[i,T_q] - 1/2 sum_{j,q} U(f';j,q) X_d[S_q,j];  U(f;i,q) = u(f;i,q) fuer q != f_i, U(f;i,f_i) = -sum_q u(f;i,q)
#include <immintrin.h>
#include <vector>
#include <algorithm>
#include <string.h>
typedef float R;
static int m,n2,n3,nh; static std::vector<int> hi[3],msk[3]; static __m512i p0[3],p1[3];
extern "C" void initu(int mm){ m=mm; n2=1<<m; n3=1; for(int i=0;i<m;i++) n3*=3; nh=n3/27; for(int q=0;q<3;q++){ hi[q].assign(nh,0); msk[q].assign(n3,0); } for(int f=0;f<n3;f++){ int x=f; for(int i=0;i<m;i++){ msk[x%3][f]|=1<<i; x/=3; } } for(int h=0;h<nh;h++){ int x=h; for(int i=3;i<m;i++){ hi[x%3][h]|=1<<i; x/=3; } }
  for(int q=0;q<3;q++){ alignas(64) int a[32]; memset(a,0,sizeof a); for(int l=0;l<27;l++){ int x=l,s=0; for(int i=0;i<3;i++){ if(x%3==q) s|=1<<i; x/=3; } a[l]=s; } p0[q]=_mm512_load_si512(a); p1[q]=_mm512_load_si512(a+16); } }
// c: nd x n2 x n2; Utr: (3 m) x n3, Zeile 3 j + q; Uf: dasselbe; XT: nd x m x n2 (X_d[i,T]); XS: nd x n2 x m (X_d[S,j])
extern "C" long paareu(int nd,const R*c,const R*K1,const R*K2,int nr,const int*reps,const R*w,const R*Utr,const R*XT,const R*XS,R lam,R schw,long mx,int*od,int*ofs,int*oft,R*ov,R*zmin,int*zarg){ size_t nn=(size_t)n2*n2; long cnt=0; std::vector<R> buf(6*n2+64); R*cq=buf.data(),*pq=cq+3*n2+16;
  for(int z=0;z<nd*nr;z++){ int d=z/nr,f=reps[z%nr]; int S[3]={msk[0][f],msk[1][f],msk[2][f]}; const R*C=c+nn*d,*A=K1+nn*d,*B=K2+nn*d;
    for(int q=0;q<3;q++){ const R*x=C+(size_t)S[q]*n2,*a=A+(size_t)S[q]*n2,*b1=B+(size_t)S[(q+1)%3]*n2,*b2=B+(size_t)S[(q+2)%3]*n2; for(int t=0;t<n2;t++){ cq[q*n2+t]=x[t]-(q==0?lam:0); pq[q*n2+t]=a[t]+b1[t]+b2[t]; }
      for(int i=0;i<m;i++){ R u=0.5f*Utr[(size_t)(3*i+q)*n3+f]; if(u!=0){ const R*X=XT+(size_t)(d*m+i)*n2; for(int t=0;t<n2;t++) pq[q*n2+t]+=u*X[t]; } } }
    int na=0; const R*ur[32]; __m512 ko[32]; for(int j=0;j<m;j++) for(int q=0;q<3;q++){ R a=0.5f*XS[(size_t)(d*n2+S[q])*m+j]; if(a!=0){ ur[na]=Utr+(size_t)(3*j+q)*n3; ko[na++]=_mm512_set1_ps(a); } }
    R wf=w[f]; __m512 W=_mm512_set1_ps(wf),mi=_mm512_set1_ps(1e9f),sw=_mm512_set1_ps(schw),ha=_mm512_set1_ps(0.5f); R best=1e9f; int arg=-1;
    for(int h=0;h<nh;h++){ __m512 r[2]; for(int k=0;k<2;k++){ const __m512i*P=k?p1:p0; __mmask16 mk=k?0x7FF:0xFFFF; int of=h*27+16*k; __m512 cc=_mm512_setzero_ps(),pp=_mm512_setzero_ps(); for(int q=0;q<3;q++){ cc=_mm512_add_ps(cc,_mm512_permutexvar_ps(P[q],_mm512_castps256_ps512(_mm256_loadu_ps(cq+q*n2+hi[q][h])))); pp=_mm512_add_ps(pp,_mm512_permutexvar_ps(P[q],_mm512_castps256_ps512(_mm256_loadu_ps(pq+q*n2+hi[q][h])))); }
        for(int a=0;a<na;a++) pp=_mm512_fmadd_ps(ko[a],_mm512_maskz_loadu_ps(mk,ur[a]+of),pp);
        __m512 wg=_mm512_maskz_loadu_ps(mk,w+of); __m512 v=_mm512_fmsub_ps(_mm512_mul_ps(ha,_mm512_add_ps(W,wg)),cc,pp); r[k]=_mm512_mask_blend_ps(mk,_mm512_set1_ps(1e9f),v); }
      for(int k=0;k<2;k++){ if(_mm512_cmp_ps_mask(r[k],mi,_CMP_LT_OQ)){ best=_mm512_reduce_min_ps(r[k]); mi=_mm512_set1_ps(best); arg=h*27+16*k+__builtin_ctz(_mm512_cmp_ps_mask(r[k],mi,_CMP_LE_OQ)); }
        unsigned t=_mm512_cmp_ps_mask(r[k],sw,_CMP_LT_OQ); if(t){ alignas(64) R u[16]; _mm512_store_ps(u,r[k]); while(t){ int l=__builtin_ctz(t); t&=t-1; if(cnt<mx){ od[cnt]=d; ofs[cnt]=f; oft[cnt]=h*27+16*k+l; ov[cnt]=u[l]; } cnt++; } } } }
    zmin[z]=best; zarg[z]=arg; }
  return cnt; }
