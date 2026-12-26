// g++ -O3 -march=native -fopenmp -shared -fPIC schur.cpp -o schur.so
// Schur-Komplement S_KL = tr(A_K X A_L Zi) fuer einen Block, nur K>=L in Zeile L (Zeilenweise obere Haelfte)
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <vector>
#include <immintrin.h>
#include <omp.h>
// V[p,q] = sum_k W[p,k] F[k,q], p<np, q<n ; W: np x k zeilenweise, F: k x n zeilenweise (ldf), V: np x ldv
static void mult(int np,int k,int n,const double*W,int ldw,const double*F,int ldf,double*V,int ldv,double*pack){
  for(int q0=0;q0<n;q0+=24){ int nq=std::min(24,n-q0); double*pf=pack; for(int a=0;a<k;a++){ const double*f=F+(size_t)a*ldf+q0; for(int q=0;q<24;q++) pf[a*24+q]=q<nq?f[q]:0.0; }
    for(int p0=0;p0<np;p0+=8){ int mp=std::min(8,np-p0); __m512d c[8][3]; for(int i=0;i<mp;i++) for(int j=0;j<3;j++) c[i][j]=_mm512_setzero_pd();
      if(mp==8){ __m512d c00=_mm512_setzero_pd(),c01=c00,c02=c00,c10=c00,c11=c00,c12=c00,c20=c00,c21=c00,c22=c00,c30=c00,c31=c00,c32=c00,c40=c00,c41=c00,c42=c00,c50=c00,c51=c00,c52=c00,c60=c00,c61=c00,c62=c00,c70=c00,c71=c00,c72=c00;
        const double*w0=W+(size_t)p0*ldw,*w1=w0+ldw,*w2=w1+ldw,*w3=w2+ldw,*w4=w3+ldw,*w5=w4+ldw,*w6=w5+ldw,*w7=w6+ldw;
        for(int a=0;a<k;a++){ __m512d f0=_mm512_loadu_pd(pf+a*24),f1=_mm512_loadu_pd(pf+a*24+8),f2=_mm512_loadu_pd(pf+a*24+16),b;
          b=_mm512_set1_pd(w0[a]); c00=_mm512_fmadd_pd(b,f0,c00); c01=_mm512_fmadd_pd(b,f1,c01); c02=_mm512_fmadd_pd(b,f2,c02);
          b=_mm512_set1_pd(w1[a]); c10=_mm512_fmadd_pd(b,f0,c10); c11=_mm512_fmadd_pd(b,f1,c11); c12=_mm512_fmadd_pd(b,f2,c12);
          b=_mm512_set1_pd(w2[a]); c20=_mm512_fmadd_pd(b,f0,c20); c21=_mm512_fmadd_pd(b,f1,c21); c22=_mm512_fmadd_pd(b,f2,c22);
          b=_mm512_set1_pd(w3[a]); c30=_mm512_fmadd_pd(b,f0,c30); c31=_mm512_fmadd_pd(b,f1,c31); c32=_mm512_fmadd_pd(b,f2,c32);
          b=_mm512_set1_pd(w4[a]); c40=_mm512_fmadd_pd(b,f0,c40); c41=_mm512_fmadd_pd(b,f1,c41); c42=_mm512_fmadd_pd(b,f2,c42);
          b=_mm512_set1_pd(w5[a]); c50=_mm512_fmadd_pd(b,f0,c50); c51=_mm512_fmadd_pd(b,f1,c51); c52=_mm512_fmadd_pd(b,f2,c52);
          b=_mm512_set1_pd(w6[a]); c60=_mm512_fmadd_pd(b,f0,c60); c61=_mm512_fmadd_pd(b,f1,c61); c62=_mm512_fmadd_pd(b,f2,c62);
          b=_mm512_set1_pd(w7[a]); c70=_mm512_fmadd_pd(b,f0,c70); c71=_mm512_fmadd_pd(b,f1,c71); c72=_mm512_fmadd_pd(b,f2,c72); }
        c[0][0]=c00;c[0][1]=c01;c[0][2]=c02;c[1][0]=c10;c[1][1]=c11;c[1][2]=c12;c[2][0]=c20;c[2][1]=c21;c[2][2]=c22;c[3][0]=c30;c[3][1]=c31;c[3][2]=c32;
        c[4][0]=c40;c[4][1]=c41;c[4][2]=c42;c[5][0]=c50;c[5][1]=c51;c[5][2]=c52;c[6][0]=c60;c[6][1]=c61;c[6][2]=c62;c[7][0]=c70;c[7][1]=c71;c[7][2]=c72;
      } else for(int i=0;i<mp;i++){ const double*w=W+(size_t)(p0+i)*ldw; for(int a=0;a<k;a++){ __m512d b=_mm512_set1_pd(w[a]); for(int j=0;j<3;j++) c[i][j]=_mm512_fmadd_pd(b,_mm512_loadu_pd(pf+a*24+8*j),c[i][j]); } }
      for(int i=0;i<mp;i++){ double*v=V+(size_t)(p0+i)*ldv+q0; if(nq==24){ for(int j=0;j<3;j++) _mm512_storeu_pd(v+8*j,c[i][j]); } else { alignas(64) double t[24]; for(int j=0;j<3;j++) _mm512_store_pd(t+8*j,c[i][j]); for(int q=0;q<nq;q++) v[q]=t[q]; } } } } }
extern "C" {
// rep: Vertreter der Bahnen; f*: volle symmetrische Eintraege je Nebenbedingung (nach i sortiert); r*: Eintraege mit i als Vertreternummer, Gewicht schon drin
void schur_block(int64_t n,int64_t nrep,const int32_t*rep,const double*X,const double*Zi,int64_t nc,const int32_t*con,const int64_t*fp,const int32_t*fi,const int32_t*fj,const double*fa,const int64_t*rp,const int32_t*ro,const double*ra,int64_t m,double*S,int64_t kmax){
#pragma omp parallel
  { std::vector<double> F((size_t)kmax*n),W((size_t)nrep*kmax),V((size_t)nrep*n+64),pack(24*kmax+64); std::vector<int32_t> I(kmax);
#pragma omp for schedule(dynamic,8)
    for(int64_t l=0;l<nc;l++){ int k=0; int32_t last=-1; for(int64_t e=fp[l];e<fp[l+1];e++){ if(fi[e]!=last){ last=fi[e]; I[k]=last; std::memset(&F[(size_t)k*n],0,sizeof(double)*n); k++; } double a=fa[e]; const double*x=X+(size_t)fj[e]*n; double*f=&F[(size_t)(k-1)*n]; for(int64_t q=0;q<n;q++) f[q]+=a*x[q]; }
      for(int64_t p=0;p<nrep;p++){ const double*zr=Zi+(size_t)rep[p]*n; double*w=&W[(size_t)p*k]; for(int a=0;a<k;a++) w[a]=zr[I[a]]; }
      mult((int)nrep,k,(int)n,W.data(),k,F.data(),(int)n,V.data(),(int)n,pack.data());
      double*s=S+(size_t)con[l]*m; const double*v=V.data();
      for(int64_t c=l;c<nc;c++){ double t=0; for(int64_t e=rp[c];e<rp[c+1];e++) t+=ra[e]*v[ro[e]]; s[con[c]]+=t; } } } }
}
