// g++ -O3 -march=native -fopenmp -shared -fPIC sp.cpp -o sp.so
#include <cstdint>
#include <cstring>
#include <cmath>
extern "C" {
void spmv(int64_t n,const int64_t*ip,const int32_t*ix,const float*v,const double*x,double*y){
#pragma omp parallel for schedule(dynamic,2048)
  for(int64_t i=0;i<n;i++){ double s=0; for(int64_t k=ip[i];k<ip[i+1];k++) s+=(double)v[k]*x[ix[k]]; y[i]=s; } }
// svec(A B^T + B A^T)/2 fuer Bloecke: n_b, r_b, Offsets; A,B zeilenweise
void svec2(int nb,const int64_t*n,const int64_t*r,const int64_t*oR,const int64_t*oq,const double*A,const double*B,double*q){
#pragma omp parallel for schedule(dynamic,1)
  for(int b=0;b<nb;b++){ int64_t N=n[b],Rk=r[b]; const double*a=A+oR[b],*c=B+oR[b]; double*o=q+oq[b]; const double s2=std::sqrt(2.0);
    for(int64_t i=0;i<N;i++){ const double*ai=a+i*Rk,*ci=c+i*Rk;
      for(int64_t j=i;j<N;j++){ const double*aj=a+j*Rk,*cj=c+j*Rk; double s=0; 
#pragma omp simd reduction(+:s)
        for(int64_t k=0;k<Rk;k++) s+=ai[k]*cj[k]+ci[k]*aj[k];
        *o++ = (i==j)?0.5*s:s*0.5*s2; } } } }
// Y = 2*smat(g)*R
void smatR(int nb,const int64_t*n,const int64_t*r,const int64_t*oR,const int64_t*oq,const double*g,const double*R,double*Y){
#pragma omp parallel for schedule(dynamic,1)
  for(int b=0;b<nb;b++){ int64_t N=n[b],Rk=r[b]; const double*x=R+oR[b]; double*y=Y+oR[b]; const double*o=g+oq[b]; const double s2=1/std::sqrt(2.0); std::memset(y,0,sizeof(double)*N*Rk);
    for(int64_t i=0;i<N;i++){ const double*xi=x+i*Rk; double*yi=y+i*Rk;
      for(int64_t j=i;j<N;j++){ double w=*o++; if(i==j){ w*=2;
#pragma omp simd
            for(int64_t k=0;k<Rk;k++) yi[k]+=w*xi[k]; }
        else { w*=2*s2; const double*xj=x+j*Rk; double*yj=y+j*Rk;
#pragma omp simd
            for(int64_t k=0;k<Rk;k++){ yi[k]+=w*xj[k]; yj[k]+=w*xi[k]; } } } } } }
}
