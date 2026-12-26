// Hessematrix X (x)_s Zi in svec-Koordinaten (unteres Dreieck, spaltenweise in M mit Zeilenlaenge ld ab Stelle a addiert)
#include <math.h>
#include <omp.h>
#include <vector>
extern "C" void hess(int n,const double*P,const double*Q,double*M,long ld,long a){ int N=n*(n+1)/2; std::vector<int> I(N),J(N); int c=0; for(int i=0;i<n;i++) for(int j=i;j<n;j++){ I[c]=i; J[c]=j; c++; } const double r=sqrt(2.0);
#pragma omp parallel for schedule(dynamic,8)
  for(int v=0;v<N;v++){ int k=I[v],l=J[v]; double rv=(k==l?1.0:r)*0.25; const double*Pk=P+(long)k*n,*Pl=P+(long)l*n,*Qk=Q+(long)k*n,*Ql=Q+(long)l*n; double*o=M+(a+v)*ld+a; // Spalte v, Zeilen u>=v
    int u=v; int i=k,j=l; while(i<n){ int len=n-j; double pk=Pk[i],pl=Pl[i],qk=Qk[i],ql=Ql[i]; double*w=o+u; 
#pragma omp simd
      for(int t=0;t<len;t++) w[t]+=rv*r*(pk*Ql[j+t]+Pk[j+t]*ql+pl*Qk[j+t]+Pl[j+t]*qk);
      if(i==j) w[0]+=rv*(1.0-r)*(pk*Ql[j]+Pk[j]*ql+pl*Qk[j]+Pl[j]*qk);
      u+=len; i++; j=i; } } }
// Zeilen von A: sum_k w_k * svec(sym(u_k v_k' * maske))
