// Exakte Pruefung in 64-Bit-Zahlen: N = a (982 C - 1581) + b (V_i U_j + V_j U_i) - Summe ueber die neun Eintraege von S (S = Summe e_k T_k T_k', q x q)
// fuer alle Paare i <= j mit 2 C <= s_i + s_j. Rueckgabe: Anzahl der Paare, Anzahl negativer, Anzahl Nullen, kleinster Wert (gesamt und ohne die markierten Typen)
#include <omp.h>
#include <stdint.h>
#include <vector>
#include <algorithm>
extern "C" void pruef(int n,int q,const uint8_t*C,const int*sb,const int*s0,const int*s1,const int*s2,const int64_t*S,const int64_t*V,const int64_t*U,int64_t a,int64_t b,const uint8_t*mark,int64_t*aus,int*bi,int*bj){
  int64_t paare=0,neg=0,nul=0,kl=INT64_MAX,klf=INT64_MAX; int wi=-1,wj=-1;
#pragma omp parallel
  { std::vector<int64_t> z(q); int64_t p=0,ne=0,nu=0,k1=INT64_MAX,k2=INT64_MAX; int xi=-1,xj=-1;
#pragma omp for schedule(dynamic,16)
    for(int i=0;i<n;i++){ size_t z0=(size_t)i*n-(size_t)i*(i-1)/2-i; const int64_t*x0=S+(size_t)s0[i]*q,*x1=S+(size_t)s1[i]*q,*x2=S+(size_t)s2[i]*q; for(int c=0;c<q;c++) z[c]=x0[c]+x1[c]+x2[c];
      for(int j=i;j<n;j++){ int c=C[z0+j]; if(2*c>sb[i]+sb[j]) continue; int64_t N=a*(982*(int64_t)c-1581)+b*(V[i]*U[j]+V[j]*U[i])-(z[s0[j]]+z[s1[j]]+z[s2[j]]); p++; ne+=N<0; nu+=N==0; if(N<k1) k1=N; if(!(mark[i]&&mark[j])&&N<k2){ k2=N; xi=i; xj=j; } } }
#pragma omp critical
    { paare+=p; neg+=ne; nul+=nu; kl=std::min(kl,k1); if(k2<klf){ klf=k2; wi=xi; wj=xj; } } }
  aus[0]=paare; aus[1]=neg; aus[2]=nul; aus[3]=kl; aus[4]=klf; *bi=wi; *bj=wj; }
