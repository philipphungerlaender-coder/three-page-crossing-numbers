// Diagonale der Gauss-Newton-Matrix: Summe ueber Paare g_e * (dP_e/dU_zk)^2 (Naeherung: Treffer einzeln)
#include <cstdint>
extern "C" void phess(long N,const int32_t*x,const int32_t*y,const double*g,int H,const int32_t*B,int KB,const double*U,double*h){
  for(long e=0;e<N;e++){ if(g[e]==0) continue; const int32_t*bx=B+(long)x[e]*H,*by=B+(long)y[e]*H; for(int q=0;q<H;q++){ double*px=h+(long)bx[q]*KB,*py=h+(long)by[q]*KB; const double*ux=U+(long)bx[q]*KB,*uy=U+(long)by[q]*KB; for(int k=0;k<KB;k++){ px[k]+=g[e]*uy[k]*uy[k]; py[k]+=g[e]*ux[k]*ux[k]; } } } }
