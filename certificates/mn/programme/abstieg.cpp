// Koordinatenabstieg: ganzzahlige Aenderungen einzelner Eintraege der Hauptzeilen, so dass die Quadratsumme der Reste (gewichtet) sinkt
// g++ -O3 -march=native -shared -fPIC abstieg.cpp -o abstieg.so
#include <cstdint>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
extern "C" double abstieg(int64_t nb,const int64_t*k,const int64_t*r,const int64_t*ov,int64_t*v,int64_t*dv,const int64_t*ptr0,const int64_t*ptr,const int32_t*K,const int32_t*Q,const int64_t*C,const double*w,int64_t nT,int64_t*rest,int64_t grenze,int64_t runden,int64_t seed){
  // ptr0[b]+p : Anfang der Liste (K,q,c) fuer Block b, Koordinate p ; v[ov[b]+p*r[b]+j]
  std::mt19937_64 rng(seed); std::vector<std::pair<int32_t,int32_t>> L; for(int64_t b=0;b<nb;b++) for(int64_t p=0;p<k[b];p++){ int64_t a=ptr0[b]+p; if(ptr[a+1]>ptr[a]) L.push_back({(int32_t)b,(int32_t)p}); }
  std::vector<double> d(nT,0.0),e(nT,0.0); std::vector<int32_t> lis; double f=0; for(int64_t i=0;i<nT;i++) f+=w[i]*(double)rest[i]*(double)rest[i];
  for(int64_t rd=0;rd<runden;rd++){ std::shuffle(L.begin(),L.end(),rng); int64_t nz=0;
    for(auto&bp:L){ int64_t b=bp.first,p=bp.second,a=ptr0[b]+p; int64_t R=r[b]; int64_t*vb=v+ov[b]; int64_t*db=dv+ov[b];
      for(int64_t j=0;j<R;j++){ lis.clear();
        for(int64_t t=ptr[a];t<ptr[a+1];t++){ int32_t kk=K[t]; if(d[kk]==0.0&&e[kk]==0.0) lis.push_back(kk); if(Q[t]==p){ d[kk]+=2.0*C[t]*vb[p*R+j]; e[kk]+=C[t]; if(d[kk]==0.0&&e[kk]==0.0) e[kk]=1e-300; } else { d[kk]+=(double)C[t]*vb[Q[t]*R+j]; if(d[kk]==0.0&&e[kk]==0.0) e[kk]=1e-300; } }
        double A=0,B=0; for(int32_t kk:lis){ A+=w[kk]*d[kk]*d[kk]; B+=w[kk]*d[kk]*(double)rest[kk]; }
        if(A>0){ int64_t m=(int64_t)std::llround(B/A); int64_t cur=db[p*R+j]; if(cur+m>grenze) m=grenze-cur; if(cur+m<-grenze) m=-grenze-cur;
          if(m!=0){ double g=0; for(int32_t kk:lis){ double ch=m*d[kk]+(double)m*m*(std::fabs(e[kk])<0.5?0.0:e[kk]); double q=rest[kk]-ch; g+=w[kk]*(q*q-(double)rest[kk]*rest[kk]); }
            if(g<0){ for(int32_t kk:lis){ double ch=m*d[kk]+(double)m*m*(std::fabs(e[kk])<0.5?0.0:e[kk]); rest[kk]-=(int64_t)std::llround(ch); } vb[p*R+j]+=m; db[p*R+j]+=m; f+=g; nz++; } } }
        for(int32_t kk:lis){ d[kk]=0; e[kk]=0; } } }
    if(nz==0) break; }
  f=0; for(int64_t i=0;i<nT;i++) f+=w[i]*(double)rest[i]*(double)rest[i]; return f; }
