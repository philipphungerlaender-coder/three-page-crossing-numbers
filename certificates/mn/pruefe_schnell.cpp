// Exakte Pruefung nach den Definitionen aus Terms.lean/Config.lean: H >= 0 fuer alle 5 Reihenfolgen und alle 3^12 Seitenwahlen bis auf Umbenennen der Seiten.
// g++ -O3 -march=native -fopenmp pruefe_schnell.cpp -o pruefe_schnell ; Aufruf: pruefe_schnell tabellen.txt cA cB cP cQ
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <algorithm>
#include <cstring>
#include <array>
#include <cmath>
typedef int64_t I; typedef __int128 L;
static bool cyc(int x,int y,int z){return (x<y&&y<z)||(y<z&&z<x)||(z<x&&x<y);} static bool cy(int o,int x,int y,int z){return o?cyc(z,y,x):cyc(x,y,z);}
static int gap5(int o,const int*r,int z){ for(int k=0;k<4;k++) if(cy(o,r[k],z,r[k+1])) return k; return 4; }
static int gap3(int o,const int*r,int z){ if(cy(o,r[0],z,r[1])) return 0; if(cy(o,r[1],z,r[2])) return 1; return 2; }
static int gg(int g,int h,bool b){ return g==h?2*g+(b?0:1):6+2*g+(h==(g+1)%3?0:1); }
std::map<int,std::vector<I>> G1[2],G2,G3; // Gram-Matrizen
static std::vector<I> gram(const std::vector<std::vector<int>>&X){ int n=X[0].size(); std::vector<I> Q((size_t)n*n,0);
#pragma omp parallel for
  for(int i=0;i<n;i++) for(auto&x:X){ I a=x[i]; if(!a) continue; for(int j=0;j<n;j++) Q[(size_t)i*n+j]+=a*x[j]; } return Q; }
int main(int c,char**v){ FILE*f=fopen(v[1],"r"); I cA=atoll(v[2]),cB=atoll(v[3]),cP=c>4?atoll(v[4]):0,cQ=c>5?atoll(v[5]):0; int art,w,p,m; size_t zahl=0; int mx=0;
  while(fscanf(f,"%d %d %d %d",&art,&w,&p,&m)==4){ int n=art==1?135:art==2?405:972; std::vector<std::vector<int>> X(m,std::vector<int>(n)); for(auto&x:X) for(int&a:x){ if(fscanf(f,"%d",&a)!=1) return 1; zahl++; mx=std::max(mx,abs(a)); } if(!m) continue; auto Q=gram(X); if(art==1) G1[w][p]=Q; else if(art==2) G2[p]=Q; else G3[p]=Q; }
  printf("%zu Zahlen, groesste %d, Typen %zu %zu %zu %zu\n",zahl,mx,G1[0].size(),G1[1].size(),G2.size(),G3.size());
  int P3[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}; std::vector<std::vector<int>> P4; { std::vector<int> q={0,1,2,3}; do P4.push_back(q); while(std::next_permutation(q.begin(),q.end())); }
  int wa[5][3]={{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,4}}, wb[5][4]={{3,4,5,6},{2,4,5,6},{2,3,5,6},{2,3,4,6},{1,3,5,6}}; I gmin=INT64_MAX; I neg=0,scharf=0; double smax=0;
  auto ren=[](int s,int p,const int*L,int n,int y){ int q=-1; for(int i=0;i<n;i++) if(L[i]!=p){q=L[i];break;} if(q<0) q=(p+s)%3; return y==p?0:y==q?1:2; };
  for(int W=0;W<5;W++){ const int*x=wa[W],*y=wb[W];
    // Liste der Auftritte: nur Reihenfolgen mit erfuellter Kreisbedingung
    struct A1{int w,o,i[3],j[4],g,h;}; std::vector<A1> a1; struct A2{int o,i[3],j[4],g,h;}; std::vector<A2> a2,a3; std::vector<std::array<int,4>> a0;
    for(auto&s:P3) for(auto&t:P4){ if(cyc(x[s[0]],x[s[1]],y[t[0]])!=cyc(x[s[0]],y[t[1]],y[t[0]])) a0.push_back({s[0],s[1],t[0],t[1]});
      for(int o=0;o<2;o++){ for(int ww=0;ww<2;ww++){ int r[5]={x[s[0]],x[s[1]],ww?y[t[0]]:x[s[2]],ww?x[s[2]]:y[t[0]],y[t[1]]}; if(cy(o,r[0],r[1],r[2])&&cy(o,r[0],r[2],r[3])&&cy(o,r[0],r[3],r[4])) a1.push_back({ww,o,{s[0],s[1],s[2]},{t[0],t[1],t[2],t[3]},gap5(o,r,y[t[2]]),gap5(o,r,y[t[3]])}); }
        int r[5]={x[s[0]],y[t[0]],y[t[1]],y[t[2]],y[t[3]]}; if(cy(o,r[0],r[1],r[2])&&cy(o,r[0],r[2],r[3])&&cy(o,r[0],r[3],r[4])) a2.push_back({o,{s[0],s[1],s[2]},{t[0],t[1],t[2],t[3]},gap5(o,r,x[s[1]]),gap5(o,r,x[s[2]])});
        if(cy(o,r[0],r[1],r[2])){ auto g33=[&](int a,int b){ int g=gap3(o,r,a),h=gap3(o,r,b); return gg(g,h,cy(o,r[g],a,b)); }; a3.push_back({o,{s[0],s[1],s[2]},{t[0],t[1],t[2],t[3]},g33(x[s[1]],y[t[2]]),g33(x[s[2]],y[t[3]])}); } } }
    printf("Reihenfolge %d: Auftritte %zu %zu %zu %zu\n",W,a0.size(),a1.size(),a2.size(),a3.size());
#pragma omp parallel for schedule(dynamic,2048) reduction(min:gmin) reduction(+:neg,scharf) reduction(max:smax)
    for(int k=0;k<531441;k++){ int C[3][4]; int q=k; for(int i=0;i<3;i++) for(int j=0;j<4;j++){ C[i][j]=q%3; q/=3; }
      { int mp[3]={-1,-1,-1},nx=0; bool ok=true; for(int i=0;i<3&&ok;i++) for(int j=0;j<4;j++){ if(mp[C[i][j]]<0) mp[C[i][j]]=nx++; if(mp[C[i][j]]!=C[i][j]){ok=false;break;} } if(!ok) continue; }
      I h=0; for(auto&a:a0) h+=C[a[0]][a[2]]==C[a[1]][a[3]]; h=h*cA-144*cB; { I na=0,nb=0; for(int i=0;i<3;i++) for(int j=0;j<4;j++){ for(int l=0;l<j;l++) na+=C[i][j]==C[i][l]; for(int l=0;l<i;l++) nb+=C[i][j]==C[l][j]; } h-=8*na*cP+12*nb*cQ; } I s=0;
      for(auto&a:a1){ int e[6]; for(int i=0;i<3;i++) for(int j=0;j<2;j++) e[2*i+j]=C[a.i[i]][a.j[j]]; int pat=0; bool ein=true; for(int z=0;z<6;z++){ pat=3*pat+ren(1,e[0],e+1,5,e[z]); ein&=e[z]==e[0]; } auto it=G1[a.w].find(pat); if(it==G1[a.w].end()) continue;
        for(int t=1;t<=(ein?2:1);t++){ int u=0,u2=0; for(int i=0;i<3;i++){ u=3*u+ren(t,e[0],e+1,5,C[a.i[i]][a.j[2]]); u2=3*u2+ren(t,e[0],e+1,5,C[a.i[i]][a.j[3]]); } s+=it->second[(size_t)(a.g*27+u)*135+a.h*27+u2]; } }
      for(auto&a:a2){ int e[4]; for(int j=0;j<4;j++) e[j]=C[a.i[0]][a.j[j]]; int pat=0; bool ein=true; for(int z=0;z<4;z++){ pat=3*pat+ren(1,e[0],e+1,3,e[z]); ein&=e[z]==e[0]; } auto it=G2.find(pat); if(it==G2.end()) continue;
        for(int t=1;t<=(ein?2:1);t++){ int u=0,u2=0; for(int j=0;j<4;j++){ u=3*u+ren(t,e[0],e+1,3,C[a.i[1]][a.j[j]]); u2=3*u2+ren(t,e[0],e+1,3,C[a.i[2]][a.j[j]]); } s+=it->second[(size_t)(a.g*81+u)*405+a.h*81+u2]; } }
      for(auto&a:a3){ int e[2]={C[a.i[0]][a.j[0]],C[a.i[0]][a.j[1]]}; int pat=ren(1,e[0],e+1,1,e[1]); bool ein=e[0]==e[1]; auto it=G3.find(pat); if(it==G3.end()) continue;
        for(int t=1;t<=(ein?2:1);t++){ auto F=[&](int i,int j){ return ((ren(t,e[0],e+1,1,C[i][a.j[0]])*3+ren(t,e[0],e+1,1,C[i][a.j[1]]))*3+ren(t,e[0],e+1,1,C[a.i[0]][j]))*3+ren(t,e[0],e+1,1,C[i][j]); }; s+=it->second[(size_t)(a.g*81+F(a.i[1],a.j[2]))*972+a.h*81+F(a.i[2],a.j[3])]; } }
      h-=s; if(h<gmin) gmin=h; if(h<0) neg++; if(h==0) scharf++; double sm=(double)(s<0?-s:s); if(sm>smax) smax=sm; } }
  printf("kleinster Wert %lld (geteilt durch 72 cA: %.3e), negativ %lld, genau 0 %lld, groesster Betrag der Summe %.3e (2^%.1f)\n",(long long)gmin,(double)gmin/(72.0*cA),(long long)neg,(long long)scharf,smax,std::log2(smax)); return neg>0; }
