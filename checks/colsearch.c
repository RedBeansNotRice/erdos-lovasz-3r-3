// Abstract residual search for alpha=0: colour pairs of [u] with colours 0..3t-1 or none (triple i = colours 3i..3i+2).
// (d) within a triple, no two vertex-disjoint edges with different colours; (P) every x sees >= t+2 distinct colours.
// Symmetry: none used (exhaustive). Prints whether any colouring exists.
#include <stdio.h>
#include <stdlib.h>
int u,t,np,pa[64],pb[64],col[64],need; long nodes=0;
int incid[16][16],ninc[16]; // pairs at each vertex
int ok(int k){ int c=col[k]; if(c<0) return 1;
  for(int j=0;j<k;j++){ int d=col[j]; if(d<0||d==c||d/3!=c/3) continue;
    if(pa[j]!=pa[k]&&pa[j]!=pb[k]&&pb[j]!=pa[k]&&pb[j]!=pb[k]) return 0; } return 1; }
int feasible(int k){ // pairs 0..k assigned
  for(int x=0;x<u;x++){ long m=0; int fr=0; for(int i=0;i<ninc[x];i++){ int j=incid[x][i]; if(j<=k){ if(col[j]>=0) m|=1L<<col[j]; } else fr++; }
    if(__builtin_popcountl(m)+fr<need) return 0; } return 1; }
int rec(int k){ nodes++; if(k==np) return 1;
  for(int c=-1;c<3*t;c++){ if(k==0&&c>0) break; col[k]=c; if(ok(k)&&feasible(k)&&rec(k+1)) return 1; } return 0; }
int main(int argc,char**argv){ u=atoi(argv[1]); t=atoi(argv[2]); need=t+2; np=0;
  for(int a=0;a<u;a++) for(int b=a+1;b<u;b++){ pa[np]=a;pb[np]=b; incid[a][ninc[a]++]=np; incid[b][ninc[b]++]=np; np++; }
  int r=rec(0); printf("u=%d t=%d: %s (nodes=%ld)\n",u,t,r?"EXISTS":"none",nodes);
  if(r){ for(int j=0;j<np;j++) if(col[j]>=0) printf(" %d%d:%d",pa[j],pb[j],col[j]); printf("\n"); } }
