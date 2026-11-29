// Brute-force check of the structure lemma for one F_i: all colourings of the pairs of [u] with colours {0,1,2} or none,
// such that no two vertex-disjoint edges have different colours. For each, check
// (S1) S<=u+2  or (S2) all coloured edges inside some 4-set  or (S3) S<=9  or (S4) S<=u+4 and some c has >=u-4 pairs of one colour.
// S = sum over x of #distinct colours at x.
#include <stdio.h>
#include <stdlib.h>
int u,np,pa[64],pb[64],col[64]; long leaves=0,bad=0;
int ok(int k){ for(int j=0;j<k;j++) if(col[j]>=0&&col[k]>=0&&col[j]!=col[k]&&pa[j]!=pa[k]&&pa[j]!=pb[k]&&pb[j]!=pa[k]&&pb[j]!=pb[k]) return 0; return 1; }
void check(){ leaves++;
  int S=0; for(int x=0;x<u;x++){ int m=0; for(int j=0;j<np;j++) if(col[j]>=0&&(pa[j]==x||pb[j]==x)) m|=1<<col[j]; S+=__builtin_popcount(m); }
  if(S<=u+2||S<=9) return;
  int used=0; for(int j=0;j<np;j++) if(col[j]>=0) used|=(1<<pa[j])|(1<<pb[j]);
  if(__builtin_popcount(used)<=4) return;
  if(S<=u+4) for(int c=0;c<u;c++) for(int a=0;a<3;a++){ int n=0; for(int j=0;j<np;j++) if(col[j]==a&&(pa[j]==c||pb[j]==c)) n++; if(n>=u-4) return; }
  bad++; if(bad<=3){ printf("COUNTEREXAMPLE u=%d S=%d:",u,S); for(int j=0;j<np;j++) if(col[j]>=0) printf(" %d%d:%d",pa[j],pb[j],col[j]); printf("\n"); } }
void rec(int k){ if(k==np){check();return;} for(int c=-1;c<3;c++){ col[k]=c; if(ok(k)) rec(k+1);} }
int main(int argc,char**argv){ u=atoi(argv[1]); np=0; for(int a=0;a<u;a++) for(int b=a+1;b<u;b++){pa[np]=a;pb[np]=b;np++;}
  rec(0); printf("u=%d: valid colourings=%ld, counterexamples=%ld\n",u,leaves,bad); }
