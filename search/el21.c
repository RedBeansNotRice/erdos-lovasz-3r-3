// Erdős #21: search for an intersecting family of M n-sets on v points with covering number >= n
// (every (n-1)-set is disjoint from some member). Cost = W*#disjoint pairs + #(n-1)-sets meeting all members.
// Simulated annealing; on cost 0 prints the family and re-verifies by brute force.
// usage: ./el21 v M n steps restarts [T0]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef uint64_t u64;
static inline u64 xs(u64 *s){ u64 x=*s; x^=x<<13; x^=x>>7; x^=x<<17; return *s=x; }
static int v, M, n; static u64 *tsets; static long ntsets; // all (n-1)-subsets of [v] as masks
static void gen(int start, int left, u64 cur){ if(!left){ tsets[ntsets++]=cur; return; } for(int i=start;i<=v-left;i++) gen(i+1,left-1,cur|(1ULL<<i)); }
static long cnt_trans(u64 *F){ long c=0; for(long t=0;t<ntsets;t++){ u64 S=tsets[t]; int ok=1; for(int i=0;i<M;i++) if(!(S&F[i])){ok=0;break;} c+=ok; } return c; }
static int disj(u64 *F){ int d=0; for(int i=0;i<M;i++) for(int j=i+1;j<M;j++) if(!(F[i]&F[j])) d++; return d; }
static u64 randset(u64 *r){ u64 m=0; int c=0; while(c<n){ int b=xs(r)%v; if(!(m>>b&1)){m|=1ULL<<b;c++;} } return m; }
static u64 warmF[64]; static int nwarm=0;
static void load_warm(const char*fn){ FILE*f=fopen(fn,"r"); if(!f){perror("warm");exit(1);} int c, cur=-1; u64 m=0; int num=0, innum=0;
  while((c=fgetc(f))!=EOF){ if(c=='{'){m=0;num=0;innum=0;} else if(c>='0'&&c<='9'){num=num*10+(c-'0');innum=1;} else if(c==','||c=='}'){ if(innum) m|=1ULL<<num; num=0; innum=0; if(c=='}') warmF[nwarm++]=m; } }
  fclose(f); (void)cur; }
int main(int argc,char**argv){
  v=atoi(argv[1]); M=atoi(argv[2]); n=atoi(argv[3]); long long steps=atoll(argv[4]); int R=atoi(argv[5]); double T0=argc>6?atof(argv[6]):3.0; if(argc>7){ load_warm(argv[7]); printf("warm: %d sets\n",nwarm); }
  double c=1; for(int i=0;i<n-1;i++) c=c*(v-i)/(i+1); tsets=malloc(sizeof(u64)*(long)(c+1)); gen(0,n-1,0);
  printf("Erdos21 search v=%d M=%d n=%d (%ld (n-1)-sets) steps=%lld R=%d\n",v,M,n,ntsets,steps,R); fflush(stdout);
  const int W=50; volatile int found=0; long gbest=1L<<60;
  #pragma omp parallel for schedule(dynamic,1)
  for(int r=0;r<R;r++){ if(found) continue;
    u64 rng=0x9E3779B97F4A7C15ULL*(r+1)^0xD1B54A32D192ED03ULL; u64 F[64], best[64];
    if(nwarm>=M){ u64 tmp[64]; memcpy(tmp,warmF,sizeof(u64)*nwarm); for(int i=0;i<M;i++){ int j=i+xs(&rng)%(nwarm-i); u64 t=tmp[i]; tmp[i]=tmp[j]; tmp[j]=t; F[i]=tmp[i]; } }
    else for(int i=0;i<M;i++) F[i]=randset(&rng);
    // incremental: cnt[t] = number of members met by transversal-candidate t
    unsigned char *cnt=malloc(ntsets); long ntr=0;
    for(long t=0;t<ntsets;t++){ int c2=0; for(int k2=0;k2<M;k2++) if(tsets[t]&F[k2]) c2++; cnt[t]=c2; if(c2==M) ntr++; }
    int dj=disj(F);
    long cost=(long)W*dj+ntr, bc=cost; memcpy(best,F,sizeof(u64)*M);
    for(long long s=0;s<steps && cost>0 && !found;s++){
      double T=T0*pow(0.02/T0,(double)s/steps);
      int i=xs(&rng)%M; u64 old=F[i];
      int a,b; do{a=xs(&rng)%v;}while(!(old>>a&1)); do{b=xs(&rng)%v;}while(old>>b&1);
      u64 nw=(old&~(1ULL<<a))|(1ULL<<b);
      int ddj=0; for(int j=0;j<M;j++) if(j!=i){ ddj += (!(nw&F[j])) - (!(old&F[j])); }
      long dtr=0; u64 ab=(1ULL<<a)|(1ULL<<b);
      for(long t=0;t<ntsets;t++){ u64 S=tsets[t]; if(!(S&ab)) continue; int o=(S&old)!=0, nn=(S&nw)!=0; if(o==nn) continue;
        int c2=cnt[t]; if(nn){ if(c2+1==M) dtr++; } else { if(c2==M) dtr--; } }
      long d=(long)W*ddj+dtr;
      if(d<=0 || exp(-(double)d/T) > (double)(xs(&rng)>>11)/9007199254740992.0){
        for(long t=0;t<ntsets;t++){ u64 S=tsets[t]; if(!(S&ab)) continue; int o=(S&old)!=0, nn=(S&nw)!=0; if(o!=nn) cnt[t]+= nn?1:-1; }
        F[i]=nw; dj+=ddj; ntr+=dtr; cost+=d; if(cost<bc){bc=cost; memcpy(best,F,sizeof(u64)*M);} }
    }
    free(cnt);
    #pragma omp critical
    { if(bc<gbest){ gbest=bc; printf("  [restart %d] best cost=%ld (disjoint pairs=%d, transversals=%ld)\n",r,bc,disj(best),cnt_trans(best)); fflush(stdout); }
      if(bc==0 && !found){ found=1; printf("*** FOUND v=%d M=%d n=%d ***\n",v,M,n);
        for(int i=0;i<M;i++){ printf("{"); int f=1; for(int b=0;b<v;b++) if(best[i]>>b&1){ printf(f?"%d":",%d",b); f=0; } printf("}%s",i+1<M?" ":"\n"); } fflush(stdout);} }
  }
  printf("DONE v=%d M=%d n=%d found=%d best=%ld\n",v,M,n,found,gbest); return 0;
}
