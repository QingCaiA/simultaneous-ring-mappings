/* single-worker constrained exact cover for the upper triangular block. */
extern int printf(const char*,...);
extern int scanf(const char*,...);
#define M 800
#define N 9000
#define E 200
unsigned seed;
unsigned rnd(void){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
int v[N][5],inc[M][E],deg[M],len[N],quota[M],low[M],sol[E],opt[E][E],num,lim,n,remaining,best,tries;
int ok(int i){
  int *r=v[i],k=r[0];
  return quota[k]&&low[k]<=i&&quota[r[1]]&&quota[r[2]]&&quota[r[3]]&&(len[i]==4||quota[r[4]]);
}
int solve(int t){
  if(t<best)best=t;
  if(!t)return 1;
  if(++tries>lim)return 0;
  int h=E+1,z=-1;
  for(int j=0;j<n;j++)if(quota[j]){
    int c=0;
    for(int k=0;k<deg[j];k++)if(ok(inc[j][k])&&++c>=h)break;
    if(c<quota[j]&&c<h)return 0;
    if(c<h)z=j,h=c;
  }
  if(z<0)return 0;
  int *L=opt[t],sz=0;
  for(int j=0;j<deg[z];j++){int i=inc[z][j];if(ok(i))L[sz++]=i;}
  while(sz>0&&tries<lim){
    int kk=rnd()%sz,i=L[kk];L[kk]=L[--sz];
    int *r=v[i],a=low[z]; if(r[0]==z)low[z]=i+1;
    for(int j=0;j<len[i];j++)quota[r[j]]--;
    sol[t]=i;
    if(solve(t-1))return 1;
    low[z]=a;
    for(int j=0;j<len[i];j++)quota[r[j]]++;
  }
  return 0;
}
int main(void){
  int reps;
  if(scanf("%u%d%d%d%d%d",&seed,&lim,&reps,&n,&num,&remaining)!=6||n>M||num>N||remaining>=E)return 2;
  for(int j=0;j<n;j++)if(scanf("%d",&quota[j])!=1)return 3;
  for(int i=0;i<num;i++){
    if(scanf("%d",&len[i])!=1||len[i]<4||len[i]>5)return 4;
    for(int k=0;k<len[i];k++){
      int a;if(scanf("%d",&a)!=1||a<0||a>=n||deg[a]>=E)return 5;
      inc[a][deg[a]++]=i;v[i][k]=a;
    }
  }
  best=E;
  for(int b=0;b<reps;b++){
    tries=0;
    if(solve(remaining)){
      printf("YES %d %d\n",b,tries);
      for(int j=remaining;j>0;j--)printf("%d ",sol[j]);
      printf("\n");
      return 0;
    }
    if(tries<lim)break;
  }
  printf("no %d %d\n",best,tries);return 0;
}
