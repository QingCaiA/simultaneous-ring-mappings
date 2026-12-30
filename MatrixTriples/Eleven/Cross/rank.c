/* Single-threaded exact cover. Mandatory columns are 286 inputs and 143 paired products. A sum may be used at most once. Swap-delete, then restore in reverse order. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef unsigned int W;
#define N 1200
#define R 90000
#define M 1500
static int n,steps,limit,depth,logg[N],opts[N][M],len[N],where[R][4],v[R][4],rem[N],pos[N],special[N],cost[N][M];
static W state;
static inline W rnd(){state^=state<<13; state^=state>>17; state^=state<<5;return state;}
static void take(int a){
 int j=pos[a];rem[j]=rem[--n];pos[rem[j]]=j;
 for(int i=0;i<len[a];i++){
  int x=opts[a][i];
  for(int k=0;k<4;k++){
   int b=v[x][k];if(b==a)continue;
   int z=where[x][k];int y=opts[b][--len[b]];
   opts[b][z]=y;
   int r = b==v[y][2] ? 2 : b==v[y][3] ? 3 : b==v[y][0] ? 0 : 1;
   where[y][r]=z;
  }
 }
}
static void put(int a){
 for(int i=len[a]-1;i>=0;i--){
  int x=opts[a][i];
  for(int k=0;k<4;k++){
   int b=v[x][k];if(b==a)continue;
   int z=where[x][k];
   if(z!=len[b]){
    int y=opts[b][z];opts[b][len[b]]=y;
    int r = b==v[y][2] ? 2 : b==v[y][3] ? 3 : b==v[y][0] ? 0 : 1;
    where[y][r]=len[b];
   }
   len[b]++;opts[b][z]=x;
  }
 }
 pos[a]=n;rem[n++]=a;
}
static int dfs(int d){
 if(d==143)return 1;
 if(d>depth)depth=d;
 if(++steps>limit)return 0;
 int a=0;int sa=1000000;
 for(int j=0;j<n;j++){int b=rem[j];if(b>=429)continue;if(!len[b])return 0;int s=len[b]-(special[b]<<13);if(s<sa){a=b;sa=s;}}
 int m=len[a];
 for(int j=0;j<m;j++){
  int x=opts[a][j],c=0;
  for(int k=0;k<4;k++){
   int b=v[x][k];if(b==a)continue;
   c+=(b<429?400000:100000)/len[b];
  }
  cost[d][j]=c*(200+(rnd()%60));
 }
 take(a);
 for(int j=0;j<m;j++){
  int best=-1,at=0;
  for(int k=0;k<m;k++)if(cost[d][k]>best){best=cost[d][k];at=k;}
  cost[d][at]=-1;
  int i=opts[a][at];
  for(int k=0;k<4;k++)if(v[i][k]!=a)take(v[i][k]);
  logg[d]=i;
  if(dfs(d+1))return 1;
  for(int k=3;k>=0;k--)if(v[i][k]!=a)put(v[i][k]);
  if(steps>=limit)return 0;
 }
 put(a);return 0;
}
EXPORT int solve(int m,int r,int *input,int *out,int bound,W seed,int *sg){
 if(m<4||m>N||r<1||r>R)return -2;
 n=m;steps=depth=0;limit=bound;state=seed;
 for(int i=0;i<n;i++){pos[i]=rem[i]=i;len[i]=0;special[i]=sg[i];}
 for(int i=0;i<r;i++)for(int k=0;k<4;k++){
  int a=input[4*i+k];if(a<0||a>=m)return -2;
  if(len[a]>=M)return -3; for(int j=0;j<k;j++)if(v[i][j]==a)return -4;
  v[i][k]=a;where[i][k]=len[a];opts[a][len[a]++]=i;
 }
 int b=dfs(0);out[0]=depth;out[1]=steps;
 if(b)for(int j=0;j<143;j++)out[j+2]=logg[j];
 return b;
}

