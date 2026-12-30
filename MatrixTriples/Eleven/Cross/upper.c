/* Single-threaded exact cover. Columns in the first half encode inputs, the other two quarters encode paired products and sums. Swap-delete, then restore in reverse order. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef unsigned int W;
#define N 5268
#define R 17600000
#define M 18000
static int n,steps,limit,depth,logg[N],opts[N][M],len[N],rem[N],pos[N],special[N],cost[1317][M];
static unsigned short where[R][4],v[R][4],partner[R];
static W state;
static inline W rnd(){state^=state<<16; state^=state>>17; state^=state<<5;return state;}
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
static int attempts,used,*upper;
static int dfs(int d){
 if(n==0)return 1;
 if(d>depth)depth=d;
 if(++steps>limit)return 0;
 int a=rem[0];int sa=1000000;
 for(int j=0;j<n;j++){int b=rem[j];if(!len[b])return 0;int s=len[b]-(special[b]<<16)+((d<970&&upper[b])?30000:0);if(s<sa){a=b;sa=s;}}
 int m=len[a];
 for(int j=0;j<m;j++){
  int x=opts[a][j],c=0;
  for(int k=0;k<4;k++){
   int b=v[x][k];if(b==a)continue;
   c+=(d<900&&upper[b]?0:400000/len[b]);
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
  if (d==1056){
   for(attempts=1;attempts<=50;attempts++){
    used+=steps;steps=0;
    if(dfs(d+1))return 1;
   }
   return 0;
  }else if(dfs(d+1))return 1;
  for(int k=3;k>=0;k--)if(v[i][k]!=a)put(v[i][k]);
  if(steps>=limit){if(d>=1057)put(a);return 0;}
 }
 put(a);return 0;
}

static int code(int a,int b,int c,int d){
 return ((a%11*11+b%11)*11+c%11)*11+d%11;
}
/* Enumerate the five relative scales for each pair of input orbits.
   py stores the indices of product J-pairs, sy those of sum J-pairs.
   yy[5*j+h] = adj(h times the representative j), in the order of H. */
EXPORT int solve(int *xx,int *yy,int *zz,int *py,int *sy,int *sg,int *out,int bound,W seed){
 upper=sg+N;n=N;steps=depth=0;limit=bound;state=seed;
 for(int i=0;i<n;i++){pos[i]=rem[i]=i;len[i]=0;special[i]=sg[i];}
 int t=0;
 for(int i=0;i<N/2;i++){
  int x=xx[i], a=x/1331, b=x/121%11, c=x/11%11, d=x%11;
  for(int j=i+1;j<N/2;j++)if(sg[i]==sg[j]){
   for(int h=0;h<5;h++){
    int y=yy[5*j+h],e=y/1331,f=y/121%11,g=y/11%11,l=y%11;
    int p=py[code(a*e+b*g,a*f+b*l,c*e+d*g,c*f+d*l)];
    int s=sy[code(a+e,b+f,c+g,d+l)];
    if(p<0||s<0)continue;
    if(t>=R)return -2;
    v[t][0]=i;v[t][1]=j;v[t][2]=p;v[t][3]=s;partner[t]=zz[5*j+h];
    for(int k=0;k<4;k++){
     int b=v[t][k];if(b>=N||len[b]>=M)return -3;
     where[t][k]=len[b];opts[b][len[b]++]=t;
    }
    t++;
   }
  }
 }
 out[0]=t;
 used=0;attempts=0;int b=dfs(0);out[1]=depth;out[2]=used+steps;out[2924]=attempts;
 if(b)for(int j=0;j<N/4;j++){
  out[3+2*j]=xx[v[logg[j]][0]];
  out[4+2*j]=partner[logg[j]];
 }
 return b;
}
