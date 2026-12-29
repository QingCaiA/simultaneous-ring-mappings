extern int printf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
extern int scanf(const char*,...);
#define N 625
#define min2(a,b) ((a)<(b)?(a):(b))
int mat[N][4],det[N],adj[N],mul[N][N],P[N][N],S[N][N],rot[N],pi[N],co[N],po[N],C[25],nc,O[200],no;
int enc(int a,int b,int c,int d){return (((a+100)%5*5+(b+100)%5)*5+(c+100)%5)*5+(d+100)%5;}
void setup(){
 for(int x=0;x<N;x++){
  int *a=mat[x];for(int k=0,y=x;k<4;k++,y/=5)a[3-k]=y%5;
  det[x]=(25+a[0]*a[3]-a[1]*a[2])%5;adj[x]=enc(a[3],-a[1],-a[2],a[0]);
 }
 for(int x=0;x<N;x++)for(int y=0;y<N;y++){
  int *a=mat[x],*b=mat[y];mul[x][y]=enc(a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]);
  b=mat[adj[y]];S[x][y]=enc(a[0]+b[0],a[1]+b[1],a[2]+b[2],a[3]+b[3]);
 }
 int u=enc(0,4,1,4);
 for(int x=0;x<N;x++){
  rot[x]=mul[mul[u][x]][adj[u]];
  pi[x]=min2(x,adj[x]);
  for(int y=0;y<N;y++)P[x][y]=mul[x][adj[y]];
 }
 for(int x=1;x<N;x++){
  int y=rot[x],z=rot[y];
  co[x]=min2(x,min2(y,z));
  po[x]=min2(pi[x],min2(pi[y],pi[z]));
  if(x==y)C[nc++]=x;
  else if(x==co[x]&&det[x])O[no++]=x;
 }
}
