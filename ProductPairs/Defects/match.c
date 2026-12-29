/* Construct disjoint pairs of vertices with distinct adjugate-product colours. */
extern int printf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
#define N 3000
#define H 6000
#define Z 180000
int q,n,mat[N][4],det[N],adj[N],s[N],color[N][N],need[H],active[N],num,sz;
unsigned seed=18873;
unsigned rnd(){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
int enc(int a,int b,int c,int d){return (((a+q)%q*q+(b+q)%q)*q+(c+q)%q)*q+(d+q)%q;}
int mul(int x,int y){
 int *a=mat[x],*b=mat[y];return enc(a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]);}
void use(int x,int y){s[x]=y;need[x]=need[N+color[x][y]]=0;}
int nodes[H],deg[H],inc[H][5000],used[Z],row[Z][3],hist[Z],top,vis,best;
void block(int c){
 need[c]=0;
 for(int j=0;j<deg[c];j++){
  int e=inc[c][j];if(used[e])continue;
  used[e]=1;hist[top++]=e;
  for(int k=0;k<3;k++)nodes[row[e][k]]--;
 }
}
int ids[H],ni,options[400][5000];
int dfs(int rem){
 if(!rem)return 1;
 if(rem<best){best=rem;printf("%d ",best);fflush(0);}
 if(++vis>300000)return 0;
 int col=-1,l=100000;
 for(int i=0;i<ni;i++){int a=ids[i];if(need[a]&&nodes[a]<l){col=a;l=nodes[a];if(!l)return 0;}}
 int *opt=options[rem],t=0;
 for(int j=0;j<deg[col];j++){int e=inc[col][j];if(!used[e])opt[t++]=e;}
 while(t&&vis<=300000){
  int u=rnd()%t,e=opt[u];opt[u]=opt[--t];
  int b=top;
  for(int k=0;k<3;k++)block(row[e][k]);
  if(dfs(rem-1)){int x=row[e][0],y=row[e][1];s[x]=y;s[y]=x;return 1;}
  for(int k=0;k<3;k++)need[row[e][k]]=1;
  while(top>b){int f=hist[--top];used[f]=0;for(int k=0;k<3;k++)nodes[row[f][k]]++;}
 }
 return 0;
}
int trial(int gl){
 for(int i=1;i<n;i++)if((det[i]!=0)==gl){
  need[i]=1;s[i]=0;need[N+i]=i<=adj[i];
 }
 if(gl){
  if(q%4==3){
   int a=enc(1,0,0,-1),b=enc(0,-1,1,0),c=enc(1,0,0,1),d=enc(0,1,1,0);
   use(a,b);use(b,c);use(c,d);use(d,a);
  }
  for(int i=1;i<q;i++){
   int x;do{x=rnd()%n;}while(!need[x]||det[x]!=i);
   use(x,x);
  }
 }
 num=0;for(int i=1;i<n;i++)if(need[i])active[num++]=i;
 while(num>(gl?194:300)){
  int i=rnd()%num,x=active[i],j=rnd()%num,y=active[j];
  if(x==y||!need[N+color[x][y]])continue;
  use(x,y);use(y,x);
  if(i<j){int z=i;i=j;j=z;}
  active[i]=active[--num];active[j]=active[--num];
 }
 ni=0;for(int i=0;i<H;i++)if(need[i]){ids[ni++]=i;deg[i]=nodes[i]=0;}
 if(ni!=num*3/2)return 0;
 int e=0;
 for(int i=0;i<num;i++)for(int j=0;j<i;j++){
  int x=active[i],y=active[j],c=N+color[x][y];if(!need[c])continue;
  row[e][0]=x;row[e][1]=y;row[e][2]=c;used[e]=0;
  for(int k=0;k<3;k++){int a=row[e][k];inc[a][deg[a]++]=e;nodes[a]++;}
  e++;
 }
 top=vis=0;return dfs(num/2);
}
int main(int argc,char**argv){
 q=atoi(argv[1]);if(q!=3&&q!=5&&q!=7)return 3;
 n=q*q*q*q;
 for(int x=0;x<n;x++){
  int *a=mat[x];for(int k=0,y=x;k<4;k++,y/=q)a[3-k]=y%q;
  det[x]=(q*q+a[0]*a[3]-a[1]*a[2])%q;adj[x]=enc(a[3],-a[1],-a[2],a[0]);
 }
 for(int x=0;x<n;x++)for(int y=0;y<n;y++){
  int p=mul(x,adj[y]);color[x][y]=p<adj[p]?p:adj[p];
 }
 for(int g=1;g>=0;g--){
  best=25;int i=0;
  for(;i<1800;i++)if(trial(g))break;
  if(i==1800)return 1;
  printf(" layer %d tries %d\n",g,i+1);fflush(0);
 }
 for(int i=0;i<n;i++)printf("%d%c",s[i],i==n-1?10:32);
 return 0;
}
