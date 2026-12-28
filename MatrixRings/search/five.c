
extern int printf(const char*,...);
extern int fflush(void*);
typedef unsigned long long U;
unsigned seed=249364;
unsigned rng(){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
#define N 625
#define H 2000
#define W 160000
int V[N][4],J[N],D[N],T[N],rep[N],S[N][N],P[N][N],f[N],best=0;
int enc(int a,int b,int c,int d){return 125*((a+5)%5)+25*((b+5)%5)+5*((c+5)%5)+(d+5)%5;}
typedef struct {int l[4],valid;} Row;
Row rows[W];
int A[H][N*2],n[H],unused[H],opt[H],degree[H],cnt=0;
int path[400],stack[W],top=0,visits;
int setup(){
  for(int x=0;x<N;x++){
   int i=x/125,j=x/25%5,k=x/5%5,l=x%5;
   V[x][0]=i;V[x][1]=j;V[x][2]=k;V[x][3]=l;
   J[x]=enc(l,-j,-k,i);D[x]=(i*l-j*k+20)%5;T[x]=(i+l)%5;rep[x]=x<J[x]?x:J[x];
   if(x){unused[x]=1;if(x<J[x])unused[x+N]=unused[x+2*N]=1;}
  }
  for(int x=1;x<N;x++)for(int y=1;y<N;y++){
   int *v=V[x],*w=V[J[y]];
   int s=S[x][y]=enc(v[0]+w[0],v[1]+w[1],v[2]+w[2],v[3]+w[3]);
   int p=P[x][y]=enc(v[0]*w[0]+v[1]*w[2],v[0]*w[1]+v[1]*w[3],v[2]*w[0]+v[3]*w[2],v[2]*w[1]+v[3]*w[3]);
   if(x<y&&!!D[x]==!!D[y]&&s!=J[s]&&p!=J[p]){
      int r=cnt++;rows[r]=(Row){{x,y,rep[p]+N,rep[s]+2*N},1};
      for(int j=0;j<4;j++){int a=rows[r].l[j];A[a][n[a]++]=r;degree[a]++;}
   }
  }
  return 0;
}
void cover(int c){
 unused[c]=0;
 for(int j=0;j<n[c];j++){
   int r=A[c][j];if(!rows[r].valid)continue;
   stack[top++]=r;rows[r].valid=0;
   for(int k=0;k<4;k++)degree[rows[r].l[k]]--;
 }
}
void back(int b){
 while(top>b){
   int r=stack[--top];rows[r].valid=1;
   for(int j=0;j<4;j++)degree[rows[r].l[j]]++;
 }
}
int buf[311][H];
int dfs(int step,int end,int limit,int first){
 if(step==end)return 1;
 if(step>best){best=step;if(step>277){printf("best %d\n",best);fflush(0);}}
 if(++visits>limit)return 0;
 int *lst=buf[step],m=100000,k=0;
 for(int c=1;c<3*N;c++)if(unused[c]&&(!first||(c<2*N&&!D[c%N]))){
     int d=degree[c];if(!d)return 0;
     if(d<m){m=d;k=0;}
     if(d==m)lst[k++]=c;
 }
 if(!k)return 0;
 int col=lst[rng()%k];k=0;
 for(int j=0;j<n[col];j++)if(rows[A[col][j]].valid)lst[k++]=A[col][j];
 int b=top;
 while(k&&visits<limit){
   int u=rng()%k,r=lst[u];lst[u]=lst[--k];path[step]=r;
   for(int j=0;j<4;j++)cover(rows[r].l[j]);
   if(dfs(step+1,end,limit,first))return 1;
   for(int j=0;j<4;j++)unused[rows[r].l[j]]=1;
   back(b);
 }
 return 0;
}
int main(){
 setup();
 printf("edges %d\n",cnt);fflush(0);
 for(int tr=1;tr<=150;tr++){
   int used[5]={0};
   for(int i=1;i<=4;i++){
     int x;do{x=1+rng()%(N-1);}while(D[x]!=i||!T[x]||used[T[x]]);
     cover(x);used[T[x]]=1;f[x]=J[x];
   }
   visits=0;if(dfs(0,72,50000,1)){
     if(tr%5==1){printf("trial %d first %d\n",tr,visits);fflush(0);}
     visits=0;if(dfs(72,310,120000,0)){
        for(int i=0;i<310;i++){
          int x=rows[path[i]].l[0],y=rows[path[i]].l[1];f[x]=J[y];f[y]=J[x];
        }
        printf("FOUND %d\n",tr);
        for(int x=0;x<N;x++)printf("%d%c",f[x],x==N-1?10:32);
        return 0;
     }
   }else if(tr%5==1){printf("trial %d first failed\n",tr);fflush(0);}
   for(int x=1;x<N;x++){f[x]=0;unused[x]=1;if(x<J[x])unused[x+N]=unused[x+2*N]=1;}
   back(0);
 }
 return 1;
}
