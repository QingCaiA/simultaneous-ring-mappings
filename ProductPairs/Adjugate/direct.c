#include "mat.h"
#define H 1875
#define Z 135000
unsigned seed=41745;
unsigned rnd(){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
int lock[H],deg[H],head[H],inc[H][1000],cnt[H],row[Z][4],nr,ids[H],ni,s[N],best,budget,vis,num,cap=0;
int banned[Z],trail[Z],top,opts[315][1100],freec[H],at[H],nc2,expo[315];
void block(int c){
 int m=at[c],last=freec[--nc2];freec[m]=last;at[last]=m;
 for(int j=0;j<deg[c];j++){
  int e=inc[c][j];if(banned[e])continue;
  banned[e]=1;trail[top++]=e;
  int *f=row[e];cnt[f[0]]--;cnt[f[1]]--;cnt[f[2]]--;cnt[f[3]]--;
 }
}
int dfs(int rem){
 if(!rem)return 1;
 if(rem<best){best=rem;printf("min %d\n",rem);fflush(0);}
 if(++vis>budget)return 0;
 int col=0,l=10000;
 for(int i=0;i<nc2;i++){int a=freec[i];if(cnt[a]<l){col=a;l=cnt[a];if(!l)return 0;}}
 int *opt=opts[rem],t=0;
 for(int j=0;j<deg[col];j++){int e=inc[col][j];if(!banned[e])opt[t++]=e;}
 while(t&&vis<=budget){
  int u=rnd()%t,e=opt[u];opt[u]=opt[--t];
  int b=top;
  for(int k=0;k<4;k++)block(row[e][k]);
  if(dfs(rem-1)){int x=row[e][0],y=row[e][1];s[x]=y;s[y]=x;return 1;}
  for(int k=0;k<4;k++){int c=row[e][k];at[c]=nc2;freec[nc2++]=c;}
  while(top>b){int z=trail[--top];banned[z]=0;int *f=row[z];cnt[f[0]]++;cnt[f[1]]++;cnt[f[2]]++;cnt[f[3]]++;}
 }
 return 0;
}
int main(int argc,char**argv){
 setup();
 int nt=atoi(argv[1]);budget=atoi(argv[2]);seed=atoi(argv[3]);best=34;
 for(int loop=0;loop<nt;loop++){
  for(int i=0;i<N;i++){
   lock[i]=!i;lock[N+i]=lock[2*N+i]=i>=adj[i];s[i]=0;
  }
  int traces[5]={0};
  for(int d=1;d<=4;d++){
   int x;do x=rnd()%N;while(det[x]!=d||!S[x][x]||traces[S[x][x]/126]);
   traces[S[x][x]/126]=1;lock[x]=1;s[x]=x;
  }
  for(int i=0;i<H;i++)deg[i]=0;
  nr=0;nc2=0;
  for(int i=0;i<H;i++)if(!lock[i]){at[i]=nc2;freec[nc2++]=i;}
  for(int x=1;x<N;x++)if(!lock[x])for(int y=1;y<x;y++)if(!lock[y]&&!!det[x]==!!det[y]){
   int p=pi[P[x][y]]+N,t=pi[S[x][y]]+2*N;if(lock[p]||lock[t])continue;
   int *a=row[nr];a[0]=x;a[1]=y;a[2]=p;a[3]=t;
   for(int k=0;k<4;k++){int c=a[k];inc[c][deg[c]++]=nr;}
   banned[nr++]=0;
  }
  for(int j=0;j<H;j++)cnt[j]=deg[j];
  top=vis=0;
  if(dfs(nc2/4)){
   printf("found %d\n",loop);
   for(int i=0;i<N;i++)printf("%d%c",s[i],i==N-1?10:32);
   return 0;
  }
  if(loop%20==0){printf("trial %d rows %d best %d\n",loop,nr,best);fflush(0);}
 }
 return 1;
}
