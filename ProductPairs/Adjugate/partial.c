#define main oldmain
#include "direct.c"
#undef main
int minsum=311,answers[625],leaves,vs,maxdepth,nsum[H],prefix[312],cur[312],id[H],de[H],li[H][1250],tt,tk;
int count3[H],c3[H],at3[H],free3[H],nn3,removed[Z],restore[Z],top3,bestglobal;
int opts3[315][1500],tmp3[315];
void block3(int c){
 int m=at3[c],last=free3[--nn3];free3[m]=last;at3[last]=m;
 for(int j=0;j<de[c];j++){
  int e=li[c][j];if(removed[e])continue;
  removed[e]=1;restore[top3++]=e;
  int *f=row[e];count3[f[0]]--;count3[f[1]]--;count3[f[2]]--;
 }
}
void output(int ans){
 if(ans>=bestglobal)return;
 bestglobal=ans;
 printf("missing %d %d\n",2*ans,vs);
 for(int i=0;i<N;i++)printf("%d%c",s[i],i==N-1?10:32);fflush(0);
}
void finish(int rem,int err){
 if(err>=bestglobal||++vs>tk)return;
 if(!rem){output(err);return;}
 int col=0,l=10000;
 for(int i=0;i<nn3;i++){int a=free3[i];if(count3[a]<l){col=a;l=count3[a];if(!l)return;}}
 int *opt=opts3[rem],t=0,t2=l;
 for(int j=0;j<de[col];j++){int e=li[col][j];if(!removed[e]){if(!nsum[row[e][3]])opt[t++]=e;else opt[--t2]=e;}}
 for(int j=0;j<l&&vs<=tk;j++){
  int r=j+(rnd()%((j<t?t:l)-j)),e=opt[r];opt[r]=opt[j];opt[j]=e;
  int *f=row[e],a=f[3],d=err+(nsum[a]>0);
  if(d>=bestglobal)continue;
  int b=top3;
  for(int k=0;k<3;k++)block3(f[k]);
  s[f[0]]=f[1];s[f[1]]=f[0];nsum[a]++;
  finish(rem-1,d);nsum[a]--;
  for(int k=0;k<3;k++){int c=f[k];at3[c]=nn3;free3[nn3++]=c;}
  while(top3>b){int z=restore[--top3];removed[z]=0;int *g=row[z];count3[g[0]]++;count3[g[1]]++;count3[g[2]]++;}
 }
}
int trial(int cut){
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
 while(nc2>4*cut){
  int col=0,l=10000;
  for(int i=0;i<nc2;i++){
   int a=freec[i];
   if(cnt[a]<l){col=a;l=cnt[a];if(!l)return 0;}
  }
  int e=0,b=rnd()%l;
  for(int j=0;j<deg[col];j++){e=inc[col][j];if(!banned[e]&&b--==0)break;}
  for(int k=0;k<4;k++){int a=row[e][k];lock[a]=1;block(a);}
  int x=row[e][0],y=row[e][1];s[x]=y;s[y]=x;
 }
 nn3=0;
 for(int i=0;i<H;i++){
  if(i>=2*N){nsum[i]=lock[i];continue;}
  if(lock[i])continue;
  de[i]=0;at3[i]=nn3;free3[nn3++]=i;
 }
 for(int e=0;e<nr;e++){
  int *a=row[e];
  if(lock[a[0]]||lock[a[1]]||lock[a[2]])continue;
  removed[e]=0;
  for(int k=0;k<3;k++){int c=a[k];li[c][de[c]++]=e;}
 }
 for(int i=0;i<nn3;i++)count3[free3[i]]=de[free3[i]];
 top3=vs=0;
 finish(cut,0);
 return 1;
}
int main(int argc,char**argv){
 setup();seed=atoi(argv[1]);tk=atoi(argv[2]);bestglobal=90;
 for(int i=0;i<atoi(argv[3]);i++){
  int t=trial(atoi(argv[4])+(rnd()%9));
  if(i%25==0){printf("trial %d best %d\n",i,bestglobal);fflush(0);}
  if(!bestglobal)break;
 }
 return 0;
}
