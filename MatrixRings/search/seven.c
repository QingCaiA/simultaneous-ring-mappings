
extern int printf(const char*,...);
typedef unsigned long long U;
int vec[81][4],J[81],D[81],P[81][81],S[81][81],G[48],neg[81],a[9],n,split;
U bit[81],mark[81];int count[9];long long steps;
int enc(int i,int j,int k,int l){return 27*((i+6)%3)+9*((j+6)%3)+3*((k+6)%3)+(l+6)%3;}
void go(int i,U used,U op,U os,U pp,U ss,int dn,int h,int t) {
 int x=a[i-1],end=(i==n||i==split);
 for(int j=0;j<(end?1:48);j++){
    int y=end?a[i==split?0:split]:G[j];
    if(!end&&(used&bit[y]))continue;
    int p=P[x][y],s=S[x][y]; steps++;
    if(!s||!mark[p]||(pp&mark[p]&&!(op&mark[p]))||(ss&mark[s]&&!(os&mark[s])))continue;
    if(!mark[s]&&h)continue;
    U b=op^mark[p],c=os^mark[s];
    if(__builtin_popcountll(b)>n-i||__builtin_popcountll(c)+(!h&&mark[s])>n-i)continue;
    int d=dn+(D[x]==2 && D[y]==2);
    if(i==n) {
      // check exact duplicates
      int ps[81]={0},st[81]={0};
      for(int k=0;k<n;k++){
        int l=k+1==split?0:k+1==n?split:k+1;
        if(ps[P[a[k]][a[l]]]++||st[S[a[k]][a[l]]]++)goto skip;
      }
      count[0]++;
      if((d+t)%2==1){
        count[1]++;
        if(count[1]<=8) {for(int k=0;k<n;k++)printf(" %d",a[k]); printf("\n");}
      }
      skip: continue;
    }
    if(i==split){
      for(int l=0;l<48;l++)if(!(used&bit[G[l]])){
        a[i]=G[l];go(i+1,used|bit[G[l]],b,c,pp|mark[p],ss|mark[s],d,h+!mark[s],t);
      }
    }else{
      a[i]=y;go(i+1,used|bit[y],b,c,pp|mark[p],ss|mark[s],d,h+!mark[s],t);
    }
 }
}
int main(){
 int v=0,u=0;
 for(int x=0;x<81;x++){
   int i=x/27,j=x/9%3,k=x/3%3,l=x%3;
   vec[x][0]=i;vec[x][1]=j;vec[x][2]=k;vec[x][3]=l;
   J[x]=enc(l,-j,-k,i);D[x]=(i*l-j*k+6)%3;neg[x]=enc(-i,-j,-k,-l);
   if(D[x]){G[v]=x;bit[x]=1ULL<<v++;}
   if(x!=J[x])mark[x]=x<J[x]?1ULL<<u++:mark[J[x]];
 }
 for(int x=0;x<81;x++)for(int y=0;y<81;y++){
   int *f=vec[x],*g=vec[J[y]];
   S[x][y]=enc(f[0]+g[0],f[1]+g[1],f[2]+g[2],f[3]+g[3]);
   P[x][y]=enc(f[0]*g[0]+f[1]*g[2],f[0]*g[1]+f[1]*g[3],f[2]*g[0]+f[3]*g[2],f[2]*g[1]+f[3]*g[3]);
 }
 for(n=5;n<=7;n+=2)for(split=0;split<=n-3;split++){
  if(split==1||split==2)continue;
  count[0]=count[1]=0;steps=0;
  for(int z=0;z<48;z++){
    int x=G[z],y=neg[x],s=S[x][y];
    if(!s)continue;
    a[0]=x;a[1]=y;go(2,bit[x]|bit[y],0,mark[s],0,mark[s],D[x]==2,!mark[s],D[x]==1);
  }
  printf("n=%d split=%d steps=%lld valid=%d parity=%d\n",n,split,steps,count[0],count[1]);
 }
}
