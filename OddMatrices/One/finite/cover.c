/* Local search for paired-orbit covers.  No C runtime needed.
   Every edge stores the actual relative scale as well as all four labels.
   Only a positive certificate is used.  A budget exit is inconclusive. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef unsigned int U;
typedef unsigned short S;
#define N 65000
#define R 6800000
#define Q QFIELD
#define H ((Q-1)/4)
#define M (Q*Q*Q*Q)
static U rng;
static inline U rnd(void){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
typedef struct {int a,b,c,d;} mat;
static mat A[M];
static int scale[H],*prod,*sum;
static int init(int *ph,int *p,int *s){
 for(int j=0;j<M;j++)A[j]=(mat){j/(Q*Q*Q),j/(Q*Q)%Q,j/Q%Q,j%Q};
 for(int h=0;h<H;h++)scale[h]=ph[h];
 prod=p;sum=s;return 0;
}
static int code(int a,int b,int c,int d){return ((a%Q*Q+b%Q)*Q+c%Q)*Q+d%Q;}
static int mul(int i,int j){
 mat x=A[i],z=A[j];
 return code(x.a*z.d+x.b*(Q-z.c),x.a*(Q-z.b)+x.b*z.a,
             x.c*z.d+x.d*(Q-z.c),x.c*(Q-z.b)+x.d*z.a);
}
static int add(int i,int j,int h){
 mat x=A[i],z=A[j];int a=scale[h];
 return code(x.a+a*z.d,x.b+a*(Q-z.b),x.c+a*(Q-z.c),x.d+a*z.a);
}
static int det(int i){mat x=A[i];return (x.a*x.d+x.b*(Q-x.c))%Q;}
static int nil(int i){mat x=A[i];return (x.a+x.d)%Q==0;}
static int xlist[M],pos[N],rem[N],up[N],len[N],start[N+1],seq[N],opt[4*R];
static int fast;
static int n,nt,nx,np,ns,mand,rows,stage,bound,steps,depth,rankOnly,near[4],done,minlo,hold[N];
static S v[R][4],loc[R][4],sc[R];
static inline int idx(int row,int a){
 return v[row][2]==a?2:v[row][3]==a?3:v[row][0]==a?0:1;
}
static inline int nth(int a,int j){return opt[start[a]+j];}
/* Outer reserve: c in H, d/c in {0,1,2,3}, nonzero trace. */
static int special(int x){
 if(!A[x].c||nil(x))return 0;
 for(int k=0;k<H;k++)if(A[x].c==scale[k])
   for(int j=0;j<4;j++)if(A[x].d==A[x].c*j%Q)return j+1;
 return 0;
}
static int safe[N],nsafe,cls[5];
static void take(int a){
 if(safe[a]){nsafe--;cls[safe[a]]--;}
 if(!fast||!up[a]){int j=pos[a];rem[j]=rem[--n];pos[rem[j]]=j;}
 for(int i=0;i<len[a];i++){
  int x=nth(a,i);
  for(int k=0;k<4;k++){
   int b=v[x][k];if(b==a)continue;
   int z=loc[x][k],y=nth(b,--len[b]);
   opt[start[b]+z]=y;loc[y][idx(y,b)]=z;
  }
 }
}
static void put(int a){
 if(safe[a]){nsafe++;cls[safe[a]]++;}
 for(int i=len[a]-1;i>=0;i--){
  int x=nth(a,i);
  for(int k=0;k<4;k++){
   int b=v[x][k];if(b==a)continue;
   int z=loc[x][k];
   if(z!=len[b]){
    int y=nth(b,z);opt[start[b]+len[b]]=y;loc[y][idx(y,b)]=len[b];
   }
   len[b]++;opt[start[b]+z]=x;
  }
 }
 if(!fast||!up[a]){pos[a]=n;rem[n++]=a;}
}
static int link(int i,int j,int p,int s,int h){
 if(rows>=R)return -2;
 v[rows][0]=i;v[rows][1]=j;v[rows][2]=nx+p;v[rows][3]=nx+np+s;sc[rows]=h;
 for(int k=0;k<4;k++)if(++len[v[rows][k]]>=65535)return -3;
 rows++;return 0;
}
static int generate(int *xx,int *pp,int *ss){
 for(int i=0;i<5;i++)cls[i]=0;nsafe=0;nt=n=nx+np+ns;mand=(rankOnly==1||rankOnly==2)?nx+np:nt;rows=0;
 if(nt>N || nx!=2*np || (!rankOnly&&ns!=np))return -1;
 for(int j=0;j<n;j++){
  pos[j]=rem[j]=j;len[j]=0;
  int x=j<nx?xx[j]:j<nx+np?pp[j-nx]:ss[j-nx-np];
  up[j]=!rankOnly && A[x].c==0;
 safe[j]=0;if(fast && j<nx && (safe[j]=special(x))){cls[safe[j]]++;nsafe++;}
  hold[j]=rankOnly==4 ? A[x].c==0 : rankOnly==5 ? A[x].a==A[x].d : 0;
 }
 for(int i=0;i<nx;i++)for(int j=i+1;j<nx;j++){
   if(up[i]&&up[j])continue;
 /* The equal-diagonal upper triangular labels are saved for the final step. */
 if(fast && ((up[i]&&A[xx[i]].a==A[xx[i]].d)||(up[j]&&A[xx[j]].a==A[xx[j]].d)))continue;
  int a=xx[i],b=xx[j],w=mul(a,b),p=prod[w];if(p<0 || (fast && !A[w].c&&A[w].a==A[w].d))continue;
  int r=nil(a)+nil(b)-nil(w);
  if(rankOnly==1 && r!=0 && r!=2)continue;
  for(int h=0;h<H;h++){
   int u=add(a,b,h),s=sum[u];if(s<0 || (fast && !A[u].c&&A[u].a==A[u].d))continue;
   if(rankOnly==1 && r!=2*(det(u)!=0))continue;
   int t=link(i,j,p,s,h);if(t<0)return t;
  }
 }
 start[0]=0;
 for(int j=0;j<n;j++){start[j+1]=start[j]+len[j];len[j]=0;}
 for(int i=0;i<rows;i++)for(int k=0;k<4;k++){
  int a=v[i][k];loc[i][k]=len[a];opt[start[a]+len[a]++]=i;
 }
 if(fast){n=0;for(int j=0;j<nt;j++)if(!up[j]){pos[j]=n;rem[n++]=j;}}
 return 0;
}
/* One sampled first choice, then enumerate the remaining options in cyclic
   order. No list of per-level costs is stored. */
static int freeze,attempt,acc,retry;
static int dfs(int d){
 if(d==freeze||(freeze==-2&&n-nsafe<500)){
  freeze=-1;
  for(attempt=1;attempt<=retry;attempt++){
   acc+=steps;steps=0;
   if(dfs(d))return 1;
   if(steps<bound)break;
  }
  steps=bound;
  return 0;
 }
 if(d==np){done=d;return 1;}
 if(d>depth)depth=d;
 if(++steps>bound)return 0;
 int a=-1,sa=10000000,lo[3]={0,0,0};
 for(int j=0;j<n;j++){
  int b=rem[j];if(b>=mand||up[b])continue;
  if(!len[b])return 0;
  if(!up[b])lo[(b>=nx)+(b>=nx+np)]++;
  int s=len[b]+((hold[b] && np-d>stage)?100000:0);
  if(safe[b] && s>1)s+=100000; if(fast && b>=nx && s>1)s=s*8; if(s<sa){a=b;sa=s;}
 }
 if(a==-1){done=d;return 1;}
 int X=lo[0],P=lo[1],L=lo[2];
 if(X+P+L<minlo){minlo=X+P+L;for(int k=0;k<3;k++)near[k]=lo[k];near[3]=nsafe;}
 if(!rankOnly && (X<2*P-L||X<2*L-P))return 0;
 int m=len[a],at=0;U best=0;
 for(int j=0;j<m;j++){
  int x=nth(a,j),c=0;
  for(int k=0;k<4;k++){
   int b=v[x][k];if(b==a)continue;
   if(safe[b])continue; if((up[b]&&!up[a]) || (hold[b] && np-d>stage))continue;
   int w=4;
   if(!rankOnly){
    if(b<nx){w=X>P+L+2?9:(X<P+L-2?2:5);}
    if(b>=nx&&b<nx+np)w=P>L+2?6:(P<L-2?2:4);
    if(b>=nx+np)w=L>P+2?6:(L<P-2?2:4);
   }
   c+=(b<mand?100000*w:100000)/len[b];
  }
  U cost=(c+1)*(200+rnd()%60);
  if(fast){
   int i=safe[v[x][0]],j=safe[v[x][1]];
   if(P+L<=25 && i!=j){
     if(i&&!(cls[i]&1))cost/=2;
     if(j&&!(cls[j]&1))cost/=2;
   }
  }
  if(cost>best){best=cost;at=j;}
 }
 take(a);
 for(int j=0;j<m;j++){
  int i=nth(a,(at+j)%m);seq[d]=i;
  for(int k=0;k<4;k++)if(v[i][k]!=a)take(v[i][k]);
  if(dfs(d+1))return 1;
  for(int k=3;k>=0;k--)if(v[i][k]!=a)put(v[i][k]);
  if(steps>=bound)break;
 }
 put(a);return 0;
}
static int emit(int *xx,int *out){
 for(int i=0;i<done;i++){
  int k=seq[i];
  out[3*i]=xx[v[k][0]];out[3*i+1]=xx[v[k][1]];out[3*i+2]=scale[sc[k]];
 }
 return done;
}
API int search(int mode,int a,int b,int c,int *xx,int *pp,int *ss,
               int *ph,int *p,int *s,int *out,int *stat,int budget,U seed,int tries){
 fast=mode==6;rankOnly=fast?0:mode;nx=a;np=b;ns=c;init(ph,p,s);rng=seed;
 int t=generate(xx,pp,ss);stat[0]=rows;if(t<0)return t;
 bound=budget;depth=-1;stat[2]=0;minlo=N+1;
 acc=attempt=0;retry=tries;freeze=mode==3 && np>115?np-105:-1;
 stage=Q==13?24:60;
 if(mode==4)freeze=np-119;
 if(mode==5)freeze=np-(Q==13?76:146);
 if(mode==6)freeze=-2;
 for(int i=1;i<=tries;i++){
  steps=0;int pass=dfs(0);stat[1]=depth;stat[2]+=steps+acc;stat[3]=attempt?attempt:i;
  for(int k=0;k<4;k++)stat[4+k]=near[k];
  if(pass)return emit(xx,out);
  if(attempt)return 0;
  if(steps<budget)return 0;
 }
 return 0;
}
/* The first prefix avoids upper triangular labels. The second (negative goal)
   avoids equal-diagonal labels. p and s are
   scratch copies with disjoint color spaces. */
API int prefix(int a,int *xx,int *pp,int *ss,int *ph,int *p,int *s,int *out,
               int goal,U seed){
 init(ph,p,s);rng=seed;
 int m=0;
 int upper=goal<0;if(upper)goal=-goal;for(int i=0;i<a;i++)if(upper?A[xx[i]].a!=A[xx[i]].d:A[xx[i]].c){
 if(Q==29&&!upper&&special(xx[i]))continue;
 xlist[m++]=xx[i];}
 for(int j=0;j<goal;j++){
  int ok=0;
  if(m<2)return -1;
  for(int k=0;k<50000;k++){
   int l=rnd()%m,r=rnd()%m;if(l==r)continue;
   if(l>r){int u=l;l=r;r=u;}
   int x=xlist[l],y=xlist[r],i=prod[mul(x,y)];
   if(i<0 || (upper?A[pp[i]].a==A[pp[i]].d:!A[pp[i]].c))continue;
   int h=rnd()%H,z=sum[add(x,y,h)];
   if(z<0 || (upper?A[ss[z]].a==A[ss[z]].d:!A[ss[z]].c))continue;
   out[3*j]=x;out[3*j+1]=y;out[3*j+2]=scale[h];
   xlist[r]=xlist[--m];xlist[l]=xlist[--m];
   for(int u=0;u<H;u++){
    int f=scale[u];mat w=A[pp[i]],e=A[ss[z]];
    prod[code(f*w.a,f*w.b,f*w.c,f*w.d)]=-1;
    prod[code(f*w.d,f*(Q-w.b),f*(Q-w.c),f*w.a)]=-1;
    sum[code(f*e.a,f*e.b,f*e.c,f*e.d)]=-1;
    sum[code(f*e.d,f*(Q-e.b),f*(Q-e.c),f*e.a)]=-1;
   }
   ok=1;break;
  }
  if(!ok)return -2;
 }
 return 1;
}
