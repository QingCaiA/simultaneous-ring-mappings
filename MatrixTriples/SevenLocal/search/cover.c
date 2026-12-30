extern int printf(const char*,...);
extern int scanf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
#define N 2401
#define M (3*N)
#define E 350000
#define K 3200
int dig[N][4],det[N],adj[N],rot[N],orb[N],joint[N],used[M];
int n,m,deg[M],pos[M],left[M],r[E][4],inc[M][K],slot[E][4],val[E],choice[240][K],path[240];
int steps,limit,low=250,trial;
unsigned seed;
unsigned rnd(void){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
int enc(int a,int b,int c,int d){return (((a+140)%7*7+(b+140)%7)*7+(c+140)%7)*7+(d+140)%7;}
int plus(int x,int y){
    int *a=dig[x],*b=dig[adj[y]];
    return enc(a[0]+b[0],a[1]+b[1],a[2]+b[2],a[3]+b[3]);
}
int prod(int x,int y){
    int *a=dig[x],*b=dig[adj[y]];
    return enc(a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]);
}
int where(int i,int a){return r[i][0]==a?0:r[i][1]==a?1:r[i][2]==a?2:3;}
void take(int a){
    int b=left[--n];left[pos[a]]=b;pos[b]=pos[a];
    for(int j=0;j<deg[a];j++){
        int k=inc[a][j];
        for(int i=0;i<4;i++){
            int c=r[k][i];if(c==a)continue;
            int f=inc[c][--deg[c]];
            int t=slot[k][i];inc[c][t]=f;slot[f][where(f,c)]=t;
        }
    }
}
void undo(int a){
    for(int j=deg[a]-1;j>=0;j--){
        int k=inc[a][j];
        for(int i=0;i<4;i++){
            int c=r[k][i];if(c==a)continue;
            int t=slot[k][i];int f=inc[c][t];
            inc[c][deg[c]]=f;slot[f][where(f,c)]=deg[c]++;
            inc[c][t]=k;
        }
    }
    pos[a]=n;left[n++]=a;
}
double reciprocal[K+1];
int dfs(int t){
    if(t<low){low=t;printf("left %d attempt %d node %d\n",low,trial,steps);fflush(0);}
    if(t==0)return 1;
    if(++steps>=limit)return 0;
    int a=-1,w=2*K+1;
    for(int j=0;j<n;j++){
        int c=left[j],d=deg[c];
        if(!d)return 0;
        if(c>=2*N||det[c%N])d+=K;
        if(d<w)w=d,a=c;
    }
    int ct=deg[a],*L=choice[t];
    for(int i=0;i<ct;i++)L[i]=inc[a][i];
    for(int i=0;i<ct;i++){
        int j=i+rnd()%(ct-i);
        if(ct>1&&(t>14||rnd()%3==0)){
            double best=-1.0;
            for(int k=i;k<ct;k++){
                int *row=r[L[k]];
                double score=-reciprocal[ct];
                for(int b=0;b<4;b++)score+=reciprocal[deg[row[b]]];
                score*=1.0+0.00028*(rnd()%1000);
                if(score>best)best=score,j=k;
            }
        }
        int f=L[j];L[j]=L[i];L[i]=f;
        path[t]=f;
        for(int l=0;l<4;l++)take(r[f][l]);
        if(dfs(t-1))return 1;
        for(int l=3;l>=0;l--)undo(r[f][l]);
        if(steps>=limit)return 0;
    }
    return 0;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    seed=atoi(argv[1]);limit=atoi(argv[2]);
    for(int x=0;x<N;x++){
        int *a=dig[x];for(int i=3,t=x;i>=0;i--,t/=7)a[i]=t%7;
        det[x]=(a[0]*a[3]-a[1]*a[2]+49)%7;
        adj[x]=enc(a[3],-a[1],-a[2],a[0]);
        rot[x]=enc(a[0]+a[2],a[1]+a[3]-a[0]-a[2],a[2],a[3]-a[2]);
    }
    for(int x=0;x<N;x++){
        orb[x]=x;
        for(int y=rot[x];y!=x;y=rot[y])if(y<orb[x])orb[x]=y;
    }
    for(int x=0;x<N;x++)joint[x]=orb[x]<orb[adj[x]]?orb[x]:orb[adj[x]];
    int q;if(scanf("%d",&q)!=1)return 3;
    while(q--){
        int x,y;if(scanf("%d%d",&x,&y)!=2||x<0||x>=N||y<0||y>=N)return 4;
        used[orb[x]]=used[N+joint[prod(x,y)]]=used[2*N+joint[plus(x,y)]]=1;
    }
    for(int a=0;a<M;a++){
        int x=a%N;
        if(used[a]||x!=(a<N?orb[x]:joint[x]))continue;
        if(x==rot[x])return 5;
        pos[a]=n;left[n++]=a;
    }
    for(int x=1;x<N;x++)if(x==orb[x]&&!used[x]){
        for(int y=1;y<N;y++)if(orb[y]>x&&!used[orb[y]]&&!!det[x]==!!det[y]){
            int p=N+joint[prod(x,y)],s=2*N+joint[plus(x,y)];
            if(used[p]||used[s])continue;
            if(m>=E)return 6;
            r[m][0]=x;r[m][1]=orb[y];r[m][2]=p;r[m][3]=s;val[m]=y;
            for(int i=0;i<4;i++){
                int a=r[m][i];
                if(deg[a]>=K)return 7;
                slot[m][i]=deg[a];inc[a][deg[a]++]=m;
            }
            m++;
        }
    }
    printf("columns %d rows %d\n",n,m);
    int d=n/4;if(d>=240||n%4)return 8;
    for(int i=1;i<=K;i++)reciprocal[i]=1.0/i;
    for(trial=1;trial<=atoi(argv[3]);trial++){
        steps=0;
        if(dfs(d)){
            printf("SUCCESS %d %d\n",trial,steps);
            for(int i=d;i>0;i--)printf("%d %d\n",r[path[i]][0],val[path[i]]);
            return 0;
        }
    }
    printf("limit\n");return 0;
}
