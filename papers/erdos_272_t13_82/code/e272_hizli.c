/* e272_hizli.c -- Erdos #272: hizli bagimsiz karar cozucusu (Claude, 2026-12-02, ONERI).
 *
 * Soru (kip "ns"): {1..N}'nin T farkli altkumesinden olusan, her iki uyesinin kesisimi bos olmayan
 * bir aritmetik dizi (AP) olan ve TUM uyelerinin ortak ogesi olmayan (yildizsiz) bir aile var mi?
 * Kip "all": ortak oge kosulu yok (t(N) icin; bos olmayan tum altkumeler, tekiller dahil).
 *
 * Model: kose = altkume, kenar = kesisim bos olmayan AP. Aile = T-klik.
 * Kip ns'de |A| >= 2 yeter: bir tekil {x} ailedeyse diger her uye x'i icerir (kesisim bos olamaz),
 * yani aile yildizlidir. Bos kume hic kimseyle bos olmayan kesisim vermez.
 *
 * Tasarim (ilk uygulamadan BILEREK farkli; ayrinti TASARIM.md):
 *  - Global sira: (G'deki derece ARTAN, min(m, yans(m)), m). Kok = klikin sirada en kucuk kosesi,
 *    adaylar = N(r) & {sonra gelenler}. Yansima i -> N+1-i bir otomorfizma; anahtarin ilk iki bileseni
 *    yansima-degismez oldugundan her klikin kendisi ya da yansimasi m <= yans(m) olan bir koke duser.
 *  - Her kokte ve aday kumesi en az 4 kat kuculdukce YEREL YENIDEN NUMARALAMA: aday kumesi kucuk bir
 *    bit-matrise kopyalanir, yerel derece AZALAN sirada dizilir (renklendirme sirasi).
 *  - Ust sinir: sinif-sinif aciz (greedy) renklendirme + Re-NUMBER (tek catismali takas) ile dallanma
 *    kumesinin kucultulmesi (MCS/BBMCR fikri; kendi uygulamam).
 *  - Yildizsizlik: klikin ortak maskesi cm != 0 iken, cm'deki her e icin e'yi icermeyen bir uye
 *    gelmek ZORUNDA; en az kacinicisi olan e secilir ve yalniz onun kacinicilarina dallanilir
 *    (yerel derecesi DUSUK olandan baslayarak; onceki kacinicilar sonraki dallardan cikarilir).
 *  - OpenMP: kokler tahmini is (aday sayisi) azalan sirada dinamik dagitilir.
 *  - Kok basina gunluk satiri; ayni gunluk dosyasiyla yeniden calistirinca bitmis kokler atlanir.
 *  - Parcalama: E272_SHARD_MOD / E272_SHARD_REM (kanonik kok sirasina gore).
 *
 * Kullanim: e272_hizli ns|all N T gunluk.log
 * Ortam:    OMP_NUM_THREADS, E272_SHARD_MOD, E272_SHARD_REM, E272_ORDER (asc|desc|pop; varsayilan asc),
 *           E272_RENUM (1/0, varsayilan 1), E272_REIDX (1/0, varsayilan 1)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <omp.h>

typedef uint64_t u64;

static int N, T, MODE_NS;          /* MODE_NS=1: yildizsiz */
static int M, GW;                  /* global kose sayisi, kelime */
static uint32_t *gmask;            /* global sira -> maske */
static u64 *gadj;                  /* M x GW */
static unsigned char *isap;        /* 1<<N */
static int INFRA = 1, INFRA_MAXM = 4, PRE = 1;
static int RENUM = 1, REIDX = 1, LORD = 1, AVORD = 1, REIDX_MIN = 48;
static volatile int FOUND = 0;
static uint32_t WIT[256]; static int WITN = 0;

static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
static uint32_t refl(uint32_t m){uint32_t r=0;for(int i=0;i<N;i++) if(m>>i&1) r|=1u<<(N-1-i);return r;}

static void build_isap(void){
  isap = calloc((size_t)1<<N,1);
  for (uint32_t m=1; m < (1u<<N); m++){
    int el[32],c=0; for(int i=0;i<N;i++) if(m>>i&1) el[c++]=i;
    int ok=1; if(c>=3){int d=el[1]-el[0]; for(int i=2;i<c;i++) if(el[i]-el[i-1]!=d){ok=0;break;}}
    isap[m]=ok;
  }
}

/* ---------------- yerel seviye ---------------- */
typedef struct {
  int n, W;
  u64 *adj;      /* n x W */
  uint32_t *mask;/* n */
  int *gid;      /* n: global sira indeksi */
  u64 *avoid;    /* N x W : e'yi ICERMEYEN yerel koseler */
} Level;

#define MAXLV 12
typedef struct {
  Level lv[MAXLV]; int cap[MAXLV];
  u64 **P;       /* derinlik basina aday bitseti (GW kelime) */
  u64 *U, *Q, *cls; int clsW_cap; /* renklendirme kazimasi */
  int **bv, **bc;/* derinlik basina dallanma listeleri */
  int *tmpi, *tmpd; u64 *tmpP; int *tk,*to,*tc,*ts;
  int clique[256];
  long long nodes, infra_cut;
  unsigned char *used; int *wu;
  u64 **clsd; int **av; long long pre_cut;
} Ctx;

static inline int pcW(const u64*a,int W){int s=0;for(int w=0;w<W;w++)s+=__builtin_popcountll(a[w]);return s;}

static int *g_sortkey;
static int cmp_desc_deg(const void*a,const void*b){
  int x=*(const int*)a,y=*(const int*)b;
  if(g_sortkey[x]!=g_sortkey[y]) return g_sortkey[y]-g_sortkey[x];
  return x-y;
}

static void lv_alloc(Ctx*c,int k,int n){
  if (c->cap[k] >= n) return;
  Level*L=&c->lv[k];
  free(L->adj);free(L->mask);free(L->gid);free(L->avoid);
  int W=(n+63)/64;
  L->adj=malloc((size_t)n*W*8); L->mask=malloc(n*4); L->gid=malloc(n*4); L->avoid=malloc((size_t)N*W*8);
  c->cap[k]=n;
}

/* parent seviyesindeki P bitsetinden cocuk seviye kur (yerel derece azalan sirada) */
static void build_child(Ctx*c,const uint32_t*pmask,const int*pgid,const u64*padj,int pW,const u64*P,int k){
  int n=0;
  int *ids=c->tmpi, *dg=c->tmpd;
  for(int w=0;w<pW;w++){u64 x=P[w];while(x){int b=__builtin_ctzll(x);x&=x-1;ids[n++]=(w<<6)+b;}}
  /* yerel derece */
  int *key = c->tk; int *ord = c->to;
  for(int i=0;i<n;i++){
    const u64*row=padj+(size_t)ids[i]*pW; int s=0;
    for(int w=0;w<pW;w++) s+=__builtin_popcountll(row[w]&P[w]);
    key[i]=s; ord[i]=i;
  }
  /* basit ekleme yerine: sayarak sirala (derece <= n) */
  {
    int *cnt=c->tc; memset(cnt,0,sizeof(int)*(n+2));
    for(int i=0;i<n;i++) cnt[key[i]]++;
    /* azalan: yuksek derece once */
    int pos=0; int *start=c->ts;
    if(LORD==2){ for(int d=0; d<=n; d++){start[d]=pos; pos+=cnt[d];} }
    else for(int d=n; d>=0; d--){start[d]=pos; pos+=cnt[d];}
    if(LORD==0) for(int i=0;i<n;i++) ord[i]=i; else
    for(int i=0;i<n;i++) ord[start[key[i]]++]=i; /* esitlikte ust indeks sirasi korunur */
  }
  lv_alloc(c,k,n);
  Level*L=&c->lv[k]; L->n=n; L->W=(n+63)/64; int W=L->W;
  for(int i=0;i<n;i++){ dg[i]=ids[ord[i]]; L->mask[i]=pmask[dg[i]]; L->gid[i]=pgid[dg[i]]; }
  memset(L->adj,0,(size_t)n*W*8);
  for(int i=0;i<n;i++){
    uint32_t mi=L->mask[i]; u64*row=L->adj+(size_t)i*W;
    for(int j=i+1;j<n;j++) if(isap[mi & L->mask[j]]){ row[j>>6]|=1ULL<<(j&63); L->adj[(size_t)j*W+(i>>6)]|=1ULL<<(i&63);}
  }
  memset(L->avoid,0,(size_t)N*W*8);
  for(int i=0;i<n;i++) for(int e=0;e<N;e++) if(!(L->mask[i]>>e&1)) L->avoid[(size_t)e*W+(i>>6)]|=1ULL<<(i&63);
}

/* Renklendirme + Re-NUMBER. Donus: dallanma kosesi sayisi (renk >= need olanlar), bv/bc artan renk sirasinda. */
static int color_branch(Ctx*c,const Level*L,const u64*P,int need,int*bv,int*bc,u64*C){
  int W=L->W; u64*U=c->U,*Q=c->Q;
  memcpy(U,P,W*8);
  int safe = need-1; /* renk 1..need-1 "guvenli" siniflar */
  for(int k=0;k<safe;k++){
    int any=0; for(int w=0;w<W;w++) if(U[w]){any=1;break;}
    if(!any) return 0;
    u64*Ck=C+(size_t)k*W; memset(Ck,0,W*8); memcpy(Q,U,W*8);
    for(int w=0;w<W;w++){
      while(Q[w]){
        int b=__builtin_ctzll(Q[w]); int v=(w<<6)+b; u64 bit=1ULL<<b;
        Q[w]&=~bit; U[w]&=~bit; Ck[w]|=bit;
        const u64*row=L->adj+(size_t)v*W;
        for(int x=w;x<W;x++) Q[x]&=~row[x];
      }
    }
  }
  if (RENUM && safe>0){
    for(int w=0;w<W;w++){
      u64 x=U[w];
      while(x){
        int b=__builtin_ctzll(x); x&=x-1; int v=(w<<6)+b;
        const u64*rv=L->adj+(size_t)v*W; int moved=0;
        for(int i=0;i<safe && !moved;i++){
          u64*Ci=C+(size_t)i*W; int cnt=0,wv=-1;
          for(int y=0;y<W;y++){u64 z=Ci[y]&rv[y]; if(z){cnt+=__builtin_popcountll(z); if(cnt>1)break; wv=(y<<6)+__builtin_ctzll(z);} }
          if(cnt==0){ Ci[w]|=1ULL<<b; moved=1; break; }
          if(cnt==1){
            const u64*rw=L->adj+(size_t)wv*W;
            for(int jj=1;jj<safe;jj++){
              int j=(i+jj)%safe; u64*Cj=C+(size_t)j*W; int ok=1;
              for(int y=0;y<W;y++) if(Cj[y]&rw[y]){ok=0;break;}
              if(ok){ Cj[wv>>6]|=1ULL<<(wv&63); Ci[wv>>6]&=~(1ULL<<(wv&63)); Ci[w]|=1ULL<<b; moved=1; break; }
            }
          }
        }
        if(moved) U[w]&=~(1ULL<<b);
      }
    }
  }
  int nb=0, k=need;
  for(;;){
    int fw=-1; for(int w=0;w<W;w++) if(U[w]){fw=w;break;}
    if(fw<0) break;
    memcpy(Q,U,W*8);
    for(int w=fw;w<W;w++){
      while(Q[w]){
        int b=__builtin_ctzll(Q[w]); int v=(w<<6)+b; u64 bit=1ULL<<b;
        Q[w]&=~bit; U[w]&=~bit; bv[nb]=v; bc[nb]=k; nb++;
        const u64*row=L->adj+(size_t)v*W;
        for(int x=w;x<W;x++) Q[x]&=~row[x];
      }
    }
    k++;
  }
  /* Infra-kromatik budama (kendi uygulamam): her fazla sinif E (renk >= need) icin, kullanilmamis iki
   * guvenli sinif Ci, Cj bul ki her u in E icin |N(u) & Ci| = 1 (= {w_u}) ve N(u) & N(w_u) & Cj = bos.
   * O zaman her klik Ci u Cj u E'den en cok 2 kose alir. Tum fazla siniflar ayrik uclulerle kapanirsa
   * klik <= (safe - 2m) + 2m = need-1 < need: dugum budanir. */
  if (INFRA && nb>0 && safe>=2){
    int m = k-need; /* fazla sinif sayisi */
    if (2*m <= safe && m <= INFRA_MAXM){
      unsigned char *used=c->used; memset(used,0,safe);
      int st=0, ok_all=1;
      int *wu=c->wu;
      for(int cl=0; cl<m && ok_all; cl++){
        int en=st; while(en<nb && bc[en]==need+cl) en++;
        int got=0;
        for(int i=0;i<safe && !got;i++){
          if(used[i]) continue;
          u64*Ci=C+(size_t)i*W; int okc=1;
          for(int t=st;t<en && okc;t++){
            const u64*ru=L->adj+(size_t)bv[t]*W; int cnt=0,wv=-1;
            for(int y=0;y<W;y++){u64 z=Ci[y]&ru[y]; if(z){cnt+=__builtin_popcountll(z); if(cnt>1)break; wv=(y<<6)+__builtin_ctzll(z);} }
            if(cnt!=1) okc=0; else wu[t]=wv;
          }
          if(!okc) continue;
          for(int j=0;j<safe;j++){
            if(j==i||used[j]) continue;
            u64*Cj=C+(size_t)j*W; int okj=1;
            for(int t=st;t<en && okj;t++){
              const u64*ru=L->adj+(size_t)bv[t]*W; const u64*rw=L->adj+(size_t)wu[t]*W;
              for(int y=0;y<W;y++) if(ru[y]&rw[y]&Cj[y]){okj=0;break;}
            }
            if(okj){ used[i]=used[j]=1; got=1; break; }
          }
        }
        if(!got) ok_all=0;
        st=en;
      }
      if(ok_all){ c->infra_cut++; return 0; }
    }
  }
  return nb;
}

static void report_sat(Ctx*c,int depth){
  #pragma omp critical(sat)
  {
    if(!FOUND){ FOUND=1; WITN=depth; for(int i=0;i<depth;i++) WIT[i]=gmask[c->clique[i]]; }
  }
}

#define TRY_REIDX() do{ if(REIDX && lvk+1<MAXLV && pcnt>=REIDX_MIN && pcnt*4<=L->n && need>=3){ \
    build_child(c,L->mask,L->gid,L->adj,W,P,lvk+1); lvk++; L=&c->lv[lvk]; W=L->W; \
    memset(P,0,W*8); for(int i_=0;i_<L->n;i_++) P[i_>>6]|=1ULL<<(i_&63); reidx_done=1; } }while(0)
/* Ebeveyn renk siniflarinin cocuk aday kumesine kisitlanmasi gecerli bir renklendirmedir: kesen sinif sayisi
 * < need-1 ise cocukta need-1 kosellik klik olamaz -> cocuk hic acilmadan budanir. lim: fazla-sinif listesinde
 * (bv/bc, renk artan) hala aday olabilecek konumlarin ust siniri. */
static inline int restricted_ok(const u64*C,int safe,int W,const u64*Pn,int goal,const int*bv,const int*bc,int lim){
  int cnt=0;
  for(int i=0;i<safe;i++){ const u64*Ci=C+(size_t)i*W; for(int y=0;y<W;y++) if(Ci[y]&Pn[y]){cnt++;break;} if(cnt>=goal) return 1; }
  int last=-1;
  for(int t=0;t<lim;t++){ int v=bv[t]; if(Pn[v>>6]>>(v&63)&1){ if(bc[t]!=last){cnt++; last=bc[t]; if(cnt>=goal) return 1;} } }
  return cnt>=goal;
}
/* lvk: seviye indeksi; P: c->P[depth] (seviye kelime genisliginde) */
static void search(Ctx*c,int lvk,int depth,uint32_t cm){
  if(FOUND) return;
  c->nodes++;
  int need=T-depth;
  if(need<=0){ if(cm==0) report_sat(c,depth); return; }
  Level*L=&c->lv[lvk]; int W=L->W; u64*P=c->P[depth];
  int pcnt=pcW(P,W);
  if(pcnt<need) return;
  u64*Pn=c->P[depth+1];
  int *bv=c->bv[depth], *bc=c->bc[depth]; u64*Cd=c->clsd[depth];
  if(cm){
    int beste=-1,bestc=1<<30;
    for(uint32_t x=cm;x;x&=x-1){
      int e=__builtin_ctz(x); const u64*av=L->avoid+(size_t)e*W; int s=0;
      for(int w=0;w<W;w++) s+=__builtin_popcountll(P[w]&av[w]);
      if(s==0) return;
      if(s<bestc){bestc=s;beste=e;}
    }
    int nb=color_branch(c,L,P,need,bv,bc,Cd);
    if(nb==0) return;
    { int reidx_done=0; TRY_REIDX(); if(reidx_done){ nb=color_branch(c,L,P,need,bv,bc,Cd); if(nb==0) return; } }
    int *avl=c->av[depth];
    /* kacinici listesi, yerel indeks AZALAN (= yerel derece dusukten yuksege) */
    const u64*av=L->avoid+(size_t)beste*W; int na=0;
    if(AVORD==0){ for(int w=W-1;w>=0;w--){u64 x=P[w]&av[w]; while(x){int b=63-__builtin_clzll(x); x&=~(1ULL<<b); avl[na++]=(w<<6)+b;}} }
    else { for(int w=0;w<W;w++){u64 x=P[w]&av[w]; while(x){int b=__builtin_ctzll(x); x&=x-1; avl[na++]=(w<<6)+b;}} }
    u64*Pw=c->tmpP+(size_t)depth*GW; memcpy(Pw,P,W*8);
    for(int t=0;t<na;t++){
      if(FOUND) return;
      int q=avl[t]; Pw[q>>6]&=~(1ULL<<(q&63));
      const u64*rq=L->adj+(size_t)q*W; int s=0;
      for(int w=0;w<W;w++){Pn[w]=Pw[w]&rq[w]; s+=__builtin_popcountll(Pn[w]);}
      if(s>=need-1 && PRE && !restricted_ok(Cd,need-1,W,Pn,need-1,bv,bc,nb)){ c->pre_cut++; continue; }
      if(s>=need-1){ c->clique[depth]=L->gid[q]; search(c,lvk,depth+1,cm&L->mask[q]); }
      /* search cocuk seviyeye gecmis olabilir; P bizim seviyemizde kalir (yalniz Pn degisti) */
    }
    return;
  }
  int nb=color_branch(c,L,P,need,bv,bc,Cd);
  if(nb==0) return;
  { int reidx_done=0; TRY_REIDX(); if(reidx_done){ nb=color_branch(c,L,P,need,bv,bc,Cd); if(nb==0) return; } }
  u64*Pw=c->tmpP+(size_t)depth*GW; memcpy(Pw,P,W*8);
  for(int t=nb-1;t>=0;t--){
    if(FOUND) return;
    int v=bv[t];
    const u64*rv=L->adj+(size_t)v*W; int s=0;
    for(int w=0;w<W;w++){Pn[w]=Pw[w]&rv[w]; s+=__builtin_popcountll(Pn[w]);}
    Pw[v>>6]&=~(1ULL<<(v&63));
    if(s>=need-1 && PRE && !restricted_ok(Cd,need-1,W,Pn,need-1,bv,bc,t)){ c->pre_cut++; continue; }
    if(s>=need-1){ c->clique[depth]=L->gid[v]; search(c,lvk,depth+1,0); }
  }
}

/* ---------------- global kurulum ---------------- */
static int *gdeg; static int ORDER=4; /* 0 asc deg, 1 desc deg, 2 popcount */
static int cmp_global(const void*a,const void*b){
  uint32_t x=*(const uint32_t*)a,y=*(const uint32_t*)b;
  long kx,ky;
  if(ORDER==0){kx=gdeg[x];ky=gdeg[y];} else if(ORDER==1){kx=-gdeg[x];ky=-gdeg[y];}
  else if(ORDER==2){kx=__builtin_popcount(x);ky=__builtin_popcount(y);}
  else if(ORDER==3){kx=(long)__builtin_popcount(x)*100000+gdeg[x];ky=(long)__builtin_popcount(y)*100000+gdeg[y];}
  else {kx=(long)__builtin_popcount(x)*100000-gdeg[x];ky=(long)__builtin_popcount(y)*100000-gdeg[y];}
  if(kx!=ky) return kx<ky?-1:1;
  uint32_t cx=x<refl(x)?x:refl(x), cy=y<refl(y)?y:refl(y);
  if(cx!=cy) return cx<cy?-1:1;
  return x<y?-1:(x>y);
}

static int read_done(const char*path,unsigned char*done,unsigned long long expect_hash){
  FILE*f=fopen(path,"r"); if(!f) return 0;
  char line[4096]; int cnt=0; int hdr_ok=-1;
  while(fgets(line,sizeof line,f)){
    if(!strncmp(line,"HEADER",6)){
      unsigned long long h=0; char*p=strstr(line,"orderhash="); if(p) h=strtoull(p+10,0,16);
      if(h!=expect_hash){ fprintf(stderr,"HATA: gunluk baska bir siralama/kip icin (hash uyusmaz)\n"); exit(4);} hdr_ok=1; continue;
    }
    int idx; if(sscanf(line,"ROOT idx=%d",&idx)==1 && strstr(line," res=")){ if(idx>=0&&idx<M&&!done[idx]){done[idx]=1;cnt++;} }
  }
  fclose(f); (void)hdr_ok; return cnt;
}

int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"kullanim: %s ns|all N T gunluk\n",argv[0]);return 1;}
  MODE_NS = !strcmp(argv[1],"ns"); N=atoi(argv[2]); T=atoi(argv[3]); const char*logp=argv[4];
  if(N<1||N>20||T<1||T>250){fprintf(stderr,"parametre\n");return 1;}
  char*s;
  int SMOD=(s=getenv("E272_SHARD_MOD"))?atoi(s):1, SREM=(s=getenv("E272_SHARD_REM"))?atoi(s):0;
  if((s=getenv("E272_ORDER"))){ if(!strcmp(s,"asc"))ORDER=0; else if(!strcmp(s,"desc"))ORDER=1; else if(!strcmp(s,"pop"))ORDER=2; else if(!strcmp(s,"popdeg"))ORDER=3; else if(!strcmp(s,"popdegd"))ORDER=4; }
  if((s=getenv("E272_RENUM"))) RENUM=atoi(s);
  if((s=getenv("E272_REIDX"))) REIDX=atoi(s);
  if((s=getenv("E272_LORD"))) LORD=atoi(s);
  if((s=getenv("E272_INFRA"))) INFRA=atoi(s);
  if((s=getenv("E272_PRE"))) PRE=atoi(s);
  if((s=getenv("E272_INFRA_MAXM"))) INFRA_MAXM=atoi(s);
  if((s=getenv("E272_REIDX_MIN"))) REIDX_MIN=atoi(s);
  if((s=getenv("E272_AVORD"))) AVORD=atoi(s);
  double t0=now();
  build_isap();
  /* koseler */
  M=0; gmask=malloc(sizeof(uint32_t)<<N);
  for(uint32_t m=1;m<(1u<<N);m++) if(!MODE_NS || __builtin_popcount(m)>=2) gmask[M++]=m;
  /* dereceler (maske uzerinden) */
  gdeg=calloc((size_t)1<<N,sizeof(int));
  #pragma omp parallel for schedule(dynamic,64)
  for(int i=0;i<M;i++){int d=0; for(int j=0;j<M;j++) if(j!=i && isap[gmask[i]&gmask[j]]) d++; gdeg[gmask[i]]=d;}
  qsort(gmask,M,sizeof(uint32_t),cmp_global);
  GW=(M+63)/64;
  gadj=calloc((size_t)M*GW,8);
  #pragma omp parallel for schedule(dynamic,64)
  for(int i=0;i<M;i++){u64*row=gadj+(size_t)i*GW; for(int j=0;j<M;j++) if(j!=i && isap[gmask[i]&gmask[j]]) row[j>>6]|=1ULL<<(j&63);}
  unsigned long long H=1469598103934665603ULL; /* FNV-1a: kip, N, T, sira */
  H=(H^(unsigned)MODE_NS)*1099511628211ULL; H=(H^(unsigned)N)*1099511628211ULL; H=(H^(unsigned)T)*1099511628211ULL;
  for(int i=0;i<M;i++){H=(H^gmask[i])*1099511628211ULL;}
  /* kanonik kokler */
  int *roots=malloc(M*sizeof(int)); int nr=0;
  int NOREFL=(s=getenv("E272_NOREFL"))?atoi(s):0; /* 1: yansima indirgemesi kapali (denetim icin) */
  if(NOREFL) H=(H^0xABCDEFull)*1099511628211ULL;
  for(int r=0;r<M;r++) if(NOREFL || gmask[r]<=refl(gmask[r])) roots[nr++]=r;
  unsigned char*done=calloc(M,1);
  int ndone=read_done(logp,done,H);
  FILE*lg=fopen(logp,"a"); if(!lg){perror("gunluk");return 2;}
  if(ndone==0){ fprintf(lg,"HEADER kip=%s N=%d T=%d M=%d kanonik_kok=%d sira=%d orderhash=%016llx renum=%d reidx=%d\n",
     MODE_NS?"ns":"all",N,T,M,nr,ORDER,H,RENUM,REIDX); fflush(lg);}
  /* bu parcanin isleri: kanonik kok sirasi % SMOD == SREM, bitmemis */
  int *job=malloc(nr*sizeof(int)), *jest=malloc(nr*sizeof(int)); int nj=0;
  for(int k=0;k<nr;k++){ if(k%SMOD!=SREM) continue; int r=roots[k]; if(done[r]) continue;
    const u64*row=gadj+(size_t)r*GW; int e=0;
    for(int j=r+1;j<M;j++) if(row[j>>6]>>(j&63)&1) e++;
    job[nj]=r; jest[nj]=e; nj++; }
  /* tahmini is azalan (basit secmeli siralama yerine qsort benzeri) */
  { int *ix=malloc(nj*sizeof(int)); for(int i=0;i<nj;i++)ix[i]=i;
    g_sortkey=jest; qsort(ix,nj,sizeof(int),cmp_desc_deg);
    int *j2=malloc(nj*sizeof(int)); for(int i=0;i<nj;i++) j2[i]=job[ix[i]]; free(job); job=j2; free(ix); }
  fprintf(stderr,"kip=%s N=%d T=%d M=%d kanonik=%d bitmis=%d bu_parca_kalan=%d parca=%d/%d esik=%d kurulum=%.2fs is_parcacigi=%d\n",
    MODE_NS?"ns":"all",N,T,M,nr,ndone,nj,SREM,SMOD,T,now()-t0,omp_get_max_threads());
  long long tot=0; double ts=now();
  #pragma omp parallel reduction(+:tot)
  {
    Ctx*c=calloc(1,sizeof(Ctx));
    c->P=malloc(sizeof(u64*)*(T+3)); c->bv=malloc(sizeof(int*)*(T+3)); c->bc=malloc(sizeof(int*)*(T+3));
    c->clsd=malloc(sizeof(u64*)*(T+3)); c->av=malloc(sizeof(int*)*(T+3));
    for(int d=0;d<T+3;d++){c->clsd[d]=malloc((size_t)(T+2)*GW*8); c->av[d]=malloc(sizeof(int)*(M+1));}
    for(int d=0;d<T+3;d++){c->P[d]=malloc(GW*8); c->bv[d]=malloc(sizeof(int)*(M+1)); c->bc[d]=malloc(sizeof(int)*(M+1));}
    c->U=malloc(GW*8); c->Q=malloc(GW*8); c->cls=malloc((size_t)(T+2)*GW*8);
    c->tmpi=malloc(sizeof(int)*(M+1)); c->used=malloc(T+4); c->wu=malloc(sizeof(int)*(M+1)); c->tk=malloc(sizeof(int)*(M+2)); c->to=malloc(sizeof(int)*(M+2)); c->tc=malloc(sizeof(int)*(M+3)); c->ts=malloc(sizeof(int)*(M+3)); c->tmpd=malloc(sizeof(int)*(M+1)); c->tmpP=malloc((size_t)(T+3)*GW*8);
    #pragma omp for schedule(dynamic,1)
    for(int jx=0;jx<nj;jx++){
      if(FOUND) continue;
      int r=job[jx]; double tr=now(); c->nodes=0;
      /* kok seviyesi adaylari: N(r) & {>r} -> seviye 0 */
      u64*P0=c->tmpP; const u64*row=gadj+(size_t)r*GW; int cnt=0;
      for(int w=0;w<GW;w++){ u64 m=row[w]; int lo=w<<6;
        if(lo+63<=r) m=0; else if(lo<=r) m&=~((2ULL<<(r-lo))-1ULL); P0[w]=m; cnt+=__builtin_popcountll(m);}  /* r-lo<=63: 2ULL<<63 = 0 -> ~(0-1)=0 ok */
      int found_here=0;
      if(cnt>=T-1){
        static int dummy_gid_init=0; (void)dummy_gid_init;
        /* global seviyeyi sanal ebeveyn olarak kullan: gid = global indeks */
        int *ggid=c->tmpd; /* build_child tmpd'yi de kullaniyor; ayri dizi gerekli */
        (void)ggid;
        static int *IDN=NULL;
        #pragma omp critical(idn)
        { if(!IDN){ int*t=malloc(sizeof(int)*M); for(int i=0;i<M;i++)t[i]=i; IDN=t; } }
        build_child(c,gmask,IDN,gadj,GW,P0,0);
        Level*L=&c->lv[0]; u64*P=c->P[1]; memset(P,0,L->W*8); for(int i=0;i<L->n;i++) P[i>>6]|=1ULL<<(i&63);
        c->clique[0]=r;
        int before=FOUND;
        search(c,0,1,MODE_NS?gmask[r]:0);
        found_here = (!before && FOUND);
      }
      double dt=now()-tr; tot+=c->nodes;
      #pragma omp critical(log)
      {
        if(found_here){
          fprintf(lg,"ROOT idx=%d mask=%u cand=%d nodes=%lld res=SAT sec=%.3f\n",r,gmask[r],cnt,c->nodes,dt);
          fprintf(lg,"WITNESS N=%d T=%d masks=",N,WITN); for(int i=0;i<WITN;i++) fprintf(lg,"%s%u",i?",":"",WIT[i]); fprintf(lg,"\n");
        } else if(!FOUND){
          fprintf(lg,"ROOT idx=%d mask=%u cand=%d nodes=%lld res=UNSAT sec=%.3f\n",r,gmask[r],cnt,c->nodes,dt);
        } /* FOUND baska kokte: bu kok yarida kesilmis olabilir -> yazma */
        fflush(lg);
      }
    }
  }
  fclose(lg);
  printf("SONUC kip=%s N=%d T=%d sonuc=%s dugum=%lld sure=%.2fs parca=%d/%d kok_is=%d\n",MODE_NS?"ns":"all",N,T,
    FOUND?"SAT":"UNSAT(bu_parca)",tot,now()-ts,SREM,SMOD,nj);
  if(FOUND){ printf("WITNESS"); for(int i=0;i<WITN;i++) printf(" %u",WIT[i]); printf("\n"); }
  return 0;
}
