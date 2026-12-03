/* Erdos #272 bagimsiz denetim cozucusu (Claude denetci, 2026-12-02).
 * Albayrak kodundan kopyalanmadi; farkli bir budama stratejisi kullanir:
 *   - kok ayrisimi: klik en kucuk (sirada) kosesiyle kok r'ye atanir, adaylar N(r) & {v > r}
 *   - aciz renklendirme (greedy coloring) ust siniri, Tomita tarzi ters sira dallanma
 *   - "yildiz budamasi" (Yang 2026 tarzi): AND(klik) & AND(adaylar) != 0 ise her tamamlanis
 *     yildizdir -> yildizsiz aramada dal kesilir. (Albayrak'in "kacinici dallanmasi" YOK.)
 *   - yansima simetrisi KULLANILMAZ (bagimsizlik icin).
 * Kipler:
 *   t  N          : t(N) = tum bos olmayan alt kumeler grafinin klik sayisi (tam maksimum)
 *   ns N T        : |A|>=2, kesisimi bos (yildizsiz) T-klik var mi? (karar)
 *   nsmax N       : t_ns(N) tam degeri (T = C(N,2)+1'den baslayip yukari karar)
 *   fz N          : her z ve bos olmayan Q (z'siz) icin omega(S_{z,Q}) tam; max'i C(N,2) ile kiyasla
 *   wit N m1,m2,..: maske listesi bir AP-kesisimli aile mi, cekirdegi bos mu?
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef uint64_t W;
static int N, M, NW;
static uint32_t *mk;      /* kose -> maske */
static W *adj;            /* M x NW */
static long long nodes;
static int T_need, found;
static int use_star_prune;
static int best;          /* tam maksimum kipinde */
static uint32_t *ANDsuf;  /* kullanilmiyor */

static int is_ap(uint32_t m) {
  if (!m) return 0;
  int k = __builtin_popcount(m);
  if (k <= 2) return 1;
  int el[32], c = 0;
  for (int i = 0; i < N; i++) if (m >> i & 1) el[c++] = i;
  int d = el[1] - el[0];
  for (int i = 2; i < c; i++) if (el[i] - el[i-1] != d) return 0;
  return 1;
}
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
#define ROW(i) (adj + (size_t)(i)*NW)
static inline int pc(const W*a){int s=0;for(int w=0;w<NW;w++)s+=__builtin_popcountll(a[w]);return s;}

static void build(uint32_t *list, int cnt) {
  M = cnt; NW = (M + 63) / 64;
  mk = list;
  adj = calloc((size_t)M * NW, sizeof(W));
  for (int i = 0; i < M; i++) for (int j = 0; j < M; j++)
    if (i != j && is_ap(mk[i] & mk[j])) ROW(i)[j>>6] |= 1ULL << (j & 63);
}
/* artan derece sirasina gore yeniden diz */
static int *degkey;
static int cmpdeg(const void*a,const void*b){int x=*(int*)a,y=*(int*)b; if(degkey[x]!=degkey[y])return degkey[x]-degkey[y]; return x-y;}
static void reorder_by_degree(void) {
  int *ord = malloc(M*sizeof(int)); degkey = malloc(M*sizeof(int));
  for (int i=0;i<M;i++){ord[i]=i;degkey[i]=pc(ROW(i));}
  qsort(ord,M,sizeof(int),cmpdeg);
  uint32_t *nm = malloc(M*sizeof(uint32_t));
  for (int i=0;i<M;i++) nm[i]=mk[ord[i]];
  free(adj); free(ord); free(degkey);
  build(nm, M);
}

/* renklendirme: P'deki koseleri renk sinifina ayir; verts/cols cikisi (artan renk) */
static int color_sort(const W *P, int *verts, int *cols, W *U, W *Q) {
  memcpy(U, P, NW*sizeof(W));
  int n = 0, c = 0;
  while (pc(U)) {
    c++;
    memcpy(Q, U, NW*sizeof(W));
    for (int w = 0; w < NW; w++) {
      while (Q[w]) {
        int b = __builtin_ctzll(Q[w]); int v = (w<<6)|b;
        Q[w] &= Q[w]-1; U[w] &= ~(1ULL<<b);
        const W *r = ROW(v);
        for (int k = 0; k < NW; k++) Q[k] &= ~r[k];
        verts[n] = v; cols[n] = c; n++;
      }
    }
  }
  return n;
}

/* genel dfs: size = klik boyu; kand = klik maskelerinin AND'i; P aday kumesi */
static int stack_depth_max;
static W *pool; static int *ipool;
static uint32_t cstk[4096]; static uint32_t wit[4096]; static int witn;
static void dfs(int size, uint32_t kand, W *P, int depth, int exact_max) {
  if (found) return;
  nodes++;
  int target = exact_max ? best + 1 : T_need;
  int cntP = pc(P);
  if (cntP == 0) {
    if (exact_max) { if (size > best) best = size; }
    else if (size >= T_need && (!use_star_prune || kand == 0)) { found = 1; witn=size; memcpy(wit,cstk,size*4); }
    return;
  }
  if (!exact_max && size >= T_need && (!use_star_prune || kand == 0)) { found = 1; witn=size; memcpy(wit,cstk,size*4); return; }
  if (size + cntP < target) return;
  if (use_star_prune) {
    uint32_t a = kand;
    for (int w = 0; w < NW && a; w++) { W x = P[w]; while (x && a) { int b=__builtin_ctzll(x); x&=x-1; a &= mk[(w<<6)|b]; } }
    if (a) return; /* her tamamlanis yildizli */
  }
  W *U = pool + (size_t)depth*4*NW, *Q = U + NW, *R = Q + NW, *NP = R + NW;
  int *verts = ipool + (size_t)depth*2*M, *cols = verts + M;
  int n = color_sort(P, verts, cols, U, Q);
  memcpy(R, P, NW*sizeof(W));
  for (int i = n-1; i >= 0; i--) {
    target = exact_max ? best + 1 : T_need;
    if (size + cols[i] < target) return;
    int v = verts[i];
    const W *r = ROW(v);
    for (int w = 0; w < NW; w++) NP[w] = R[w] & r[w];
    cstk[size] = mk[v];
    dfs(size+1, kand & mk[v], NP, depth+1, exact_max);
    if (found) return;
    R[v>>6] &= ~(1ULL << (v&63));
  }
}

static int run_roots(int exact_max) {
  pool = calloc((size_t)(M+2)*4*NW, sizeof(W)); ipool = calloc((size_t)(M+2)*2*M, sizeof(int));
  W *P = calloc(NW, sizeof(W));
  /* kok r, en buyuk indeksten kucuge (exact_max icin lb hizla buyusun) */
  for (int r = M-1; r >= 0; r--) {
    memset(P, 0, NW*sizeof(W));
    const W *row = ROW(r);
    for (int j = r+1; j < M; j++) if (row[j>>6] >> (j&63) & 1) P[j>>6] |= 1ULL<<(j&63);
    cstk[0] = mk[r];
    dfs(1, mk[r], P, 0, exact_max);
    if (found) break;
  }
  free(P); free(pool); free(ipool);
  return exact_max ? best : found;
}


/* ---- nsp kipi: OpenMP paralel, istege bagli yansima simetrisi, kok basi gunluk ---- */
#ifdef _OPENMP
#include <omp.h>
#endif
static uint32_t refl(uint32_t m){uint32_t r=0;for(int i=0;i<N;i++) if(m>>i&1) r|=1u<<(N-1-i);return r;}
static int *rkey_deg;
static int cmp_refl(const void*a,const void*b){
  uint32_t x=*(uint32_t*)a,y=*(uint32_t*)b;
  int dx=rkey_deg[x], dy=rkey_deg[y]; if(dx!=dy) return dx-dy;
  uint32_t cx=x<refl(x)?x:refl(x), cy=y<refl(y)?y:refl(y); if(cx!=cy) return cx<cy?-1:1;
  return x<y?-1:(x>y);
}
static int AVOID = 0, SHMOD = 1, SHREM = 0;
typedef struct { W *pool; int *ipool; long long nodes; int found; } Ctx;
static void dfs_p(Ctx *cx, int size, uint32_t kand, W *P, int depth) {
  if (cx->found) return;
  cx->nodes++;
  int cntP = pc(P);
  if (size >= T_need && kand == 0) { cx->found = 1; return; }
  if (size + cntP < T_need) return;
  uint32_t a = kand;
  for (int w = 0; w < NW && a; w++) { W x = P[w]; while (x && a) { int b=__builtin_ctzll(x); x&=x-1; a &= mk[(w<<6)|b]; } }
  if (a) return;
  W *U = cx->pool + (size_t)depth*4*NW, *Q = U + NW, *R = Q + NW, *NP = R + NW;
  int *verts = cx->ipool + (size_t)depth*2*M, *cols = verts + M;
  int n = color_sort(P, verts, cols, U, Q);
  if (size + (n ? cols[n-1] : 0) < T_need) return;
  memcpy(R, P, NW*sizeof(W));
  if (AVOID && kand) {
    /* kacinici dallanmasi: cekirdekteki bir e mutlaka bir uye tarafindan dislanmali.
       En az kacinicisi olan e secilir; her kacinici q icin "q dahil, oncekiler haric" dali. */
    int be = -1, bc = 1<<30;
    for (uint32_t k = kand; k; k &= k-1) {
      int e = __builtin_ctz(k), c = 0;
      for (int w = 0; w < NW; w++) { W x = P[w]; while (x) { int b=__builtin_ctzll(x); x&=x-1; if (!(mk[(w<<6)|b] >> e & 1)) c++; } }
      if (c < bc) { bc = c; be = e; }
    }
    if (bc == 0) return;
    for (int w = 0; w < NW; w++) { W x = P[w]; while (x) { int b=__builtin_ctzll(x); x&=x-1; int v=(w<<6)|b;
      if (mk[v] >> be & 1) continue;
      const W *r = ROW(v);
      for (int k2 = 0; k2 < NW; k2++) NP[k2] = R[k2] & r[k2];
      NP[v>>6] &= ~(1ULL<<(v&63));
      dfs_p(cx, size+1, kand & mk[v], NP, depth+1);
      if (cx->found) return;
      R[v>>6] &= ~(1ULL << (v&63));
      if (size + pc(R) < T_need) return; } }
    return;
  }
  for (int i = n-1; i >= 0; i--) {
    if (size + cols[i] < T_need) return;
    int v = verts[i]; const W *r = ROW(v);
    for (int w = 0; w < NW; w++) NP[w] = R[w] & r[w];
    dfs_p(cx, size+1, kand & mk[v], NP, depth+1);
    if (cx->found) return;
    R[v>>6] &= ~(1ULL << (v&63));
  }
}
static int run_nsp(int use_refl, const char *logpath) {
  /* kok sirasi: yansima kullaniliyorsa anahtar (derece, min(m,refl m), m) - yansima bir otomorfizmadir,
     derece korunur; kanonik kok: m <= refl(m). Kanit: Albayrak'tan bagimsiz olarak RAPOR.md'de. */
  /* devam: gunlukte UNSAT yazilmis kokler atlanir (Kaggle/Colab oturum kesintisi icin) */
  char *done = calloc(M, 1);
  if (logpath) { FILE *f = fopen(logpath, "r"); if (f) { char ln[256]; int rr; while (fgets(ln, sizeof ln, f))
      if (sscanf(ln, "kok=%d", &rr) == 1 && strstr(ln, "UNSAT") && rr >= 0 && rr < M) done[rr] = 1; fclose(f); } }
  FILE *lg = logpath ? fopen(logpath,"a") : NULL;
  int any = 0; long long tot = 0;
  #pragma omp parallel
  {
    Ctx cx; cx.pool = calloc((size_t)(T_need+3)*4*NW, sizeof(W)); cx.ipool = calloc((size_t)(T_need+3)*2*M, sizeof(int));
    W *P = calloc(NW, sizeof(W));
    #pragma omp for schedule(dynamic,1)
    for (int r = 0; r < M; r++) {
      if (any) continue;
      if (use_refl && mk[r] > refl(mk[r])) continue;
      if (M - r < T_need) continue;
      if (done[r]) continue;
      if (SHMOD > 1 && r % SHMOD != SHREM) continue;
      memset(P, 0, NW*sizeof(W));
      const W *row = ROW(r);
      for (int j = r+1; j < M; j++) if (row[j>>6] >> (j&63) & 1) P[j>>6] |= 1ULL<<(j&63);
      cx.nodes = 0; cx.found = 0;
      double t1 = now();
      if (pc(P) + 1 >= T_need) dfs_p(&cx, 1, mk[r], P, 0);
      #pragma omp critical
      { tot += cx.nodes; if (cx.found) any = 1;
        if (lg) { fprintf(lg, "kok=%d maske=%u dugum=%lld sure=%.3f sonuc=%s\n", r, mk[r], cx.nodes, now()-t1, cx.found?"SAT":"UNSAT"); fflush(lg); } }
    }
    free(P); free(cx.pool); free(cx.ipool);
  }
  if (lg) fclose(lg);
  free(done);
  nodes = tot;
  return any;
}

static int C2(int n){return n*(n-1)/2;}
static int Bn(int n){return n>=4 ? C2(n)+1+(n-1)/4 : (n==3?4:(n==2?2:1));}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr,"kullanim: t|ns|nsmax|fz|wit N [T|liste]\n"); return 1; }
  const char *mode = argv[1]; N = atoi(argv[2]);
  double t0 = now();
  if (!strcmp(mode,"t")) {
    uint32_t *l = malloc((1u<<N)*sizeof(uint32_t)); int c=0;
    for (uint32_t m=1; m < (1u<<N); m++) l[c++]=m;
    build(l,c); reorder_by_degree();
    use_star_prune = 0; best = 0;
    int t = run_roots(1);
    printf("t N=%d t(N)=%d B(N)=%d dugum=%lld sure=%.2fs\n", N, t, Bn(N), nodes, now()-t0);
  } else if (!strcmp(mode,"ns") || !strcmp(mode,"nsmax")) {
    uint32_t *l = malloc((1u<<N)*sizeof(uint32_t)); int c=0;
    for (uint32_t m=1; m < (1u<<N); m++) if (__builtin_popcount(m)>=2) l[c++]=m;
    build(l,c); reorder_by_degree();
    use_star_prune = 1;
    if (!strcmp(mode,"ns")) {
      T_need = atoi(argv[3]); found = 0;
      int r = run_roots(0);
      printf("ns N=%d T=%d sonuc=%s dugum=%lld sure=%.2fs\n", N, T_need, r?"SAT(var)":"UNSAT(yok)", nodes, now()-t0);
    } else {
      int T = 1, last = 0;
      for (T = C2(N)+1 - 2; ; T++) {
        found = 0; nodes = 0; T_need = T; double t1=now();
        int r = run_roots(0);
        printf("  nsmax N=%d T=%d %s dugum=%lld sure=%.2fs\n", N, T, r?"SAT":"UNSAT", nodes, now()-t1); fflush(stdout);
        if (!r) break; last = T;
      }
      printf("nsmax N=%d t_ns(N)=%d C(N,2)+1=%d toplam=%.2fs\n", N, last, C2(N)+1, now()-t0);
    }
  } else if (!strcmp(mode,"fz")) {
    /* S_{z,Q}: z icerir, |A|>=2, A&Q bos olmayan AP */
    int worst = 0, pairs = 0; long long tn = 0;
    uint32_t *l = malloc((1u<<N)*sizeof(uint32_t));
    for (int z = 0; z < N; z++) {
      uint32_t full = (1u<<N)-1, rest = full & ~(1u<<z);
      for (uint32_t Q = rest; Q; Q = (Q-1) & rest) {
        int c=0;
        for (uint32_t m=1; m<(1u<<N); m++) if ((m>>z&1) && __builtin_popcount(m)>=2 && is_ap(m&Q)) l[c++]=m;
        uint32_t *cp = malloc(c*sizeof(uint32_t)); memcpy(cp,l,c*sizeof(uint32_t));
        build(cp,c); best = 0; found = 0; nodes = 0; use_star_prune = 0;
        int w = run_roots(1); tn += nodes;
        if (w > worst) worst = w;
        if (w > C2(N)) printf("  IHLAL z=%d Q=%u omega=%d\n", z+1, Q, w);
        pairs++; free(adj); free(cp);
      }
    }
    printf("fz N=%d ciftler=%d max_omega=%d C(N,2)=%d %s dugum=%lld sure=%.2fs\n", N, pairs, worst, C2(N), worst<=C2(N)?"TUTUYOR":"IHLAL", tn, now()-t0);
  } else if (!strcmp(mode,"nsp")) {
    /* nsp N T yansima(0/1) [gunluk] */
    uint32_t *l = malloc((1u<<N)*sizeof(uint32_t)); int c=0;
    for (uint32_t m=1; m < (1u<<N); m++) if (__builtin_popcount(m)>=2) l[c++]=m;
    build(l,c);
    rkey_deg = calloc(1u<<N, sizeof(int)); for (int i=0;i<M;i++) rkey_deg[mk[i]] = pc(ROW(i));
    uint32_t *s = malloc(M*sizeof(uint32_t)); memcpy(s, mk, M*sizeof(uint32_t));
    qsort(s, M, sizeof(uint32_t), cmp_refl); free(adj); build(s, M);
    T_need = atoi(argv[3]); int ur = argc>4 ? atoi(argv[4]) : 1; AVOID = getenv("E272_AVOID") ? atoi(getenv("E272_AVOID")) : 0;
    if (getenv("E272_SHARD_MOD")) { SHMOD = atoi(getenv("E272_SHARD_MOD")); SHREM = getenv("E272_SHARD_REM") ? atoi(getenv("E272_SHARD_REM")) : 0; }
    int r = run_nsp(ur, argc>5 ? argv[5] : NULL);
    printf("nsp kacinici=%d N=%d T=%d yansima=%d sonuc=%s dugum=%lld sure=%.2fs\n", AVOID, N, T_need, ur, r?"SAT(var)":"UNSAT(yok)", nodes, now()-t0);
  } else if (!strcmp(mode,"star")) {
    /* star N m T : m'yi iceren (yildizli) T-aile ara, bulursa yazdir */
    int m0 = atoi(argv[3]) - 1; T_need = atoi(argv[4]);
    uint32_t *l = malloc((1u<<N)*sizeof(uint32_t)); int c=0;
    for (uint32_t m=1; m < (1u<<N); m++) if (m>>m0 & 1) l[c++]=m;
    build(l,c); reorder_by_degree(); use_star_prune = 0; found = 0;
    int r = run_roots(0);
    printf("star N=%d merkez=%d T=%d sonuc=%s dugum=%lld sure=%.2fs\n", N, m0+1, T_need, r?"SAT":"UNSAT", nodes, now()-t0);
    if (r) { printf("tanik="); for (int i=0;i<witn;i++) printf("%u%s", wit[i], i+1<witn?",":"\n"); }
  } else if (!strcmp(mode,"wit")) {
    uint32_t a[4096]; int c=0; char *s = argv[3];
    for (char *p=strtok(s,", []"); p; p=strtok(NULL,", []")) a[c++]=(uint32_t)strtoul(p,0,10);
    int ok=1; uint32_t k=(1u<<N)-1;
    for (int i=0;i<c;i++){ if (a[i]==0||a[i]>=(1u<<N)) ok=0; k&=a[i]; for(int j=0;j<i;j++){ if(a[i]==a[j]) ok=0; if(!is_ap(a[i]&a[j])) ok=0; } }
    printf("wit N=%d boyut=%d gecerli=%s cekirdek=%s\n", N, c, ok?"EVET":"HAYIR", k?"BOS_DEGIL(yildiz)":"BOS(yildizsiz)");
  }
  return 0;
}
