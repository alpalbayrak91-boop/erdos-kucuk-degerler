# EYLEM-157501: c = 1.9 Pozitif Sunflower Ust Sinirinin Matematiksel Imkansizligi, SOS/SDP Sertifika Yoklugu ve Dogrulanmis Taniklar

- **Paket Kodu:** `STRAT-71B8960D1B`
- **Gorev:** `EYLEM-157501` (MATEMATIK, tekrar 2)
- **Hesap / Konu:** `mahokardas1` / `KONU-4-ONCU-ARGE-VITRIN`
- **Durum:** **RED** (`c = 1.9` pozitif Sunflower ust siniri tum `n >= 1, k >= 3` icin matematiksel olarak yanlistir; karsi-ornek ailesi ve SOS/SDP imkansizlik kaniti dogrulanmistir)
- **Tarih (UTC):** `2026-12-10`

---

## 1. Bir Sayfalik Kanit Notu: Karsi-Ornek Ailesi ve c = 1.9 Ust Sinirinin Imkansizligi

**Tanim.** $n \ge 1$ ve $k \ge 3$ tam sayilari icin $f(n, k)$, hicbir $k$-aycicegi ($k$ ayri $n$-kumenin ikili kesisimlerinin tamaminin ayni $C$ cekirdegine esit olmasi) icermeyen bir $n$-duzgun kume ailesinin en buyuk eleman sayisi olsun.

**Teorem 1 (Karsi-Ornek Ailesi ve Ust Sinirin Curutulmesi).**
Her $n \ge 1$ ve $k \ge 3$ icin $f(n, k) \ge (k-1)^n \ge 2^n > (1.9)^n$ saglanir. Dolayisiyla $c = 1.9$ tabanli herhangi bir $f(n, k) \le (1.9)^n$ pozitif ust siniri tum $n \ge 1, k \ge 3$ degerleri icin matematiksel olarak imkansizdir.

**Kanit (Hiperkup Karsi-Ornek Ailesi $\mathcal{H}_n(k-1)$).**
$m = (k-1)n$ elemanli evreni $B_i = \{(k-1)i, (k-1)i + 1, \dots, (k-1)i + k - 2\}$ ($i = 0, \dots, n-1$) biciminde $n$ adet ikili ayrik $(k-1)$-elemanli bloga bolelim ve su $n$-duzgun aileyi tanimlayalim:
$$\mathcal{H}_n(k-1) := \left\{ \{(k-1)i + b_i : 0 \le i < n\} : b = (b_0, \dots, b_{n-1}) \in \{0, \dots, k-2\}^n \right\}.$$
Acikca $|\mathcal{H}_n(k-1)| = (k-1)^n \ge 2^n > (1.9)^n$ (cunku $k \ge 3 \implies k - 1 \ge 2 > 1.9$).
$\mathcal{H}_n(k-1)$ ailesinin $k$-aycicegi icermedigini gosterelim. Tersine $S_1, \dots, S_k \in \mathcal{H}_n(k-1)$ ayri kumelerinin $C$ cekirdekli bir $k$-aycicegi olusturdugunu varsayalim. Kumeler birbirinden farkli oldugundan, tum $k$ kumenin ayni elemani secmedigi en az bir $i \in \{0, \dots, n-1\}$ koordinati vardir. Ancak $|B_i| = k - 1 < k$ oldugundan Guvercin Yuvasi Ilkesi geregi en az iki farkli kume $S_p, S_q$ ayni $u \in B_i$ elemanini secerken, en az bir $S_r$ kumesi $B_i \setminus \{u\}$ icinden farkli bir eleman secer. Bu durumda $u \in S_p \cap S_q = C$ iken $u \notin S_r \supseteq C$ olur; celiski. $\square$

**Guclendirme (Abbott–Hanson–Sauer ve Kucuk Degerler).**
$k = 3$ icin $n = 2, m = 6$ durumunda $2K_3$ cizgesi (6 kenar; maksimum derece 2 oldugundan $K_{1,3}$ yok, maksimum esleme 2 oldugundan $3K_2$ yok) $f(2, 3) = 6 > 3.61$ verir ve tensorel carpimla $f(n, 3) \ge 6^{\lfloor n/2 \rfloor} \cdot 2^{n \bmod 2} \ge (\sqrt{6})^n \approx (2.44949)^n \gg (1.9)^n$ alt sinirini saglar. Ayrica $n = 3, m = 6$ durumunda tam cozucu (MILP/CP-SAT) tanigimiz $10 > 8 > 6.859$ boyutuna ulasir.

---

## 2. Neden Pozitif SOS / SDP Sertifikasi Uretilemez?

$n$-duzgun $k$-aycicegi icermeyen ailelerin maksimum boyutunu yari-cebirsel kume uzerinde polinom eniyilemesi olarak yazalim:
$$V_{n,k,m} := \left\{ x \in \mathbb{R}^{\binom{m}{n}} : x_S^2 - x_S = 0 \; (\forall S), \quad \prod_{S \in \mathcal{T}} x_S = 0 \; (\forall k\text{-aycicegi } \mathcal{T}) \right\}$$
(esdeger lineer esitsizlik formu: $g_{\mathcal{T}}(x) := (k-1) - \sum_{S \in \mathcal{T}} x_S \ge 0$).

$c = 1.9$ ust siniri icin pozitif bir SOS / Positivstellensatz / Lasserre SDP sertifikasi, $P(x) := (1.9)^n - \sum_{S} x_S$ polinomu icin
$$P(x) = \sigma_0(x) + \sum_{j} \sigma_j(x) g_j(x) + \sum_{\ell} h_\ell(x) q_\ell(x), \qquad \sigma_0, \sigma_j \in \Sigma[x]$$
biciminde bir kareler toplami temsili uretmek demektir.

**Teorem 2 (SOS/SDP Sertifika Imkansizligi ve Acik Ikil Farkas/Moment Tanigi).**
Herhangi bir gevsetme derecesi $d \ge 1$ icin $P(x) \ge 0$ uzerine pozitif SOS/SDP sertifikasi **mevcut degildir** (primal SDP kesinlikle uygulanamaz / infeasible).

**Kanit.**
1. **Saglamlik (Soundness) Celiskisi:** Her gecerli SOS/Putinar temsili $V_{n,k,m}$ uzerinde noktasal negatif olmamayi zorunlu kilar ($P(x) \ge 0, \forall x \in V_{n,k,m}$). Oysa $x^* := \mathbf{1}_{\mathcal{H}_n(k-1)} \in \{0,1\}^{\binom{(k-1)n}{n}}$ gosterge vektoru $V_{n,k,(k-1)n}$ kumesinin gecerli bir gercek noktasidir ve
   $$P(x^*) = (1.9)^n - (k-1)^n \le (1.9)^n - 2^n < 0 \qquad (\forall n \ge 1, k \ge 3).$$
2. **Acik Ikil SDP Engeli (Dirac Moment Matrisi):** Herhangi bir $d \ge 1$ Lasserre derecesinde rank-1 Dirac olcumu $\delta_{x^*}$ icin olusturulan moment matrisi $M_d(\delta_{x^*}) = v_d(x^*) v_d(x^*)^T \succeq 0$ pozitif yari-belirlidir ve tum yerelestirme (localizing) kosullarini ($M_{d-\deg g_j}(g_j \delta_{x^*}) \succeq 0$, $q_\ell(x^*) = 0$) sifir hatayla saglar. Ikil amac degeri $\langle \sum_S x_S, \delta_{x^*} \rangle = (k-1)^n > (1.9)^n$ oldugundan, SDP zayif ikiligi (Farkas/Putinar ayirma teoremi) geregi primal SOS/SDP problemi hicbir derecede pozitif sertifika uretemez. $\square$

---

## 3. Kucuk Olcekli Dogrulama Kosusu (SciPy MILP/HiGHS + OR-Tools CP-SAT + Bulut Pure-Python)

### 3.1 Yerel Cozucu Kosusu (`scipy.optimize.milp` [HiGHS] 1.15.2 + `ortools` CP-SAT 9.14.6206)
- **Exit Code:** `0`
- **Yuklenebilir Cozuculer:** `scipy.optimize.milp` (HiGHS, SciPy 1.15.2), `ortools` CP-SAT (9.14.6206); `highspy` paketi ortamda ayri kurulu degil ancak `scipy.optimize.milp` dogrudan HiGHS motorunu (`HiGHS Status 7: Optimal`) calistirdi.
- **Kanit Yukunun SHA-256 Ozeti:** `0c0f3454918aeb469b13b498db1e91c096cd8c34657d7036b04194ffdf7652df`

| $n$ | $m$ | $\binom{m}{n}$ | 3-Aycicegi Sayisi | $(1.9)^n$ | SciPy MILP (HiGHS) Opt | OR-Tools CP-SAT Opt | $(1.9)^n$ Asildi mi? |
|---:|---:|---:|---:|---:|---:|---:|:---:|
| 1 | 3 | 3 | 1 | 1.900 | 2 (Optimal) | 2 (OPTIMAL) | Evet (+0.100) |
| 2 | 4 | 6 | 4 | 3.610 | 4 (Optimal) | 4 (OPTIMAL) | Evet (+0.390) |
| 2 | 6 | 15 | 75 | 3.610 | 6 (Optimal) | 6 (OPTIMAL) | Evet (+2.390) |
| 3 | 6 | 20 | 60 | 6.859 | 10 (Optimal) | 10 (OPTIMAL) | Evet (+3.141) |

### 3.2 Bulut Sandbox (`hub_sandbox_python`, Python 3.12.16) Saf-Python Hiperkup Dogrulamasi
- **Exit Code:** `0`
- **Not:** Bulut `hub_sandbox_python` kutusunda `numpy`, `scipy`, `highspy` ve `ortools` kurulu olmadigindan saf Python ile $\mathcal{H}_n(2)$ ($n = 1, 2, 3, 4$) tam kume-uclu taramasi calistirildi.
- **Kanit Yukunun SHA-256 Ozeti:** `69c4f746b5bf6e38bed87296c908a5f1b665a04e19ada4e5e73b59231cc64b92`
- **Sonuclar:** $n=1$: $|\mathcal{H}_1(2)| = 2 > 1.9$ ($P(x^*) = -0.1$); $n=2$: $4 > 3.61$ ($P(x^*) = -0.39$); $n=3$: $8 > 6.859$ ($P(x^*) = -1.141$); $n=4$: $16 > 13.0321$ ($P(x^*) = -2.9679$). Tamami bagimsiz uclu kontrolle 3-ayciceksiz dogrulandi.

### 3.3 Dogrulanmis Acik Tanik Aileleri (SciPy MILP / HiGHS & CP-SAT)
- `n=1, m=3` (boyut 2): `[[1], [2]]`
- `n=2, m=4` (boyut 4, $C_4 \cong \mathcal{H}_2(2)$): `[[0, 1], [0, 2], [1, 3], [2, 3]]`
- `n=2, m=6` (boyut 6, $2K_3$): `[[0, 2], [0, 5], [1, 3], [1, 4], [2, 5], [3, 4]]`
- `n=3, m=6` (boyut 10): `[[0, 1, 2], [0, 1, 3], [0, 2, 5], [0, 3, 4], [0, 4, 5], [1, 2, 4], [1, 3, 5], [1, 4, 5], [2, 3, 4], [2, 3, 5]]`
