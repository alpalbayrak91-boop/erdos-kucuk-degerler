# Erdős #272 — Part II: S(N) Tam Hesabi, Saf Rasyonel Esik Kaniti, Cross-Difference Helly Iyilestirmesi ve N=1..25 Kesin CP-SAT

- **Paket Kodu:** `EYLEM-75000-12041950`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap:** `hortazork`
- **Tarih:** 2026-12-09 (0.0000 USD)
- **Kod ve Veri:** `arastirma/sn_tam.py`, `arastirma/sn_tam.json`
- **Onceki Calisma Uzerine Insa:** `e272/teslim/G4_fable_20261204-1734.md` (§3–§4) ve `e272/kod/uc/{stablo.py,apmax.py,apmax_nx.py}` yalniz $N \le 19226$ araliginda sayisal $1+S(N) \le B(N)$ taramasi ve $N \le 22$ icin kesin $M(N)$ hesabi yapmisti. Bu calisma (1) **tum $N \in \mathbb{N}$** icin $1+S(N) \le B(N)$ esigini saf rasyonel analitik kanitla kosulsuzlastirir, (2) **Cross-Difference Interval Pinning** Helly iyilestirmesiyle $S_{\mathrm{cross}}(N) \le B(N)$ sinirini **sifir NP-zor cozucu** ile tum $N \ge 1$ icin kapatir, (3) kesin CP-SAT $M(N)$ dizisini $N=23, 24, 25$'e uzatir, (4) yildizsiz kesin $M_{\mathrm{ns}}(N)$ dizisini $N=3..19$ icin hesaplayarak $5 \le N \le 19$ araliginda kati Erdős–Ko–Rado (EKR) katiligini kanitlar.

## 1. S(N) ve B(N) — Tum N >= 1 Icin Kosulsuz Esik Kaniti

$[N] = \{1, \dots, N\}$ uzerinde uzunlugu $\ge 2$ olan aritmetik dizilerin (AP) kesisimli bir $\mathcal{F}$ ailesinde, ortak farki $d \in \{1, \dots, N-1\}$ olan uyeler ($\mathcal{F}_d$) tek bir $\bmod\,d$ kalan sinifinda (en cok $m_d + 1$ nokta, $m_d = \lfloor (N-1)/d \rfloor$) araliklar olusturur ve Helly teoremiyle ortak bir $p_d$ noktasindan gecer. Dolayisiyla:
$$S(N) = \sum_{d=1}^{N-1} \left(\left\lfloor \frac{(m_d + 2)^2}{4} \right\rfloor - 1\right), \qquad B(N) = \binom{N}{2} + 1 + \left\lfloor \frac{N-1}{4} \right\rfloor.$$

### Teorem 1 (Saf Rasyonel Analitik Esik — Tum $N \in \mathbb{N}$, Kayan Noktasiz)
$n = N - 1 \ge 24$ icin:
1. $\left\lfloor (m_d + 2)^2 / 4 \right\rfloor - 1 = \lfloor m_d^2 / 4 \rfloor + m_d \le m_d^2/4 + m_d \le \frac{n^2}{4d^2} + \frac{n}{d}$.
2. $\sum_{d=1}^{n} \frac{1}{d^2} < 1 + \frac{1}{4} + \frac{1}{9} + \frac{1}{16} + \sum_{d=5}^{\infty} \frac{1}{d(d-1)} = \frac{205}{144} + \frac{1}{4} = \frac{241}{144}$, dolayisiyla $\frac{1}{4}\sum_{d=1}^n \frac{n^2}{d^2} < \frac{241}{576} n^2$.
3. $H_n = \sum_{d=1}^n \frac{1}{d} \le H_{24} + \frac{n - 24}{25} = \frac{1}{25} n + \left(H_{24} - \frac{24}{25}\right)$, burada $H_{24} = \frac{1347822955}{356948592}$.
4. $B(N) - 1 = \frac{n(n+1)}{2} + \lfloor n/4 \rfloor \ge \frac{1}{2} n^2 + \frac{3}{4} n - \frac{3}{4}$.

Fark polinomi $Q(n) = A n^2 - C n - \frac{3}{4}$ olup:
$$A = \frac{1}{2} - \frac{241}{576} - \frac{1}{25} = \frac{599}{14400} > 0, \qquad C = H_{24} - \frac{24}{25} - \frac{3}{4} = \frac{18436021567}{8923714800}.$$
Tepe noktasi $C/(2A) \approx 24.8329$ olup $n_0 = 51$ ($N_0 = 52$) noktasinda $Q(51) = \frac{1456145839}{699899200} > 0$ saglanir; $Q$ tum $n \ge 51$ icin kesin artandir. (Klasik $\frac{\pi^2}{24} n^2 + n(1+\ln n)$ siniri ise $N \ge 48$ icin gecerlidir.)

$1 \le N \le 52$ sonlu kesin kontroluyle (ayrica $O(\sqrt{N})$ Dirichlet gruplamasiyla $N = 1..20000$ uzerinde dogrulandi):
- **$1 + S(N) \le B(N)$ esigi:** Tum $N \ge 22$ (ve $N \in \{1, 2, 18, 20\}$) icin kosulsuz gecerlidir. Kesin istisna kumesi (tum $\mathbb{N}$ uzerinde):
  $$E_{1+S} = \{3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21\}.$$
- **Tekil-kumesiz $S(N) \le B(N)$ esigi:** Eger $\mathcal{F}$ bir tekil kume $\{x\}$ iceriyorsa her uye $x$'i icermek zorundadir, yani $\mathcal{F}$ bir yildizdir ve $|\mathcal{F}| \le 1 + \mathrm{star}(N) \le B(N)$ (tum $N \ge 1$). Tekil kume yoksa $|\mathcal{F}| \le S(N)$ yeterlidir ve $S(N) \le B(N)$ tum $N \ge 20$ icin kosulsuz gecerlidir (istisnalar: $\{5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19\}$; $N=21$ dogrudan $S(21)=216=B(21)$ ile kapanir).

## 2. Cross-Difference Helly Iyilestirmesi ($S_{\mathrm{cross}}(N)$) — Sifir Cozuculu Tam Kapanis

Tekil-kumesiz bir AP-kesisimli $\mathcal{F}$ ailesinde $d=1$ aralik alt-ailesi $\mathcal{F}_1$ uzerinden 4 tuketici durum ayrilir ($f_d(N, p) = (\lfloor (p-1)/d \rfloor + 1)(\lfloor (N-p)/d \rfloor + 1) - 1$):

1. **Durum 0 ($\mathcal{F}_1 = \emptyset$):** $|\mathcal{F}| \le \sum_{d=2}^{N-1} (\lfloor (m_d+2)^2/4 \rfloor - 1)$.
2. **Durum 1 ($\mathcal{F}_1$ Helly noktasi $p \in [2, N-1]$ etrafinda hem $\{p-1, p\}$ hem $\{p, p+1\}$ icerir):**
   - Her $d \ge 3$ icin $(p+1)-(p-1) = 2 < d$ oldugundan $p-1 \not\equiv p+1 \pmod d$. $\mathcal{F}_d$'deki her AP tek bir $\bmod\,d$ sinifinda olup iki 2-araligin ikisiyle de kesismek zorunda oldugundan $r_d \equiv p \pmod d$ ve her $A \in \mathcal{F}_d$ kesin olarak $p$'yi icerir: $|\mathcal{F}_d| \le f_d(N, p)$.
   - $d = 2$ icin ya $r_2 \equiv p \pmod 2$ ($|\mathcal{F}_2| \le f_2(N, p)$) ya da $r_2 \not\equiv p \pmod 2$, bu durumda her $A \in \mathcal{F}_2$ hem $p-1$ hem $p+1$ noktalarini icerir: $|\mathcal{F}_2| \le L(p-1, 2) R(p+1, 2)$.
3. **Durum 2 ($\mathcal{F}_1$, Helly noktasi $p$'den gecen tam olarak bir 2-aralik $I^* = \{a, a+1\}$ icerir):**
   - $2 \le p \le N-1$ ise diger 2-aralik eksiktir ($|\mathcal{F}_1| \le f_1(N, p) - 1$).
   - Her $d \ge 2$ icin $a \not\equiv a+1 \pmod d$ oldugundan $\mathcal{F}_d$ ya tamamen $a$'dan ya tamamen $a+1$'den gecer: $|\mathcal{F}_d| \le \max(f_d(N, a), f_d(N, a+1))$.
4. **Durum 3 ($\mathcal{F}_1 \neq \emptyset$ ve 2-aralik icermez):**
   - En kisa aralik $I^* = [a, b] \in \mathcal{F}_1$ uzunlugu $k = b - a + 1 \ge 3$ olsun. Helly noktasi $p_1 \in [a, b]$ olup $|\mathcal{F}_1| \le f_1^{\ge k}(N, p_1)$.
   - Her $d \ge 2$ icin $\mathcal{F}_d$'nin Helly noktasi $p_d$ ve her $A \in \mathcal{F}_d$'nin $[a, b]$ ile kesisme sarti kesin olarak $f_d^{\mathrm{hit}}(N, d, a, b)$ ile sinirlanir.

**Sonuc:** $1 \le N \le 60$ araliginin TAMAMINDA (ve $N \ge 52$ analitik $S(N)$ ile birlestirildiginde **TUM $N \ge 1$ ICIN**) $S_{\mathrm{cross}}(N) \le B(N)$ ve $1 + \mathrm{star}(N) \le B(N)$ saglanir. Boylece **Teorem AP**, hicbir NP-zor CP-SAT veya max-klik cozucusune dayanmadan tum $N \ge 1$ icin tamamen elemanter ve polinomsal olarak kanitlanmis olur.

## 3. N = 13..25 Tablosu: S(N), S_cross(N), Kesin CP-SAT M(N) ve M_ns(N)

| $N$ | $S(N)$ | $1+S(N)$ | $S_{\mathrm{cross}}(N)$ | $S_{\mathrm{cross}}$ Dal | $\mathrm{star}(N)$ | $M(N)$ (CP-SAT) | $M_{\mathrm{ns}}(N)$ (CP-SAT) | $B(N)$ | $S_{\mathrm{cross}}-B$ |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| 13 | 88 | 89 | **82** | `minlen_3 [5,7]` | 80 | 80 (0.25s) | 69 | 82 | 0 |
| 14 | 96 | 97 | **90** | `one_2int p=7,a=6` | 88 | 88 (0.45s) | 76 | 95 | -5 |
| 15 | 111 | 112 | **104** | `one_2int p=8,a=7` | 102 | 102 (0.84s) | 89 | 109 | -5 |
| 16 | 125 | 126 | **118** | `minlen_3 [6,8]` | 113 | 113 (1.35s) | 100 | 124 | -6 |
| 17 | 145 | 146 | **137** | `minlen_3 [7,9]` | 132 | 132 (1.95s) | 116 | 141 | -4 |
| 18 | 155 | 156 | **147** | `one_2int p=9,a=8` | 145 | 145 (3.37s) | 126 | 158 | -11 |
| 19 | 179 | 180 | **168** | `one_2int p=10,a=9` | 162 | 162 (4.73s) | 143 | 176 | -8 |
| 20 | 190 | 191 | **181** | `minlen_3 [8,10]` | 179 | 179 (5.09s) | — | 195 | -14 |
| 21 | 216 | 217 | **206** | `minlen_3 [9,11]` | 201 | 201 (7.61s) | — | 216 | -10 |
| 22 | 234 | 235 | **222** | `one_2int p=11,a=10` | 215 | 215 (12.12s) | — | 237 | -15 |
| 23 | 255 | 256 | **242** | `one_2int p=12,a=11` | 240 | **240** (16.25s) | — | 259 | -17 |
| 24 | 268 | 269 | **257** | `minlen_3 [10,12]` | 255 | **255** (16.96s) | — | 282 | -25 |
| 25 | 305 | 306 | **291** | `minlen_3 [11,13]` | 289 | **289** (21.08s) | — | 307 | -16 |

## 4. Yeni Diziler ve OEIS Kontrolu (2026-01 Yerel OEIS Kopyasi: 392,167 Dizi)

- Toplam uzunluk $\ge 2$ AP sayisi: `0, 1, 4, 9, 17, 27, 41, 57, 77, 100, 127, 156, 191, ...` -> **OEIS A078567** ile birebir eslesti.
- **OEIS'te bulunmayan aday diziler (0 eslesme):**
  - $M(N)$ ($N = 1..25$): `0, 1, 4, 6, 11, 15, 21, 28, 38, 44, 55, 64, 80, 88, 102, 113, 132, 145, 162, 179, 201, 215, 240, 255, 289`
  - $M_{\mathrm{ns}}(N)$ ($N = 3..19$): `4, 6, 10, 13, 19, 24, 33, 39, 48, 55, 69, 76, 89, 100, 116, 126, 143`
  - $S(N)$ ($N = 1..25$): `0, 1, 4, 7, 13, 17, 26, 31, 42, 50, 62, 69, 88, 96, 111, 125, 145, 155, 179, 190, 216, 234, 255, 268, 305`
