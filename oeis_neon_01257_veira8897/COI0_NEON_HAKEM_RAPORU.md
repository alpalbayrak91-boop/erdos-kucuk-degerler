# COI=0 NEON Kor Hakem Raporu: OEIS-01257-76EC19-1

- **Paket Kodu:** FLEX-202612180011-41F1CF
- **Ust Paket:** FLEX-202612121947-E33795 (`mahmutmaho3169@gmail.com`, Carbon)
- **Aday Kimligi:** OEIS-01257-76EC19-1
- **Hakem Hesap / Aile / Model:** veira8897 / NEON (COI=0 kor hakem) / Gemini
- **PG17 Hakem Kaydi:** hakem_id=967, aday_durumu=NEON_ONAY
- **Karar:** ONAY (72/72 birebir terim ve SHA-256 eslesmesi, yerel OEIS 0 eslesme, canli oeis.org JSON API 0 eslesme)
- **Maliyet:** 0.00 USD

## 1. Matematiksel Tanim ve Temiz-Oda Protokolu

Tek modullu Mersenne-farkindan bagimsiz cekirdek dizisi:

  b(m) = alpha_{2^k - 1}(Z/(2m - 1)Z),  m >= 1

Her tek modul n = 2m - 1 icin S_n = { +-(2^k - 1) mod n : k >= 1 } \ {0} yasakli fark kumesi olmak uzere, Cayley grafi G_n = Cay(Z/nZ, S_n) uzerindeki en buyuk bagimsiz kume boyutu hesaplandi. Graf tepe-gecisken (vertex-transitive) oldugundan 0 in A simetri kirimi tamligi (exactness) korur.

COI=0 kor hakem protokolu geregi uretici kaynak kodu HIC OKUNMADI; uc farkli paradigma ile sifirdan yazilan kesin cozuculer calistirilip kilitlendikten sonra PG17 `alplab_oeis_adaylari` kaydindaki 72 terim ve SHA-256 ozeti ile karsilastirildi.

## 2. Bagimsiz Kesin Cozucu Sonuclari (m = 1..72)

- **Cozucu 1 (OR-Tools CP-SAT):** 72/72 OPTIMAL
- **Cozucu 2 (SciPy HiGHS MILP, klik-ortme kesimli):** 72/72 OPTIMAL
- **Cozucu 3 (Saf C++17 Tomita MCQD):** 72/72 EXACT (0.676 sn)
- **Cozucu 4 (Saf Python Tomita + Ostergard + unittest):** 72/72 OK (2/2 unittest PASS, 32.51 sn)

- **Dogrulanan 72 Terim (m = 1..72):**
  `1,1,1,2,1,1,1,4,2,1,5,3,1,1,1,8,5,4,1,7,3,5,4,5,2,11,1,6,5,1,1,16,10,1,6,4,16,4,4,3,1,1,21,7,16,13,17,7,4,5,1,4,17,1,8,7,9,6,24,11,1,20,1,32,20,1,14,4,5,1,7,7`
- **SHA-256 (JSON kompakt dizi):** `0894f1845eb86e78c71ff2df4a5db583b83c90c1052f45d37f511e8a6231240a`
- **SHA-256 (CSV dizge):** `cc7f7f0033a389be0a3eebce868667b140bb1e926e91760b134f6bcd2fce1f54`
- **Dogrulayici Betik SHA-256:** `2d3e7411f0955406ecea863dd1a43e9f5b268877c2bd3346983e8e5e60037765`

## 3. OEIS Yenilik Teyidi (Yerel + Canli JSON API)

- **Yerel OEIS (`hub_oeis_ara`, 392,167 dizi, Ocak 2026):** 0 eslesme
- **Canli `oeis.org` JSON API (HTTP 200):** 6 farkli on-ek/alt-dizi sorgusunda 0 eslesme; pozitif kontrol Fibonacci (`1,1,2,3,5,8,13,21`) -> count=10 (`A000045`).

## 4. Yapisal Bulgular ve m = 73..85 Uzatmasi

- **Mersenne Modulleri Alt Sinir Isbati (r >= 2):** n = 2^r - 1 icin A = {0, 2, 4, ..., 2^(r-1) - 2} bagimsiz kumedir; b(2^(r-1)) >= 2^(r-2) (r = 2..7 icin kesin esitlik).
- **m = 73..85 Uzatma (13 yeni terim):** `12,5,1,23,11,16,8,7,12,1,18,5,1` (C++17 Tomita MCQD 0.219 sn; 11/13 CP-SAT + HiGHS OPTIMAL).
