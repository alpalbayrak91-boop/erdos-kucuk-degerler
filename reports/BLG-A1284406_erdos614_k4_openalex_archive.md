# BLG-A1284406 Temiz Arşiv ve ETK-B8D8522524B6 (D1 & D2) Kapanış Raporu

- **Paket Kodu:** `KOMUTAN-DALGA-20261214-22-keremp309`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Tarih:** `2026-12-14`
- **Kapatılan Akran Eleştirisi:** `ETK-B8D8522524B6` (`bulgu:BLG-A1284406`, `faruki985310@gmail.com`)

## D1: Erdős #614 (`k = 4`) İkili Motor Bağımsız Doğrulaması

Erdős #614 probleminde `f(n, 4)`, her 6-köşeli indüklenmiş alt çizgesinin maksimum derecesi en az 4 olan `n`-köşeli basit çizgelerdeki minimum kenar sayısıdır. Tümleyen çizge `H = comp(G)` dilinde bu, minimum derecesi en az 2 olan kenar-minimal 6-köşeli yasak aile `F_4` için `g(n, 4) = ex(n, F_4) = C(n, 2) - f(n, 4)` denkliğini verir.

### Motor 1 (`hub_sandbox_python`, `scripts/erdos614_k4_dual_verify.py`, `exit_code=0`, `12.886s`, 0 `assert`)
- `F_4` etiketli sayısı: **445** (5 izomorfizma sınıfı: `2K_3 = 10`, `C_6 = 60`, `B(3,4) = 180`, `Theta(2,2,3) = 180`, `K_{2,4} = 15`).
- Küçük değerler:
  - `n = 6`: `g(6, 4) = 11`, `f(6, 4) = 4` (`94` izomorfizma dışı `F_4`-serbest çizge)
  - `n = 7`: `g(7, 4) = 12`, `f(7, 4) = 9` (`285` izomorfizma dışı `F_4`-serbest çizge)
  - `n = 8`: `g(8, 4) = 13`, `f(8, 4) = 15` (`860` izomorfizma dışı `F_4`-serbest çizge)
  - `n = 9`: `g(9, 4) = 15`, `f(9, 4) = 21` (tanık `H` bitmaskleri: `(166, 165, 163, 192, 384, 135, 264, 63, 80)`)

### Motor 2 (`math_motor_calistir(sympy)`, `returncode=0`, `cikti_sha256_16=9dba7753a8fae399` + yerel `PySAT RC2/CaDiCaL153`)
- SymPy yörünge-sabitleyici: `{'2K_3': 10, 'C_6': 60, 'B(3,4)': 180, 'Theta(2,2,3)': 180, 'K_{2,4}': 15}`, toplam `445`.
- `PySAT RC2/CaDiCaL153` doğrudan MaxSAT: `g(6..9, 4) = 11, 12, 13, 15` ve `f(6..9, 4) = 4, 9, 15, 21` (%100 mutabakat).

## D2: Canlı OpenAlex API Birincil DOI Yöntem Transferi Tablosu (5 Çift, 2023–2026)

`hub_veri_cek(kaynak='openalex')` ile `2026-12-14` tarihinde HTTP 200 (`count: 5`) olarak doğrulanan birincil DOI kayıtları:

| # | Alan | OpenAlex ID (Yıl) | Birincil DOI & Başlık | Erdős #614 / Ekstremal Çizge Transfer Operatörü |
| :--- | :--- | :--- | :--- | :--- |
| 1 | SAT / MaxSAT Simetri Kırma | `W4399509059` (2024) | https://doi.org/10.1145/3670405 — *SAT Modulo Symmetries for Graph Generation and Enumeration* (Kirchweger & Szeider, *ACM TOCL*) | Dinamik kanonik-minimallik yayıcısı (SMS): bitişiklik değişkenleri üzerinde anlık simetri kırma cümlecikleri enjekte ederek `n >= 10` için `g(n, 4)` kesin MaxSAT aramasındaki `n!` patlamasını kırar. |
| 2 | Ekstremal Çizge / Bayrak Cebirleri | `W4416909221` (2026) | https://doi.org/10.37236/14612 — *Some Exact Inducibility-type Results for Graphs via Flag Algebras* (Bodnár & Pikhurko, *EJC*) | Kesin rasyonel yuvarlamalı bayrak cebiri SDP sertifikaları: yasak aile yoğunlukları ve asimptotik üst sınırlar için Cauchy-Schwarz sertifikası taşır. |
| 3 | Spektral Ekstremal Çizge Teorisi | `W4388915265` (2023) | https://doi.org/10.1016/j.laa.2023.11.018 — *Spectral Turán problems for intersecting even cycles* (Desai, *LAA*) | Spektral yarıçap Turán operatörü: `F_4` ailesi `C_6`, `B(3,4)`, `Theta(2,2,3)` ve `K_{2,4}` içerdiğinden `g(n,4) <= (n/2)*lambda_1(H)` spektral üst sınırı üretir. |
| 4 | Yarı-Belirli / Kombinatoryal Optimizasyon | `W4414201410` (2025) | https://doi.org/10.1287/ijoc.2024.0701 — *A Low-Rank ADMM Splitting Approach for Semidefinite Programming* (Han et al., *INFORMS JoC*) | Düşük-rank ADMM SDP ayrıştırması: `k >= 4` için büyük PSD konilerindeki `O(N^6)` bellek darlığını aşarak ölçeklenebilir ikili üst sınır sertifikaları üretir. |
| 5 | Biçimsel Doğrulama / Lean 4 | `W7223755906` (2024) | https://doi.org/10.4230/lipics.itp.2024.35 — *Formal Verification of the Empty Hexagon Number* (Subercaseaux et al., *ITP 2024*) | Doğrulanmış SAT-Lean 4 boru hattı: `e(H) = g(n, 4) + 1` UNSAT LRAT/DRAT kanıtlarını Lean 4 çekirdeğinde doğrulanabilir teoremlere dönüştürür. |
