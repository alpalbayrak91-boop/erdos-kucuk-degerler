# Erdos 272 — Hedef L4 (Derece Teoreminin Kesin Hali)

- **Is ID**: `IS-E272-LEAN` (GUNCELLEME-6, Hedef L4)
- **Paket**: `SAAT-hortazork-202612032020`
- **Hesap**: `hortazork@gmail.com`
- **Maliyet**: `0.0000 USD`
- **Lean Dosyasi**: `projects/e272/teslim/L4_hortazork_20261203-2205.lean` (`139399 B`, `2659` satir)
- **SHA-256 (.lean)**: `147dddb096d70b2f745e53edee414683e318fcb07ccfebf362ced9ca6c3e0ec7`

## Kanitlanan Teorem (HEDEFLER.lean bicimiyle)
```lean
theorem Erdos272.card_le_choose_two_sub_one_of_avoider_ne_erase (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hQne_erase : Q ≠ (Finset.Icc 1 N).erase z)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 - 1
```

## Neyi Kanitlar / Neyi Kanitlamaz
- **Kanitlar**: `FormalConjectures.ErdosProblems.«272»` icindeki `Erdos272.IsArithInterSet` tanimi degistirilmeden, `Q ≠ [N] \ {z}` kosulu altinda `z` iceren ve `Q` ile bos olmayan AP'lerde kesisen her AP-kesisimli `G` ailesi icin `G.card ≤ N.choose 2 - 1` esitsizligini tum `N z : ℕ` icin evrensel olarak kanitlar.
- **Kanit yontemi**: `L3` cift-sayim esitsizliginde (`2 * |D_wide| ≤ |pairs| ≤ 2 * |CZ|`) esitlik durumunda (`|D_wide| = |CZ| > 0`) `dmax = D_wide.max'` alinir. Her `x ∈ CZ` derecesi 2 oldugundan `±2*dmax ∉ CZ` (aksi halde `2*dmax ∈ D_wide`, `dmax` maksimalligiyle celisir); dolayisiyla `{-dmax, +dmax} ⊆ CZ` bir iyi cift olusturur ve `K_C ⊂ CZ.powersetCard 2` saglanarak `|D_wide| + |K_C| + 1 ≤ |CZ| + C(|CZ|, 2)` elde edilir.
- **Kanitlamaz**: `c ≥ 4 → |G| ≤ C(N,2) - 2` (Hedef L5), `t_ns(N) ≤ C(N,2) + 1` veya `t(N) = B(N)` ana sanisini kanitlamaz.
- **`decide` siniri**: `decide` yalnizca Yang Lemma 3.3 totient alt sinirinin sonlu taban araliginda (`M ∈ [2, 120]`, `checkPhiSteps_120`) kullanilir; `M ≥ 121` sonsuz kuyrugu tamsayi teleskopik toplamla, ana teorem tum `N` icin evrenseldir.

## Derleme ve Makine Dogrulamasi
- **Komut**:
```bash
cd /home/alp/.gemini/antigravity/scratch/formal-conjectures && lake env lean /home/alp/workspace/agent-hub/projects/e272/teslim/L4_hortazork_20261203-2205.lean
```
- **Cikis kodu**: `0` (hata yok, uyari yok)
- **Tam cikti**:
```
'Erdos272.card_le_choose_two_sub_one_of_avoider_ne_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- **Hijyen denetimi**: `sorry=0`, `native_decide=0`, `axiom=0`, `chr36=0`.
- **Bagimsiz Python tam taramasi**: `N=3` (6 cift, maks 2 <= 2), `N=4` (24 cift, maks 5 <= 5), `N=5` (70 cift, maks 9 <= 9), `N=6` (180 cift, maks 14 <= 14) tamami gecti.
