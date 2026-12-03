# Erdos 272 — Hedef L6 (N = 17, z = 9, C = {1, -2, 4, -8} 134 Uyeli Tanik)

- **Is ID**: `IS-E272-LEAN` (GUNCELLEME-6, Hedef L6)
- **Paket**: `SAAT-hortazork-202612032020`
- **Hesap**: `hortazork@gmail.com`
- **Maliyet**: `0.0000 USD`
- **Lean Dosyasi**: `projects/e272/teslim/L6_hortazork_20261203-2205.lean` (`14631 B`, `332` satir)
- **SHA-256 (.lean)**: `b4d406b6c1cb74df457f1345df3b5e8142e5d4ef400306d42fdad4f7f33b81b1`

## Kanitlanan Teorem (HEDEFLER.lean bicimiyle)
```lean
theorem Erdos272.exists_avoider_family_17_9_card_134 :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet 17 G ∧
      (∀ S ∈ G, 9 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ ({2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17} : Finset ℕ))).IsAPOfLength l) ∧
      G.card = 134
```

## Neyi Kanitlar / Neyi Kanitlamaz
- **Kanitlar**: `N = 17`, `z = 9`, `C = {1, -2, 4, -8}` (otelenmis `{10, 7, 13, 1}`, yani `Q = {2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17}`) icin `134 = C(17, 2) - 2` uyeli AP-kesisimli tanik ailesinin varligini kanitlar (`|X| = 12`, `|Y| = 111`, `|Z| = 11`: 9 AP kumesi `d ∈ {1, 2, 4}` + 2 egri 4-lu `{9, 10, 11, 13}` ve `{1, 5, 7, 9}`). Bu tanik, Hedef L5 (`c ≥ 4 → |G| ≤ C(N,2) - 2`) sinirinin `c = 4` icin keskin oldugunu gosterir.
- **Kanitlamaz**: Genel `N` icin `|G| ≤ C(N,2) - 2` ust sinirini (Hedef L5) veya `t(17)` degerini kanitlamaz.
- **`decide` siniri**: Sonlu 134 uyeli tanik listesinin benzersizligi (`Nodup`), artan siralamasi, `[1, 17]` sinirlari, `9` icerimi, `Q` ile AP kesisimi ve `C(134, 2) = 8911` ikili kesisiminin AP ozelligi Lean cekirdeginde `decide` ile (kesinlikle `native_decide` olmadan) dogrulanmistir.

## Derleme ve Makine Dogrulamasi
- **Komut**:
```bash
cd /home/alp/.gemini/antigravity/scratch/formal-conjectures && lake env lean /home/alp/workspace/agent-hub/projects/e272/teslim/L6_hortazork_20261203-2205.lean
```
- **Cikis kodu**: `0` (hata yok, uyari yok)
- **Tam cikti**:
```
'Erdos272.exists_avoider_family_17_9_card_134' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- **Hijyen denetimi**: `sorry=0`, `native_decide=0`, `axiom=0`, `chr36=0`.
