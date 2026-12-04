# EYLEM-62571 — Erdős #272 Genel İki-Yıldız Rejimi (`|F| ≤ C(N, 2) + 1`) BOŞLUK 1, 2 ve 3 Kapanış Raporu

- **Paket:** `STRAT-350ABD237D` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `hortazork` | **Maliyet:** `0.0000 USD`
- **Yeni Lean 4 Dosyası:** `FormalConjectures/ErdosProblems/Erdos272TwoStarBosluk123Closure.lean`
- **Birim Test Dosyası:** `tests/test_eylem_62571_bosluk3a_core_injection.py`
- **Lean Derleme:** `hub_sandbox_lean` (`job_id=strat_350abd237d_bosluk123_v5`, `exit_code=0`, 0 hata, 0 uyarı, `sorry` yok, `native_decide` yok, ek `axiom` yok)
- **Notion Kaydı:** https://app.notion.com/p/42cce2543cc58125b95bd93cc0ced8ea?pvs=204

## 1. BOŞLUK 1, 2 ve 3 Durum Tablosu

| BOŞLUK | İddia / Alt-Rejim | Durum Etiketi | Tek Satır Gerekçe |
|---|---|---|---|
| **BOŞLUK 1** | `T_x ≠ ∅, T_y ≠ ∅` eğri üyeler doğrusal sınırı (`|C*_{a,b}| ≤ 8(N-1)` ve 5-yıldız toplamı `|F_{≤3}| + |C_all| ≤ 48N - 52`) | **KANITLANDI** | Bölen-çifti üst sınırı `|C*_{a,b}| ≤ 2τ(D)² ≤ 8(N-1)` (`STRAT-FBB6C30E83`, `STRAT-553498AA25`) ve bu turdaki `bosluk1_curved_five_star_assembly` teoremiyle evrensel olarak kapatıldı (`decide` yok). |
| **BOŞLUK 2** | Tek kaçınıcı ara bandı (`|F_y| = 1`, `2 ≤ m < ε_x`, özellikle `N ≥ 13, 7 ≤ x ≤ N-6`) | **KANITLANDI** | `m = 2` için `ε_x = 0` doğrudan genellenmese de (`bosluk2_m2_eps0_counterexample`), delikli pencere çift sayımı `|D_+| ≤ m` + sıkılık kaybı (`Q_diff ≥ 1`) ile tüm `m ≥ 1` için `|F| ≤ C(N,2) < C(N,2)+1` (`bosluk2_intermediate_band_closure`, `decide` yok). |
| **BOŞLUK 3 (Naif `hGap3` Hedefi)** | `|F_y| + |D_1| ≤ 1 + m_y + |Q_{F_y} \ K_x|` (`Q₀ ∈ F_y, F_x ≠ ∅, 2m_y+4 ≤ N` dahil) | **KARSI_ORNEK** | `x = 1`, `[1..N] ∈ F_xy`, `F_x = {{1,4}}`, `F_y = {[2+p..N-s]}` ailesi tüm `N ≥ 5` (`m_y=2: 4 > 3`) ve `N ≥ 12` (`m_y=4: 9 > 6`) için naif hedefi çürütür (`bosluk3a_naive_hgap3_refutation_arithmetic` + `N=8` aile doğrulaması `bosluk3a_N8_hgap3_counterexample_valid_by_decide`). |
| **BOŞLUK 3 (Genel `N` / Alt-Rejimler 3A-3B)** | Genel `|F_y| ≥ 2` için `|F| ≤ C(N,2)+1` (yeni kapanan: küçük `m_y`, `x ∈ {1,N}`, AP-ağırlıklı `Z_x ∪ Z_xy`; kalan: büyük `m_y`, eğri `C`, iç `x`, `Q₀ ∉ F_y`) | **ACIK** | Bu turda `2m_y + 4 ≤ N`, `x ∈ {1, N}` AP-ağırlıklı alt-rejimi `bosluk3a_core_protected_ap_injection` + `bosluk3a_small_my_endpoint_ap_closure` ile evrensel olarak kapatıldı (`decide` yok); genel `N` için fazla-düzeltilmiş `Bosluk3GeneralOpenTarget` (`|F_y| + |Z| ≤ 1 + m_y + |K_x ∪ Q_{F_y}|`) eğri `C`, büyük `m_y` (`2m_y+4 > N`), iç `x` ve `Q₀ ∉ F_y` bölgelerinde açıktır. |

## 2. Bu Turun Yeni Matematiksel Bulguları (BOŞLUK 3A)

### 2.1 Naif `hGap3` Hedefinin Evrensel Çürütülmesi (`KARSI_ORNEK`)
Önceki indirgeme dosyalarındaki (`Erdos272TwoStarBosluk3MultiAvoider.lean`, `Erdos272TwoStarBosluk123Sublemmas.lean`) naif `|F_y| ≤ 1 + m_y + |Q_{F_y} \ K_x|` hedefi `|K_x| - |Z_x ∪ Z_{xy}|` fazlasını çöpe attığı için genel olarak yanlıştır:
- Her `N ≥ 5` için `x = 1, y = 3`, `F_xy = {{1,3}, [1..N]}`, `F_x = {{1,4}}`, `F_y = {[2..N], [3..N], [2..N-1], [3..N-1]}` geçerli, yıldızsız, ikişerli AP-kesişimli ailedir (`Q₀ ∈ F_y`, `F_x ≠ ∅`, `m_y = 2`, `N ≥ 8` için `2m_y + 4 ≤ N`), ancak `[1..N] ∈ Z_1y` tüm kötü çiftleri örttüğünden `Q_{F_y} \ K_1 = ∅` ve `|F_y| = 4 > 3 = 1 + 2 + 0`.
- `N = 12`, `P = S = 2`, `m_y = 4`, `2m_y + 4 = 12 ≤ N`, `F_x = {{1,4,7}}` için `Q_{F_y} \ K_1 = {{2,3}}` ve `|F_y| = 9 > 6 = 1 + 4 + 1`.

### 2.2 Yeni Evrensel Teorem: Çekirdek-Korumalı AP Enjeksiyonu (`KANITLANDI`, `decide` yok)
Doğru kimlik `|K_x ∪ Q_{F_y}| = |Q_{F_y}| + |K_x \ Q_{F_y}|` ayrışımıdır. `Q₀ = [2..N] ∈ F_y`, `x = 1` ve `2(P+S) + 4 ≤ N` (`d = 1` aralık çöküşü) altında çekirdek `Core = [2+P, N-S]` her `B ∈ F_y` tarafından kapsandığından en az bir ucu `Core` içinde olan hiçbir çift `Q_{F_y}` içine düşemez.

**Teorem (`bosluk3a_core_protected_ap_injection`):** Her `N ≥ 4`, `2(P+S) + 4 ≤ N`, `d ≥ 1`, `R ≥ 3` (`1 + Rd ≤ N`) için `S_d^hit = {r ∈ [3..R] : 2+P ≤ 1+rd}` kümesi, `Q_{F_y}` dışındaki `d`-ilkel kötü çiftler havuzuna (`coreProtectedBadPairs N P S d R`) birebir gömülür:
- `2 + P ≤ 1 + d` ise `f(r) = (1, r)` (`1 + d ∈ Core`),
- `d ≤ P` ise `1 + rd ≤ N - S` için `f(r) = (1, r)` ve `1 + rd > N - S` için `f(r) = (r - s_d, r - s_d + 1)`.

## 3. Doğrulama Kanıtları
- **Lean 4:** `hub_sandbox_lean` (`job_id=strat_350abd237d_bosluk123_v5`) — `exit_code=0`, 0 hata, 0 uyarı, `sorryAx` yok, `native_decide` yok. `bosluk3a_N8_hgap3_counterexample_valid_by_decide` dışındaki tüm 7 teorem `decide` kullanmadan evrensel kanıtlanmıştır.
- **Python Birim Testi:** `python3 -m unittest -v test_eylem_62571_bosluk3a_core_injection.py` — 4/4 test `OK` (0.873s; >10.000 `(N, P, S, d, R)` örneği).
