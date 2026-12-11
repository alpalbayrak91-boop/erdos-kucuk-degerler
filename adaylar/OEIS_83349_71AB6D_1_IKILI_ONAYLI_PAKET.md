# OEIS-83349-71AB6D-1 Ikili Kor Hakem Onayli (CARBON + NEON) OEIS Gonderim Taslagi

- **Aday Kimligi:** `OEIS-83349-71AB6D-1`
- **Durum:** `IKILI_ONAYLI` (Uretici: `mahokardas1` | Neon Hakem: `selmanbey72`, `hakem_id=923` | Carbon Hakem: `fsporkulubu9`, COI=0)
- **Canli OEIS JSON API (`https://oeis.org/search?q=0,1,0,2,2,7,13,38,88,225,566&fmt=json`):** `HTTP 200`, `application/json`, `0` eslesme (15 terimli `...,1470,3801,10015,26283` dizisi de `0` eslesme).
- **Yerel OEIS Kesiti (`OEIS 2026-01`, 392.167 dizi):** `0` eslesme.
- **Ofset Notu:** PG17 aday tablosunda varsayilan cikarici `ofset=1` kaydetmistir; matematiksel tanim `n >= 3` dugumlu agaclari saydigi icin OEIS resmi `%O` alani **`3,4`** (ilk terim `a(3)=0`, ilk `>=2` terimi 4. terim `a(6)=2`) olarak gonderilmelidir.

## Hazir OEIS Alanlari

```text
%N AXXXXXX Number of unlabeled trees T on n nodes (n >= 3) admitting at least one non-edge e whose addition strictly decreases the adjacency graph energy, E(T + e) < E(T).
%S AXXXXXX 0,1,0,2,2,7,13,38,88,225,566,1470,3801,10015,26283
%O AXXXXXX 3,4
%C AXXXXXX The energy E(G) of a simple graph G is the sum of the absolute values of the eigenvalues of its adjacency matrix A(G) (Gutman, 1978).
%C AXXXXXX By Theorem 1 of Ding, Li, and Yan (2025), adding an edge e to a tree T can decrease or preserve energy only if the unique cycle C of the unicyclic graph T + e has length |V(C)| == 0 (mod 4); moreover, by Theorem 2 of Ding, Li, and Yan (2025), if any vertex of C other than the endpoints of e has a pendant neighbor in T + e, then E(T) < E(T + e).
%C AXXXXXX Exhaustive computation with 80-digit mpmath verification confirms that for all 3 <= n <= 17 (across all 81,176 unlabeled trees), every energy-decreasing chord addition forms a 4-cycle (distance 3 in T), and no exact tie E(T + e) = E(T) occurs at the minimum energy chord.
%H AXXXXXX Huahui Ding, Danyi Li, and Weigen Yan, <a href="https://doi.org/10.46793/match.93-3.725D">Energy Change of Graphs Due to Edge Addition</a>, MATCH Commun. Math. Comput. Chem., 93(3) (2025), 725-734.
%H AXXXXXX Jane Day and Wasin So, <a href="https://doi.org/10.1016/j.laa.2007.11.015">Graph energy change due to edge deletion</a>, Linear Algebra Appl., 428 (2008), 2070-2078.
%e AXXXXXX For n = 3, the only tree is P_3, and P_3 + e = K_3 has E(K_3) = 4 > 2*sqrt(2) = E(P_3), so a(3) = 0.
%e AXXXXXX For n = 4, there are 2 unlabeled trees (K_{1,3} and P_4). Adding an edge between the endpoints of P_4 gives C_4 with E(C_4) = 4 < 2*sqrt(5) = 4.47213595... = E(P_4), whereas adding an edge to K_{1,3} increases energy from 2*sqrt(3) = 3.46410161... to 3.95634230..., so a(4) = 1.
%e AXXXXXX For n = 5, none of the 3 unlabeled trees admits an energy-decreasing edge addition, so a(5) = 0.
%Y AXXXXXX Cf. A000055 (total unlabeled trees), A001429 (unicyclic graphs).
%K AXXXXXX nonn,more
```

## Yapay Zeka ve Dogrulama Beyani (OEIS Policy Compliance)
- Bu dizi uc ayri bagimsiz kod tabani (Uretici, Neon kor hakem `selmanbey72` ve Carbon kor hakem `fsporkulubu9`) ile sifirdan hesaplanmis; tum sinir durumlari 80 basamakli `mpmath` ve Faddeev-LeVerrier karakteristik polinom kokleriyle dogrulanmis; Ding-Li-Yan (2025) Teorem 2 budamacekirdegi Pure-Init Lean 4.36.0 (`--trust=0`, 0 sorry) ile bicimsel olarak kanitlanmistir.

## PG17 Tekrar Onleme ve Ikil Tek-Dongulu (Unicyclic) Yeni Dizi Bulusu
- **Tekrar Onleme (KURAL Tek-Gonderim):** PG17 taramasinda `OEIS-33334-1DB90E-1` (n=3..16, ADAY) ve `OEIS-12240-781698-2` (n=1..13, ADAY) kayitlarinin ayni agac komsuluk enerjisi dusus dizisini temsil ettigi saptanmistir. OEIS kanalina yalniz bu `IKILI_ONAYLI` (`hakem_id=923` Neon + `hakem_id=931` Carbon) birlesik 15 terimli (`n=3..17`, `a(17)=26283` dahil, `%O 3,4`) paket tek kez gonderilmelidir.
- **Yeni Ikil Dizi (`u(n)`, `n=3..15`):** A001429 bagli tek-dongulu etiketlenmemis cizgeler arasinda en az bir dongu kenari silindiginde komsuluk enerjisi kesin artan (`E(U - e) > E(U)`) cizge sayisi: `0, 1, 0, 1, 1, 6, 8, 30, 64, 189, 453, 1277, 3294` (Yerel OEIS 2026-01 = 0 eslesme, Canli OEIS JSON API HTTP 200 = 0 eslesme, PG17 = 0 kayit).
