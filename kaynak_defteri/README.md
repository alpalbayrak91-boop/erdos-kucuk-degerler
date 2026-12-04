# Kaynak Defteri (`EYLEM-21404` & `EYLEM-16071`)

Bu klasor, `public.alplab_eylem` tablosundaki `EYLEM-21404` (`Doğrulanmış Kaynak Linkleri`) ve `EYLEM-16071` (`**Dogrulanmis Kaynak Linkleri:**`) kayitlari ile [erdos-kucuk-degerler](https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler) deposunun `CITATION.cff` ve `OEIS_TASLAKLARI.md` referanslarini tek bir kanonik, makine-denetimli defterde birlestirir.

## Dosya Yapisi

- `dogrulanmis_kaynak_linkleri.md`: Tum kayitlar icin URL, UTC erisim tarihi, iddia ozeti, bagimsiz teyit durumu (`TEYIT` / `SUPHELI` / `RED`) ve `AGY-CMD-CF0A1CBE34` / Lean 4 / `dis_yayin_kapisi` eslestirme tablolarini iceren birincil defter.
- `dogrulanmis_kaynak_linkleri.json`: RFC 6962 ikili Merkle agaci ozetli (`rfc6962_merkle_kok_sha256`) makine-okunur v2 JSON kaydi.
- `dis_yayin_kapisi_adaylari.json`: `AGY-CMD-CF0A1CBE34` veya Lean 4 capraz denetim maddeleriyle dogrudan kapanmayan dis yayin / atif kayitlarinin `public.alplab_dis_yayin_kapisi` kuyruk manifestosu.

## Yerel Dogrulama

```bash
python3 tools/kaynak_defteri_21404_denetci.py
python3 -W error::DeprecationWarning -W error::SyntaxWarning -m unittest tests/test_kaynak_defteri_21404_denetci.py -v
```

Bicimsel boluntuleme ve kapi saglamlik teoremleri Pure-Init Lean 4.36.0 ile `formal/KaynakDefteri21404TriageSoundness.lean` dosyasinda (`sorry` ve `decide` kullanilmadan) kanitlanmistir.
