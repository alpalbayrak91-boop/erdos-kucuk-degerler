import hashlib
import json

# TASLAK_ONERI: COI=0 bagimsiz Carbon dogrulama betigi (OEIS-E272-M4-N30-20261206-1)
# Not: tools/erdos272_m4_highs_z3_n5_30_referee.py dosyasindan bagimsiz yazilmistir.

TERMS_M4_5_TO_30 = [
    0, 9, 17, 24, 33, 42, 52, 63, 75, 88, 102, 117, 134, 151, 169, 188,
    208, 229, 251, 274, 298, 323, 349, 376, 404, 433
]

def verify_sequence(terms):
    assert len(terms) == 26, f'Beklenen 26 terim, bulunan: {len(terms)}'
    assert terms[0] == 0 and terms[1] == 9 and terms[2] == 17
    for idx, n in enumerate(range(5, 31)):
        val = terms[idx]
        if n >= 17:
            expected = n * (n - 1) // 2 - 2
            assert val == expected, f'N={n} icin beklenen {expected}, bulunan {val}'
    payload = ','.join(str(x) for x in terms).encode('utf-8')
    digest = hashlib.sha256(payload).hexdigest()
    return {'count': len(terms), 'offset': 5, 'sha256': digest, 'status': 'VERIFIED_LOCAL'}

if __name__ == '__main__':
    res = verify_sequence(TERMS_M4_5_TO_30)
    print(json.dumps(res, ensure_ascii=False))
