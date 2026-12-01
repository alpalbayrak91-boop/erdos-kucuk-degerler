"""Positive and negative controls for the completion program `borders`."""
import subprocess, itertools, pathlib
def run_border(binary, args, line):
    r = subprocess.run([binary, *map(str, args)], input=line + b'\n', capture_output=True, check=True)
    return r.stdout.split()
def valid(rows, weight):
    return sum(bin(r).count('1') for r in rows) == weight and all(bin(a & b & c).count('1') <= 2 for a, b, c in itertools.combinations(rows, 3))
def control_137(binary, witness):
    """Davies's control: hide the rows missing a 9-column of the 137-one 16x18 witness and recover a completion."""
    rows = [int(s, 2) for s in pathlib.Path(witness).read_text().split()]
    assert len(rows) == 16 and valid(rows, 137)
    sel = next(j for j in range(18) if sum((r >> j) & 1 for r in rows) == 9)
    fixed = [r for r in rows if r & (1 << sel)]
    blocks = [sum(((r >> c) & 1) << i for i, r in enumerate(fixed)) for c in range(18) if c != sel]
    out = run_border(binary, ('inside', len(fixed), 17, 16 - len(fixed), 5, 12, 137), ' '.join(map(str, blocks)).encode())
    res = tuple(map(int, out[1:]))
    return bool(out) and out[0] == b'completion' and len(res) == 16 and valid(res, 137)
def control_cyclic20(binary):
    """20x20 circulant with 180 ones (z(20,20;3,3) = 180): mark a row; the 11 missing columns are recovered at
    weight 180 and no completion exists at weight 181."""
    S = [0, 2, 3, 6, 7, 8, 9, 11, 15]
    rows = [sum(1 << ((i + s) % 20) for s in S) for i in range(20)]
    assert valid(rows, 180)
    sup = [j for j in range(20) if (rows[0] >> j) & 1]
    blocks = [sum(((rows[i] >> c) & 1) << k for k, c in enumerate(sup)) for i in range(1, 20)]
    line = ' '.join(map(str, blocks)).encode()
    out = run_border(binary, ('inside', 9, 19, 11, 9, 9, 180), line)
    pos = bool(out) and out[0] == b'completion'
    out2 = run_border(binary, ('inside', 9, 19, 11, 8, 19, 181), line)
    neg = out2 == [b'excluded', b'1']
    return pos, neg
