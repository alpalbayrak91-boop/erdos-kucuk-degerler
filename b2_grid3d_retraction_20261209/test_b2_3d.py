import unittest

def verify_grid3d_b2(a, b, c, sources):
    verts = [(x, y, z) for x in range(a) for y in range(b) for z in range(c)]
    vset = set(verts)
    burned = set()
    for s in sources:
        assert s in vset, f'Invalid vertex {s}'
        nxt = set(burned)
        nxt.add(s)
        for x, y, z in verts:
            if (x, y, z) in nxt:
                continue
            cnt = 0
            for dx, dy, dz in ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
                if (x+dx, y+dy, z+dz) in burned:
                    cnt += 1
            if cnt >= 2:
                nxt.add((x, y, z))
        burned = nxt
    return len(burned) == a * b * c

WITNESSES = {
    (2, 2, 11): [(0,0,4),(0,1,5),(0,1,7),(1,1,8),(0,0,2),(0,0,10),(1,0,1),(1,1,0),(1,1,10),(0,0,8)],
    (2, 2, 12): [(0,0,4),(1,1,6),(1,1,4),(1,1,2),(1,1,8),(1,1,0),(1,0,10),(0,1,10),(1,0,11),(0,1,11)],
    (2, 2, 13): [(0,0,4),(0,1,3),(1,1,10),(0,1,9),(0,0,8),(1,1,2),(0,1,12),(0,0,6),(0,0,0),(1,1,0),(1,1,6)],
    (2, 2, 14): [(0,0,5),(0,0,7),(0,1,8),(0,0,2),(1,0,3),(1,0,9),(0,0,0),(0,0,13),(1,1,11),(0,0,11),(1,1,13),(1,1,0)],
    (3, 3, 6):  [(1,1,2),(1,2,3),(1,2,0),(0,0,3),(2,0,4),(2,0,1),(1,1,5),(0,2,5),(2,2,5)],
    (3, 3, 7):  [(1,1,3),(1,0,2),(0,2,3),(2,1,4),(1,1,0),(1,1,5),(1,1,6),(2,1,6),(2,0,0)],
    (3, 3, 8):  [(0,1,2),(1,2,3),(1,1,4),(1,0,5),(2,1,1),(1,0,7),(1,0,0),(2,2,6),(2,1,7),(0,2,7)],
    (4, 4, 4):  [(1,1,1),(2,2,2),(2,3,1),(3,3,3),(0,1,0),(2,0,1),(3,1,0),(0,0,3),(0,3,3)],
}

class TestB2Grid3D(unittest.TestCase):
    def test_all_witnesses(self):
        for (a, b, c), srcs in WITNESSES.items():
            with self.subTest(grid=(a, b, c), T=len(srcs)):
                self.assertTrue(verify_grid3d_b2(a, b, c, srcs))
                # Dropping last source must NOT burn full grid (non-triviality)
                self.assertFalse(verify_grid3d_b2(a, b, c, srcs[:-1]))

    def test_retraction_projection(self):
        # Projecting P_2xP_2xP_12 T=10 witness onto P_2xP_2xP_11 via clampZ must burn P_2xP_2xP_11 in 10 rounds
        proj = [(x, y, min(z, 10)) for (x, y, z) in WITNESSES[(2, 2, 12)]]
        self.assertTrue(verify_grid3d_b2(2, 2, 11, proj))
        # Projecting P_3xP_3xP_7 T=9 witness onto P_3xP_3xP_6 via clampZ must burn P_3xP_3xP_6 in 9 rounds
        proj3 = [(x, y, min(z, 5)) for (x, y, z) in WITNESSES[(3, 3, 7)]]
        self.assertTrue(verify_grid3d_b2(3, 3, 6, proj3))

if __name__ == '__main__':
    unittest.main(verbosity=2)
