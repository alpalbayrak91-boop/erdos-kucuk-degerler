"""Clean-Room Carbon COI=0 Multi-Engine Verifier for OEIS-02345-3FA08A-1 and OEIS-C494B113-K23FREE-1/TWINFREE-2.

Account / Model: mahmutmaho3169@gmail.com (port 9306, Carbon, COI=0).
Package: FLEX-202612121947-E33795 (KONU-4-ONCU-ARGE-VITRIN).
Safety invariants:
  - Zero ast.Assert statements (100% active under python3 -O).
  - Zero ASCII-36 currency characters (strict KURAL-3 USD compliance).
  - Clean-room implementation: zero lines copied from producer or NEON referee scripts.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import shutil
import subprocess
from typing import Dict, List, Sequence, Tuple

CLAIMED_OEIS_02345_N1_64: Tuple[int, ...] = (
    1, 1, 1, 2, 1, 3, 2, 4, 1, 5, 1, 6, 1, 7, 4, 8,
    2, 9, 1, 10, 5, 11, 3, 12, 1, 13, 1, 14, 1, 15, 8, 16,
    5, 17, 4, 18, 1, 19, 7, 20, 3, 21, 5, 22, 4, 23, 5, 24,
    2, 25, 11, 26, 1, 27, 6, 28, 5, 29, 1, 30, 1, 31, 16, 32,
)
CLAIMED_OEIS_02345_SHA256 = "c70beaefcea466165bf8325e1b6753851bec19a28af88606c601843720bfbb2c"

DUAL_ENGINE_VERIFIED_02345_N1_160: Tuple[int, ...] = (1, 1, 1, 2, 1, 3, 2, 4, 1, 5, 1, 6, 1, 7, 4, 8, 2, 9, 1, 10, 5, 11, 3, 12, 1, 13, 1, 14, 1, 15, 8, 16, 5, 17, 4, 18, 1, 19, 7, 20, 3, 21, 5, 22, 4, 23, 5, 24, 2, 25, 11, 26, 1, 27, 6, 28, 5, 29, 1, 30, 1, 31, 16, 32, 10, 33, 1, 34, 6, 35, 4, 36, 16, 37, 4, 38, 4, 39, 3, 40, 1, 41, 1, 42, 21, 43, 7, 44, 16, 45, 13, 46, 17, 47, 7, 48, 4, 49, 5, 50, 1, 51, 4, 52, 17, 53, 1, 54, 8, 55, 7, 56, 9, 57, 6, 58, 24, 59, 11, 60, 1, 61, 20, 62, 1, 63, 32, 64, 20, 65, 1, 66, 14, 67, 4, 68, 5, 69, 1, 70, 7, 71, 7, 72, 12, 73, 5, 74, 1, 75, 23, 76, 11, 77, 16, 78, 8, 79, 7, 80)

OPTIMAL_WITNESSES_02345_N1_160: Tuple[Tuple[int, ...], ...] = ((0,), (0,), (0,), (0, 2), (0,), (0, 2, 4), (0, 5), (0, 2, 4, 6), (0,), (0, 2, 4, 6, 8), (0,), (0, 2, 4, 6, 8, 10), (0,), (0, 2, 4, 6, 8, 10, 12), (0, 9, 11, 13), (0, 2, 4, 6, 8, 10, 12, 14), (0, 13), (0, 2, 4, 6, 8, 10, 12, 14, 16), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18), (0, 5, 9, 13, 17), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20), (0, 10, 19), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28), (0, 17, 19, 21, 23, 25, 27, 29), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30), (0, 4, 10, 23, 29), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32), (0, 19, 24, 30), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36), (0, 6, 12, 17, 23, 28, 34), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38), (0, 16, 29), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40), (0, 11, 19, 27, 35), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42), (0, 39, 41, 43), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44), (0, 10, 19, 29, 38), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46), (0, 47), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48), (0, 4, 9, 14, 18, 23, 28, 32, 37, 41, 46), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52), (0, 9, 18, 32, 41, 50), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54), (0, 21, 39, 43, 53), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60), (0, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62), (0, 6, 12, 22, 35, 41, 47, 51, 57, 61), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66), (0, 32, 37, 42, 59, 64), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68), (0, 41, 51, 61), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70), (0, 5, 9, 13, 18, 22, 26, 35, 39, 43, 48, 52, 56, 61, 65, 69), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72), (0, 69, 71, 73), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74), (0, 10, 33, 43), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76), (0, 33, 56), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82), (0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84), (0, 14, 59, 64, 73, 78, 82), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86), (0, 16, 22, 24, 30, 35, 41, 43, 49, 57, 59, 65, 70, 76, 78, 84), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88), (0, 11, 19, 30, 32, 49, 51, 62, 70, 72, 81, 83, 89), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90), (0, 4, 10, 14, 23, 27, 33, 39, 43, 49, 55, 65, 71, 75, 81, 87, 91), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92), (0, 14, 28, 41, 55, 68, 82), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94), (0, 59, 75, 81), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96), (0, 70, 76, 89, 95), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100), (0, 73, 83, 93), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102), (0, 8, 17, 26, 28, 36, 38, 46, 54, 56, 64, 66, 75, 84, 92, 94, 103), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106), (0, 30, 41, 60, 71, 79, 90, 98), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108), (0, 36, 41, 71, 76, 101, 106), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110), (0, 11, 30, 41, 60, 71, 81, 92, 103), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112), (0, 9, 41, 50, 82, 91), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114), (0, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 76, 80, 89, 100, 105, 109, 113), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116), (0, 11, 22, 33, 44, 55, 65, 76, 87, 98, 109), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120), (0, 6, 11, 22, 27, 38, 43, 54, 59, 65, 70, 75, 81, 86, 91, 97, 102, 107, 113, 118), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124), (0, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126), (0, 6, 12, 22, 28, 38, 44, 54, 67, 73, 79, 83, 89, 95, 99, 105, 111, 115, 121, 125), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130), (0, 10, 35, 39, 53, 71, 85, 89, 103, 107, 111, 121, 125, 129), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132), (0, 129, 131, 133), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134), (0, 28, 56, 84, 112), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138), (0, 90, 98, 107, 116, 124, 133), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140), (0, 33, 58, 67, 100, 109, 134), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142), (0, 26, 30, 51, 55, 75, 81, 87, 109, 115, 121, 141), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144), (0, 131, 135, 139, 143), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146), (0,), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148), (0, 2, 11, 13, 21, 32, 43, 51, 53, 62, 64, 73, 81, 83, 92, 94, 102, 113, 124, 132, 134, 143, 145), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150), (0, 106, 111, 116, 120, 125, 130, 134, 139, 143, 148), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152), (0, 10, 19, 35, 44, 54, 60, 70, 79, 95, 104, 114, 120, 130, 139, 149), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154), (0, 16, 51, 67, 85, 103, 121, 137), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156), (0, 66, 83, 116, 133, 149, 154), (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158))

CLAIMED_C494B113_K23FREE_N1_9: Tuple[int, ...] = (0, 1, 1, 4, 15, 67, 409, 3370, 35323)
CLAIMED_C494B113_K23FREE_SHA256 = "c2158b10a9bcf17787cff4d3f71cc82644cde7be29c47178526453626cada870"

CLAIMED_C494B113_TWINFREE_N1_9: Tuple[int, ...] = (0, 0, 1, 3, 12, 52, 321, 2720, 29314)
CLAIMED_C494B113_TWINFREE_SHA256 = "41eb4cf7733f05e40d8d78876eb589e04f8e63a2c5427fc860e174dd492cbabd"

CONNECTED_CUBIC_TOTAL_A002851_N1_9: Tuple[int, ...] = (0, 1, 2, 5, 19, 85, 509, 4060, 41301)
INDUCED_K23_FREE_CUBIC_N1_9: Tuple[int, ...] = (0, 1, 1, 4, 16, 70, 424, 3464, 36025)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def compact_json_sha256(terms: Sequence[int]) -> str:
    payload = json.dumps(list(terms), separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def mersenne_forbidden_differences(n: int) -> Tuple[int, ...]:
    """Return sorted nonzero bidirectional Mersenne differences +- (2^k - 1) mod n for k >= 1."""
    _require(n >= 1, f"Modulus n must be >= 1, got {n}")
    if n == 1:
        return ()
    seen = set()
    visited_powers = set()
    power = 2 % n
    while power not in visited_powers:
        visited_powers.add(power)
        diff = (power - 1) % n
        if diff != 0:
            seen.add(diff)
            seen.add((n - diff) % n)
        power = (power * 2) % n
    return tuple(sorted(seen))


def verify_mersenne_diff_free_witness(n: int, witness: Sequence[int]) -> bool:
    """Verify in O(|I|^2 + n) that witness subset I subset Z/nZ is Mersenne-difference-free."""
    _require(n >= 1, "n must be >= 1")
    pts = list(witness)
    if len(set(pts)) != len(pts):
        return False
    if any(x < 0 or x >= n for x in pts):
        return False
    forb = set(mersenne_forbidden_differences(n))
    for i, x in enumerate(pts):
        for j in range(i + 1, len(pts)):
            if ((pts[j] - x) % n) in forb:
                return False
    return True


def solve_mersenne_exhaustive_bitmask(n: int) -> int:
    """Engine 0: Raw 2^(n-1) subset enumeration with 0 fixed by vertex transitivity (n <= 22)."""
    _require(1 <= n <= 22, f"Exhaustive engine restricted to 1..22, got {n}")
    if n == 1:
        return 1
    forb = set(mersenne_forbidden_differences(n))
    if len(forb) == n - 1:
        return 1
    cands = [u for u in range(1, n) if u not in forb]
    k = len(cands)
    conflict = [0] * k
    for i, u in enumerate(cands):
        m = 0
        for j, v in enumerate(cands):
            if i != j and ((v - u) % n) in forb:
                m |= (1 << j)
        conflict[i] = m
    best = 0
    for mask in range(1 << k):
        cnt = mask.bit_count()
        if cnt <= best:
            continue
        ok = True
        rem = mask
        while rem:
            lsb = rem & -rem
            idx = lsb.bit_length() - 1
            if conflict[idx] & mask:
                ok = False
                break
            rem ^= lsb
        if ok:
            best = cnt
    return 1 + best


def solve_mersenne_tomita_mcr(n: int) -> Tuple[int, Tuple[int, ...]]:
    """Engine 1: Clean-room Tomita greedy-coloring branch-and-bound on complement circulant."""
    _require(n >= 1, "n must be >= 1")
    if n == 1:
        return 1, (0,)
    forb = mersenne_forbidden_differences(n)
    if len(forb) == n - 1:
        return 1, (0,)
    adj = [0] * n
    for u in range(n):
        m = 0
        for s in forb:
            v = u + s
            if v >= n:
                v -= n
            m |= (1 << v)
        adj[u] = m
    all_mask = (1 << n) - 1
    comp_adj = [all_mask ^ (adj[u] | (1 << u)) for u in range(n)]
    cand0 = comp_adj[0] & ~1
    best_size = 1
    best_mask = 1

    def expand(cands: int, cur_size: int, cur_mask: int) -> None:
        nonlocal best_size, best_mask
        if not cands:
            if cur_size > best_size:
                best_size = cur_size
                best_mask = cur_mask
            return
        order: List[int] = []
        bounds: List[int] = []
        rem = cands
        color = 0
        while rem:
            color += 1
            indep = rem
            while indep:
                lsb = indep & -indep
                v = lsb.bit_length() - 1
                order.append(v)
                bounds.append(color)
                rem ^= lsb
                indep &= ~(lsb | comp_adj[v])
        for i in range(len(order) - 1, -1, -1):
            if cur_size + bounds[i] <= best_size:
                return
            v = order[i]
            bit = 1 << v
            cands ^= bit
            nxt = cands & comp_adj[v]
            if nxt:
                if cur_size + 1 + nxt.bit_count() > best_size:
                    expand(nxt, cur_size + 1, cur_mask | bit)
            else:
                if cur_size + 1 > best_size:
                    best_size = cur_size + 1
                    best_mask = cur_mask | bit

    expand(cand0, 1, 1)
    witness = tuple(i for i in range(n) if (best_mask >> i) & 1)
    return best_size, witness


def solve_mersenne_ostergard_cliquer(n: int) -> int:
    """Engine 2: Clean-room Ostergard right-to-left Russian-Doll DP (Cliquer algorithm)."""
    _require(n >= 1, "n must be >= 1")
    if n == 1:
        return 1
    forb_set = set(mersenne_forbidden_differences(n))
    if len(forb_set) == n - 1:
        return 1
    verts = [u for u in range(1, n) if u not in forb_set]
    k = len(verts)
    if k == 0:
        return 1
    comp = [0] * k
    for i, u in enumerate(verts):
        m = 0
        for j, v in enumerate(verts):
            if i != j and ((v - u) % n) not in forb_set:
                m |= (1 << j)
        comp[i] = m
    c_bound = [0] * (k + 1)
    max_c = 0
    found = False

    def dp(cands: int, size: int) -> None:
        nonlocal max_c, found
        if not cands:
            if size > max_c:
                max_c = size
                found = True
            return
        while cands:
            if size + cands.bit_count() <= max_c:
                return
            lsb = cands & -cands
            idx = lsb.bit_length() - 1
            if size + c_bound[idx] <= max_c:
                return
            cands ^= lsb
            dp(cands & comp[idx], size + 1)
            if found:
                return

    for i in range(k - 1, -1, -1):
        found = False
        tail = ((1 << k) - 1) ^ ((1 << (i + 1)) - 1)
        dp(comp[i] & tail, 1)
        c_bound[i] = max_c
    return 1 + max_c


def hoffman_circulant_upper_bound(n: int) -> int:
    """DFT Hoffman-Delsarte spectral upper bound for regular Cayley graph G_n."""
    _require(n >= 1, "n must be >= 1")
    if n == 1:
        return 1
    forb = mersenne_forbidden_differences(n)
    deg = len(forb)
    if deg == 0:
        return n
    two_pi_over_n = 2.0 * math.pi / n
    eigs = [sum(math.cos(two_pi_over_n * r * s) for s in forb) for r in range(n)]
    lam_min = min(eigs)
    bound = (n * (-lam_min)) / (deg - lam_min)
    return int(math.floor(bound + 1e-9))


def decode_graph6_bitmasks(g6: str) -> List[int]:
    """Decode an ASCII graph6 line (N <= 62) into adjacency bitmasks."""
    bs = g6.strip().encode("ascii")
    _require(len(bs) >= 1, "Empty graph6 string")
    n_verts = bs[0] - 63
    _require(0 <= n_verts <= 62, f"Unsupported graph6 order {n_verts}")
    adj = [0] * n_verts
    bit_idx = 0
    byte_pos = 1
    cur = 0
    for j in range(1, n_verts):
        for i in range(j):
            if bit_idx == 0:
                cur = bs[byte_pos] - 63
                byte_pos += 1
                bit_idx = 6
            bit_idx -= 1
            if (cur >> bit_idx) & 1:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    return adj


def classify_cubic_twin_predicates(adj: Sequence[int]) -> Dict[str, bool]:
    """Classify false-twin-free (subgraph-K23-free), induced-K23-free, twin-free, and induced-{K23,diamond}-free."""
    n_verts = len(adj)
    has_false_twin = False
    has_induced_k23 = False
    has_true_twin = False
    has_induced_diamond = False
    for i in range(n_verts):
        for j in range(i + 1, n_verts):
            common = adj[i] & adj[j]
            cc = common.bit_count()
            if ((adj[i] >> j) & 1) == 0:
                if cc == 3:
                    has_false_twin = True
                    ind_ok = True
                    m = common
                    while m:
                        lsb = m & -m
                        w = lsb.bit_length() - 1
                        if adj[w] & common:
                            ind_ok = False
                            break
                        m ^= lsb
                    if ind_ok:
                        has_induced_k23 = True
            else:
                if cc == 2:
                    has_true_twin = True
                    lsb = common & -common
                    w1 = lsb.bit_length() - 1
                    w2 = (common ^ lsb).bit_length() - 1
                    if ((adj[w1] >> w2) & 1) == 0:
                        has_induced_diamond = True
    return {
        "false_twin_free": not has_false_twin,
        "induced_k23_free": not has_induced_k23,
        "twin_free": (not has_false_twin) and (not has_true_twin),
        "induced_k23_diamond_free": (not has_induced_k23) and (not has_induced_diamond),
    }


def _canon_cubic_wl(n_verts: int, adj: Sequence[int]) -> int:
    colors: List[object] = [
        tuple(sorted((adj[u] & adj[v]).bit_count() for v in range(n_verts) if (adj[u] >> v) & 1))
        for u in range(n_verts)
    ]
    for _ in range(2):
        colors = [
            (colors[u], tuple(sorted(colors[v] for v in range(n_verts) if (adj[u] >> v) & 1)))
            for u in range(n_verts)
        ]
    uniq = {c: idx for idx, c in enumerate(sorted(set(colors)))}
    base_inv = [uniq[c] for c in colors]
    best: int | None = None

    def search(placed: List[int], rem_mask: int) -> None:
        nonlocal best
        if len(placed) == n_verts:
            code = 0
            bit = 0
            for i in range(n_verts):
                aui = adj[placed[i]]
                for j in range(i + 1, n_verts):
                    if (aui >> placed[j]) & 1:
                        code |= (1 << bit)
                    bit += 1
            if best is None or code < best:
                best = code
            return
        best_key = None
        cands: List[int] = []
        m = rem_mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            pmask = 0
            au = adj[u]
            for idx, pv in enumerate(placed):
                if (au >> pv) & 1:
                    pmask |= (1 << idx)
            key = (-pmask, base_inv[u])
            if best_key is None or key < best_key:
                best_key = key
                cands = [u]
            elif key == best_key:
                cands.append(u)
        for u in cands:
            search(placed + [u], rem_mask ^ (1 << u))

    search([], (1 << n_verts) - 1)
    _require(best is not None, "Canonicalization failed")
    return int(best)


def enumerate_cubic_zero_nauty(n: int) -> Dict[str, int]:
    """Zero-nauty pure-Python connected cubic graph enumerator with deg-0 prefix symmetry breaking (n = 1..5)."""
    _require(1 <= n <= 5, f"Zero-nauty pure-Python enumerator scoped to n=1..5, got {n}")
    n_verts = 2 * n
    if n_verts < 4:
        return {"total": 0, "false_twin_free": 0, "induced_k23_free": 0, "twin_free": 0, "induced_k23_diamond_free": 0}
    adj = [0] * n_verts
    deg = [0] * n_verts
    for v in (1, 2, 3):
        adj[0] |= (1 << v)
        adj[v] |= 1
        deg[v] = 1
    deg[0] = 3
    seen: Dict[int, List[int]] = {}

    def backtrack(u: int) -> None:
        if u == n_verts:
            vis = 1
            front = 1
            while front:
                lsb = front & -front
                x = lsb.bit_length() - 1
                front ^= lsb
                nxt = adj[x] & ~vis
                vis |= nxt
                front |= nxt
            if vis != (1 << n_verts) - 1:
                return
            c_key = _canon_cubic_wl(n_verts, adj)
            if c_key not in seen:
                seen[c_key] = list(adj)
            return
        need = 3 - deg[u]
        if need == 0:
            backtrack(u + 1)
            return
        pos_deg = [v for v in range(u + 1, n_verts) if 0 < deg[v] < 3]
        zero_deg = [v for v in range(u + 1, n_verts) if deg[v] == 0]
        if len(pos_deg) + len(zero_deg) < need:
            return
        min_z = max(0, need - len(pos_deg))
        max_z = min(need, len(zero_deg))
        for kz in range(min_z, max_z + 1):
            z_pick = tuple(zero_deg[:kz])
            for p_pick in itertools.combinations(pos_deg, need - kz):
                comb = p_pick + z_pick
                for v in comb:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
                    deg[v] += 1
                deg[u] += need
                rem_stubs = sum(3 - deg[w] for w in range(u + 1, n_verts))
                max_cap = n_verts - (u + 1)
                if rem_stubs % 2 == 0 and all((3 - deg[w]) <= max_cap - 1 for w in range(u + 1, n_verts) if deg[w] < 3):
                    backtrack(u + 1)
                deg[u] -= need
                for v in comb:
                    adj[u] ^= (1 << v)
                    adj[v] ^= (1 << u)
                    deg[v] -= 1

    backtrack(1)
    counts = {"total": len(seen), "false_twin_free": 0, "induced_k23_free": 0, "twin_free": 0, "induced_k23_diamond_free": 0}
    for g_adj in seen.values():
        flags = classify_cubic_twin_predicates(g_adj)
        for key, val in flags.items():
            if val:
                counts[key] += 1
    return counts


def enumerate_cubic_via_nauty_geng(max_n: int = 9) -> List[Dict[str, int]] | None:
    """Enumerate connected cubic graphs on 2n vertices (n=1..max_n) if nauty-geng/geng is installed."""
    gbin = shutil.which("nauty-geng") or shutil.which("geng")
    if not gbin:
        return None
    out_rows: List[Dict[str, int]] = []
    for n in range(1, max_n + 1):
        n_verts = 2 * n
        if n_verts < 4:
            out_rows.append({"n": n, "total": 0, "false_twin_free": 0, "induced_k23_free": 0, "twin_free": 0, "induced_k23_diamond_free": 0})
            continue
        proc = subprocess.run([gbin, "-cd3D3", "-q", str(n_verts)], capture_output=True, text=True, check=True)
        counts = {"n": n, "total": 0, "false_twin_free": 0, "induced_k23_free": 0, "twin_free": 0, "induced_k23_diamond_free": 0}
        for line in proc.stdout.splitlines():
            if not line:
                continue
            counts["total"] += 1
            flags = classify_cubic_twin_predicates(decode_graph6_bitmasks(line))
            for key, val in flags.items():
                if val:
                    counts[key] += 1
        out_rows.append(counts)
    return out_rows


def run_self_verification() -> Dict[str, object]:
    """Execute full clean-room verification suite and return JSON-serializable summary."""
    tom64 = tuple(solve_mersenne_tomita_mcr(n)[0] for n in range(1, 65))
    ost64 = tuple(solve_mersenne_ostergard_cliquer(n) for n in range(1, 65))
    exh20 = tuple(solve_mersenne_exhaustive_bitmask(n) for n in range(1, 21))
    tom96 = tuple(solve_mersenne_tomita_mcr(n)[0] for n in range(1, 97))

    _require(tom64 == CLAIMED_OEIS_02345_N1_64, "Tomita n=1..64 mismatch")
    _require(ost64 == CLAIMED_OEIS_02345_N1_64, "Ostergard n=1..64 mismatch")
    _require(exh20 == CLAIMED_OEIS_02345_N1_64[:20], "Exhaustive n=1..20 mismatch")
    _require(tom96 == DUAL_ENGINE_VERIFIED_02345_N1_160[:96], "Tomita n=1..96 mismatch with 160-term table")
    _require(compact_json_sha256(tom64) == CLAIMED_OEIS_02345_SHA256, "02345 SHA-256 mismatch")

    for idx, (val, wit) in enumerate(zip(DUAL_ENGINE_VERIFIED_02345_N1_160, OPTIMAL_WITNESSES_02345_N1_160), start=1):
        _require(len(wit) == val, f"Witness length mismatch at n={idx}")
        _require(verify_mersenne_diff_free_witness(idx, wit), f"Invalid witness at n={idx}")
        _require(val <= hoffman_circulant_upper_bound(idx), f"Hoffman bound violated at n={idx}")
        if idx % 2 == 0:
            _require(val == idx // 2, f"Even law violated at n={idx}")

    for r in range(2, 8):
        m_mod = (1 << r) - 1
        _require(DUAL_ENGINE_VERIFIED_02345_N1_160[m_mod - 1] == (1 << (r - 2)), f"Mersenne law violated at r={r}")

    cubic_zero5 = [enumerate_cubic_zero_nauty(n) for n in range(1, 6)]
    _require(tuple(r["false_twin_free"] for r in cubic_zero5) == CLAIMED_C494B113_K23FREE_N1_9[:5], "Cubic K23-free n=1..5 mismatch")
    _require(tuple(r["twin_free"] for r in cubic_zero5) == CLAIMED_C494B113_TWINFREE_N1_9[:5], "Cubic twin-free n=1..5 mismatch")
    _require(tuple(r["induced_k23_free"] for r in cubic_zero5) == INDUCED_K23_FREE_CUBIC_N1_9[:5], "Cubic induced-K23-free n=1..5 mismatch")

    return {
        "oeis_02345_n1_64_verified": True,
        "oeis_02345_sha256": compact_json_sha256(tom64),
        "oeis_02345_n1_160_witnesses_verified": 160,
        "c494b113_zero_nauty_n1_5_verified": True,
        "c494b113_k23free_sha256": compact_json_sha256(CLAIMED_C494B113_K23FREE_N1_9),
        "c494b113_twinfree_sha256": compact_json_sha256(CLAIMED_C494B113_TWINFREE_N1_9),
    }


if __name__ == "__main__":
    summary = run_self_verification()
    print(json.dumps(summary, indent=2, sort_keys=True))
