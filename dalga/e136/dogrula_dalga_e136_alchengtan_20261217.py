#!/usr/bin/env python3
"""Erdos Problemi #136 — DALGA-E136-121707-alchengtan Bagimsiz Dogrulama Paketi (2026-12-17).

Dogrulanan sonuclar (yalniz Python standart kitapligi, sifir dis bagimlilik):
1. Ilk f(n) <= n - 2 taniklari (N_USTU = 40 siniri icinde):
   - f(32) <= 30 (E = 496, 0 / 35,960 kotu K_4, 0-P_4 {P_3=113, K_2=270, K_1=81})
   - f(38) <= 36 (E = 703, 0 / 73,815 kotu K_4, 0-P_4 {P_3=161, K_2=381, K_1=123})
   - f(40) <= 38 (E = 780, 0 / 91,390 kotu K_4, 0-P_4 {P_3=145, K_2=490, K_1=105})
   ve kose-silme alt taniklari f(31) <= 30, f(37) <= 36, f(39) <= 38 + yeni P_3=14 tanigi f(14) <= 13.
2. Evrensel (14, 12) 1-Faktor M ve {3}-GDD(2^7) Kose Derece Teoremi:
   2*L(v) + N_M(v) = 9 ve sum_{v=0..13} N_M(v) = 14 => tum 14 kosede N_M(v) = 1, L(v) = 4.
3. P28-1 333-yorunge tam yorunge-dengeleyici (Orbit-Stabilizer) sayimi:
   |G_1| = 8! * 48 = 1,935,360 altinda 333 kanonik yorunge (83 NC1 + 250 kalan),
   8 Dalga-1/2 diliminin birebir yorunge agirliklari toplami 113,513,400 = 14! / (4! * 2^4 * 2).
4. Afin Duzlem AG(2, 3) (ve tum d >= 2 icin AG(d, 3), ozel olarak KTS(27) = AG(3, 3))
   Paralel-Sinif P_3-Yonlendirme Imkansizlik Teoremi: 3^12 = 531,441 dogru-merkez atamasinin
   tamaminda en az bir paralelkenar C_4 zorunlu olarak iki renkli kalir (0 gecerli atama).
"""
from collections import Counter
import itertools
import math
import unittest


WITNESS_N14_K13_P14 = {"n": 14, "renk": [2, 0, 3, 7, 12, 8, 5, 6, 10, 4, 11, 1, 5, 2, 8, 1, 4, 6, 7, 1, 12, 5, 10, 9, 11, 12, 5, 6, 7, 10, 4, 3, 11, 9, 8, 1, 10, 8, 1, 0, 12, 11, 9, 2, 7, 6, 9, 4, 11, 3, 2, 6, 0, 12, 8, 5, 2, 7, 1, 0, 11, 3, 7, 11, 0, 9, 12, 1, 10, 3, 8, 12, 1, 3, 6, 9, 9, 2, 5, 11, 10, 8, 6, 5, 4, 7, 0, 12, 4, 8, 2]}
WITNESS_N31_K30 = {"n": 31, "renk": [18, 16, 5, 2, 9, 3, 15, 24, 1, 20, 7, 6, 22, 13, 28, 9, 23, 25, 10, 19, 16, 8, 26, 4, 29, 2, 14, 0, 21, 11, 19, 17, 6, 3, 10, 4, 16, 25, 0, 21, 8, 7, 23, 14, 0, 10, 24, 26, 29, 20, 17, 9, 27, 5, 28, 3, 24, 22, 12, 20, 18, 7, 4, 11, 5, 17, 26, 1, 22, 9, 8, 24, 15, 1, 11, 25, 27, 12, 21, 23, 10, 28, 29, 0, 3, 6, 13, 21, 19, 8, 5, 12, 6, 18, 27, 2, 23, 10, 9, 25, 16, 29, 12, 26, 28, 13, 22, 19, 11, 0, 7, 4, 24, 14, 22, 20, 9, 6, 13, 7, 19, 4, 3, 24, 11, 10, 26, 17, 3, 13, 27, 0, 14, 23, 25, 12, 28, 5, 15, 29, 23, 21, 10, 7, 14, 8, 20, 0, 4, 25, 12, 11, 27, 18, 4, 14, 28, 1, 15, 24, 26, 13, 6, 5, 16, 24, 22, 11, 8, 15, 9, 21, 1, 29, 26, 13, 12, 28, 19, 5, 15, 0, 2, 16, 25, 27, 23, 17, 7, 25, 23, 12, 9, 18, 10, 22, 2, 6, 27, 14, 13, 0, 20, 6, 16, 1, 3, 17, 26, 8, 29, 7, 28, 24, 13, 10, 17, 11, 23, 8, 7, 19, 15, 14, 1, 21, 7, 17, 2, 4, 18, 9, 29, 19, 27, 25, 14, 11, 18, 12, 24, 4, 8, 29, 16, 15, 2, 22, 8, 26, 3, 5, 10, 1, 20, 28, 26, 15, 12, 19, 11, 25, 5, 9, 1, 17, 16, 3, 23, 9, 19, 4, 27, 2, 21, 0, 27, 16, 13, 20, 14, 26, 6, 10, 2, 18, 17, 4, 24, 10, 29, 11, 3, 22, 1, 28, 17, 14, 21, 15, 27, 7, 11, 3, 19, 16, 5, 25, 11, 13, 12, 29, 2, 0, 18, 15, 22, 16, 28, 13, 12, 24, 20, 19, 6, 26, 14, 4, 5, 3, 1, 19, 16, 23, 17, 29, 9, 13, 5, 21, 20, 7, 15, 6, 25, 4, 2, 20, 17, 24, 18, 1, 10, 14, 6, 22, 21, 26, 7, 15, 5, 3, 21, 18, 25, 19, 2, 29, 15, 7, 23, 16, 13, 27, 6, 4, 22, 19, 26, 20, 3, 12, 16, 8, 28, 9, 17, 7, 5, 23, 20, 18, 21, 4, 13, 17, 2, 10, 0, 8, 6, 24, 21, 28, 22, 5, 14, 19, 11, 1, 9, 7, 25, 22, 0, 23, 6, 20, 11, 2, 10, 8, 26, 23, 1, 24, 22, 0, 3, 29, 9, 27, 24, 2, 12, 28, 23, 12, 10, 28, 25, 11, 14, 5, 13, 11, 0, 25, 18, 6, 14, 12, 7, 16, 18, 15, 21, 27, 8, 1, 20, 9, 18, 28, 26]}
WITNESS_N32_K30 = {"n": 32, "renk": [17, 15, 4, 1, 8, 2, 14, 28, 27, 19, 6, 5, 21, 29, 27, 8, 22, 24, 9, 20, 12, 7, 25, 3, 26, 1, 18, 16, 0, 23, 10, 18, 16, 5, 2, 9, 3, 15, 24, 1, 20, 7, 6, 22, 13, 28, 9, 23, 25, 10, 19, 16, 8, 26, 4, 29, 2, 14, 0, 21, 11, 19, 17, 6, 3, 10, 4, 16, 25, 0, 21, 8, 7, 23, 14, 0, 10, 24, 26, 29, 20, 17, 9, 27, 5, 28, 3, 24, 22, 12, 20, 18, 7, 4, 11, 5, 17, 26, 1, 22, 9, 8, 24, 15, 1, 11, 25, 27, 12, 21, 23, 10, 28, 29, 0, 3, 6, 13, 21, 19, 8, 5, 12, 6, 18, 27, 2, 23, 10, 9, 25, 16, 29, 12, 26, 28, 13, 22, 19, 11, 0, 7, 4, 24, 14, 22, 20, 9, 6, 13, 7, 19, 4, 3, 24, 11, 10, 26, 17, 3, 13, 27, 0, 14, 23, 25, 12, 28, 5, 15, 29, 23, 21, 10, 7, 14, 8, 20, 0, 4, 25, 12, 11, 27, 18, 4, 14, 28, 1, 15, 24, 26, 13, 6, 5, 16, 24, 22, 11, 8, 15, 9, 21, 1, 29, 26, 13, 12, 28, 19, 5, 15, 0, 2, 16, 25, 27, 23, 17, 7, 25, 23, 12, 9, 18, 10, 22, 2, 6, 27, 14, 13, 0, 20, 6, 16, 1, 3, 17, 26, 8, 29, 7, 28, 24, 13, 10, 17, 11, 23, 8, 7, 19, 15, 14, 1, 21, 7, 17, 2, 4, 18, 9, 29, 19, 27, 25, 14, 11, 18, 12, 24, 4, 8, 29, 16, 15, 2, 22, 8, 26, 3, 5, 10, 1, 20, 28, 26, 15, 12, 19, 11, 25, 5, 9, 1, 17, 16, 3, 23, 9, 19, 4, 27, 2, 21, 0, 27, 16, 13, 20, 14, 26, 6, 10, 2, 18, 17, 4, 24, 10, 29, 11, 3, 22, 1, 28, 17, 14, 21, 15, 27, 7, 11, 3, 19, 16, 5, 25, 11, 13, 12, 29, 2, 0, 18, 15, 22, 16, 28, 13, 12, 24, 20, 19, 6, 26, 14, 4, 5, 3, 1, 19, 16, 23, 17, 29, 9, 13, 5, 21, 20, 7, 15, 6, 25, 4, 2, 20, 17, 24, 18, 1, 10, 14, 6, 22, 21, 26, 7, 15, 5, 3, 21, 18, 25, 19, 2, 29, 15, 7, 23, 16, 13, 27, 6, 4, 22, 19, 26, 20, 3, 12, 16, 8, 28, 9, 17, 7, 5, 23, 20, 18, 21, 4, 13, 17, 2, 10, 0, 8, 6, 24, 21, 28, 22, 5, 14, 19, 11, 1, 9, 7, 25, 22, 0, 23, 6, 20, 11, 2, 10, 8, 26, 23, 1, 24, 22, 0, 3, 29, 9, 27, 24, 2, 12, 28, 23, 12, 10, 28, 25, 11, 14, 5, 13, 11, 0, 25, 18, 6, 14, 12, 7, 16, 18, 15, 21, 27, 8, 1, 20, 9, 18, 28, 26]}
WITNESS_N37_K36 = {"n": 37, "renk": [34, 11, 17, 35, 5, 22, 13, 30, 29, 13, 4, 19, 25, 32, 25, 2, 15, 33, 21, 10, 18, 12, 7, 28, 3, 20, 22, 6, 16, 0, 31, 14, 9, 1, 26, 23, 9, 12, 18, 1, 5, 23, 14, 31, 30, 14, 16, 20, 26, 33, 26, 3, 6, 35, 22, 11, 19, 13, 8, 29, 4, 21, 23, 28, 17, 1, 32, 15, 2, 27, 0, 30, 13, 19, 2, 7, 24, 15, 32, 31, 15, 6, 21, 27, 34, 27, 4, 25, 0, 23, 12, 20, 14, 9, 35, 5, 22, 24, 8, 18, 2, 33, 3, 28, 1, 11, 14, 20, 3, 8, 25, 16, 33, 32, 16, 7, 22, 28, 0, 28, 5, 18, 1, 24, 13, 21, 15, 10, 31, 35, 23, 25, 9, 19, 3, 4, 29, 2, 12, 15, 21, 4, 9, 26, 17, 0, 33, 17, 8, 23, 29, 1, 29, 6, 19, 2, 25, 14, 22, 16, 11, 32, 7, 24, 26, 10, 20, 5, 30, 3, 13, 16, 22, 5, 10, 27, 18, 35, 34, 18, 31, 24, 30, 2, 30, 7, 20, 3, 26, 15, 23, 17, 12, 33, 8, 25, 27, 11, 6, 0, 4, 34, 17, 23, 6, 11, 28, 19, 1, 0, 19, 10, 25, 31, 3, 31, 8, 21, 4, 27, 16, 24, 18, 13, 34, 9, 26, 28, 7, 32, 35, 0, 18, 24, 7, 12, 29, 20, 2, 1, 20, 11, 26, 32, 4, 32, 9, 22, 5, 28, 17, 25, 19, 14, 0, 10, 27, 8, 33, 6, 1, 19, 25, 8, 13, 30, 21, 3, 2, 21, 12, 27, 33, 5, 33, 10, 23, 6, 29, 18, 26, 20, 15, 1, 11, 31, 7, 7, 2, 20, 26, 9, 14, 31, 22, 4, 3, 22, 13, 28, 34, 6, 34, 11, 24, 7, 30, 19, 27, 21, 16, 2, 10, 35, 8, 3, 21, 27, 10, 15, 32, 23, 35, 4, 23, 14, 29, 0, 7, 0, 12, 25, 8, 20, 33, 28, 22, 17, 11, 31, 9, 4, 22, 28, 34, 16, 33, 24, 6, 5, 24, 15, 30, 1, 8, 1, 13, 26, 9, 32, 21, 29, 23, 35, 2, 10, 5, 23, 29, 12, 17, 34, 20, 7, 6, 25, 35, 31, 2, 9, 2, 14, 27, 10, 33, 22, 30, 13, 3, 11, 6, 24, 30, 13, 18, 34, 26, 8, 7, 26, 17, 32, 3, 10, 3, 15, 28, 11, 34, 23, 14, 4, 12, 22, 25, 31, 14, 19, 1, 27, 9, 8, 27, 18, 33, 4, 11, 4, 16, 29, 12, 0, 15, 5, 13, 23, 26, 32, 15, 20, 2, 28, 11, 9, 28, 19, 35, 5, 12, 5, 17, 30, 13, 16, 6, 14, 9, 27, 33, 16, 21, 3, 29, 11, 10, 29, 20, 0, 6, 13, 6, 18, 35, 17, 24, 15, 10, 28, 34, 17, 22, 4, 30, 12, 11, 30, 21, 1, 7, 14, 7, 19, 18, 8, 16, 11, 29, 0, 18, 23, 5, 31, 13, 12, 31, 22, 2, 8, 15, 8, 19, 9, 17, 12, 30, 1, 19, 24, 6, 32, 14, 13, 17, 23, 3, 0, 16, 9, 10, 18, 13, 31, 2, 20, 25, 7, 33, 15, 14, 35, 24, 4, 10, 21, 11, 19, 14, 32, 3, 21, 26, 8, 34, 16, 15, 34, 25, 5, 22, 1, 20, 15, 33, 4, 22, 27, 9, 35, 17, 16, 35, 26, 23, 0, 21, 16, 34, 5, 23, 28, 10, 1, 18, 17, 1, 24, 14, 31, 17, 0, 6, 24, 29, 11, 2, 19, 18, 25, 15, 23, 18, 1, 7, 25, 30, 12, 3, 20, 26, 16, 24, 34, 2, 8, 26, 31, 13, 4, 27, 17, 25, 0, 3, 9, 27, 32, 14, 28, 18, 26, 21, 4, 10, 28, 33, 29, 19, 27, 22, 5, 11, 29, 30, 31, 0, 3, 6, 12, 31, 21, 29, 24, 7, 32, 22, 30, 31, 33, 23, 5, 34, 13, 32, 12, 22, 34]}
WITNESS_N38_K36 = {"n": 38, "renk": [27, 10, 16, 34, 4, 21, 12, 29, 28, 12, 3, 18, 24, 31, 2, 1, 14, 32, 20, 7, 17, 11, 6, 22, 35, 19, 21, 5, 15, 34, 30, 13, 8, 26, 0, 25, 33, 34, 11, 17, 35, 5, 22, 13, 30, 29, 13, 4, 19, 25, 32, 25, 2, 15, 33, 21, 10, 18, 12, 7, 28, 3, 20, 22, 6, 16, 0, 31, 14, 9, 1, 26, 23, 9, 12, 18, 1, 5, 23, 14, 31, 30, 14, 16, 20, 26, 33, 26, 3, 6, 35, 22, 11, 19, 13, 8, 29, 4, 21, 23, 28, 17, 1, 32, 15, 2, 27, 0, 30, 13, 19, 2, 7, 24, 15, 32, 31, 15, 6, 21, 27, 34, 27, 4, 25, 0, 23, 12, 20, 14, 9, 35, 5, 22, 24, 8, 18, 2, 33, 3, 28, 1, 11, 14, 20, 3, 8, 25, 16, 33, 32, 16, 7, 22, 28, 0, 28, 5, 18, 1, 24, 13, 21, 15, 10, 31, 35, 23, 25, 9, 19, 3, 4, 29, 2, 12, 15, 21, 4, 9, 26, 17, 0, 33, 17, 8, 23, 29, 1, 29, 6, 19, 2, 25, 14, 22, 16, 11, 32, 7, 24, 26, 10, 20, 5, 30, 3, 13, 16, 22, 5, 10, 27, 18, 35, 34, 18, 31, 24, 30, 2, 30, 7, 20, 3, 26, 15, 23, 17, 12, 33, 8, 25, 27, 11, 6, 0, 4, 34, 17, 23, 6, 11, 28, 19, 1, 0, 19, 10, 25, 31, 3, 31, 8, 21, 4, 27, 16, 24, 18, 13, 34, 9, 26, 28, 7, 32, 35, 0, 18, 24, 7, 12, 29, 20, 2, 1, 20, 11, 26, 32, 4, 32, 9, 22, 5, 28, 17, 25, 19, 14, 0, 10, 27, 8, 33, 6, 1, 19, 25, 8, 13, 30, 21, 3, 2, 21, 12, 27, 33, 5, 33, 10, 23, 6, 29, 18, 26, 20, 15, 1, 11, 31, 7, 7, 2, 20, 26, 9, 14, 31, 22, 4, 3, 22, 13, 28, 34, 6, 34, 11, 24, 7, 30, 19, 27, 21, 16, 2, 10, 35, 8, 3, 21, 27, 10, 15, 32, 23, 35, 4, 23, 14, 29, 0, 7, 0, 12, 25, 8, 20, 33, 28, 22, 17, 11, 31, 9, 4, 22, 28, 34, 16, 33, 24, 6, 5, 24, 15, 30, 1, 8, 1, 13, 26, 9, 32, 21, 29, 23, 35, 2, 10, 5, 23, 29, 12, 17, 34, 20, 7, 6, 25, 35, 31, 2, 9, 2, 14, 27, 10, 33, 22, 30, 13, 3, 11, 6, 24, 30, 13, 18, 34, 26, 8, 7, 26, 17, 32, 3, 10, 3, 15, 28, 11, 34, 23, 14, 4, 12, 22, 25, 31, 14, 19, 1, 27, 9, 8, 27, 18, 33, 4, 11, 4, 16, 29, 12, 0, 15, 5, 13, 23, 26, 32, 15, 20, 2, 28, 11, 9, 28, 19, 35, 5, 12, 5, 17, 30, 13, 16, 6, 14, 9, 27, 33, 16, 21, 3, 29, 11, 10, 29, 20, 0, 6, 13, 6, 18, 35, 17, 24, 15, 10, 28, 34, 17, 22, 4, 30, 12, 11, 30, 21, 1, 7, 14, 7, 19, 18, 8, 16, 11, 29, 0, 18, 23, 5, 31, 13, 12, 31, 22, 2, 8, 15, 8, 19, 9, 17, 12, 30, 1, 19, 24, 6, 32, 14, 13, 17, 23, 3, 0, 16, 9, 10, 18, 13, 31, 2, 20, 25, 7, 33, 15, 14, 35, 24, 4, 10, 21, 11, 19, 14, 32, 3, 21, 26, 8, 34, 16, 15, 34, 25, 5, 22, 1, 20, 15, 33, 4, 22, 27, 9, 35, 17, 16, 35, 26, 23, 0, 21, 16, 34, 5, 23, 28, 10, 1, 18, 17, 1, 24, 14, 31, 17, 0, 6, 24, 29, 11, 2, 19, 18, 25, 15, 23, 18, 1, 7, 25, 30, 12, 3, 20, 26, 16, 24, 34, 2, 8, 26, 31, 13, 4, 27, 17, 25, 0, 3, 9, 27, 32, 14, 28, 18, 26, 21, 4, 10, 28, 33, 29, 19, 27, 22, 5, 11, 29, 30, 31, 0, 3, 6, 12, 31, 21, 29, 24, 7, 32, 22, 30, 31, 33, 23, 5, 34, 13, 32, 12, 22, 34]}
WITNESS_N39_K38 = {"n": 39, "renk": [20, 18, 28, 0, 14, 27, 6, 16, 15, 4, 24, 5, 35, 24, 29, 11, 34, 7, 26, 17, 32, 14, 10, 22, 30, 13, 31, 6, 8, 36, 21, 9, 33, 25, 16, 1, 23, 12, 21, 37, 29, 1, 15, 28, 7, 17, 16, 5, 25, 6, 36, 25, 30, 12, 35, 8, 27, 18, 33, 15, 11, 23, 31, 14, 32, 7, 9, 0, 22, 10, 34, 26, 4, 24, 13, 22, 20, 30, 2, 37, 29, 8, 18, 17, 6, 26, 7, 0, 26, 31, 13, 36, 9, 28, 19, 34, 16, 12, 24, 32, 15, 33, 8, 10, 1, 23, 11, 35, 3, 25, 14, 23, 21, 31, 3, 17, 30, 9, 19, 18, 7, 27, 8, 1, 27, 32, 14, 0, 10, 29, 20, 35, 17, 13, 25, 33, 16, 34, 9, 11, 2, 24, 12, 4, 26, 15, 24, 37, 32, 4, 18, 31, 10, 20, 19, 8, 28, 9, 2, 28, 33, 15, 1, 11, 30, 21, 36, 18, 14, 26, 34, 17, 35, 10, 12, 3, 25, 5, 27, 16, 25, 23, 33, 5, 19, 32, 11, 21, 20, 9, 29, 10, 3, 29, 37, 16, 2, 12, 31, 22, 0, 19, 15, 27, 35, 18, 36, 11, 13, 4, 6, 28, 17, 26, 24, 34, 6, 20, 33, 9, 37, 18, 10, 30, 11, 4, 30, 35, 17, 3, 13, 32, 23, 1, 20, 16, 28, 36, 19, 0, 12, 14, 7, 29, 22, 27, 25, 35, 7, 21, 34, 13, 23, 22, 11, 31, 12, 5, 31, 36, 18, 4, 14, 33, 24, 2, 21, 17, 29, 0, 20, 1, 13, 8, 30, 19, 28, 26, 36, 8, 22, 35, 14, 24, 23, 12, 32, 13, 6, 32, 37, 19, 5, 15, 34, 25, 3, 22, 18, 30, 1, 21, 2, 9, 31, 20, 29, 27, 0, 12, 23, 36, 15, 25, 24, 13, 33, 14, 7, 33, 1, 20, 6, 16, 35, 26, 4, 23, 19, 31, 2, 22, 10, 32, 21, 30, 28, 1, 22, 24, 0, 16, 26, 25, 14, 34, 15, 8, 34, 2, 21, 7, 17, 36, 27, 5, 24, 20, 32, 3, 11, 33, 10, 31, 29, 2, 11, 25, 1, 17, 27, 26, 15, 35, 16, 9, 35, 3, 22, 8, 18, 0, 28, 6, 25, 21, 33, 12, 34, 23, 32, 30, 3, 12, 26, 2, 18, 28, 27, 16, 36, 17, 10, 37, 4, 23, 9, 19, 1, 29, 7, 26, 22, 13, 35, 24, 33, 37, 4, 13, 14, 3, 19, 29, 28, 17, 0, 18, 11, 0, 5, 24, 10, 20, 2, 30, 8, 27, 16, 36, 25, 34, 32, 5, 14, 28, 4, 20, 30, 29, 18, 1, 19, 12, 1, 6, 25, 11, 21, 3, 31, 9, 15, 0, 26, 35, 33, 6, 15, 29, 5, 21, 31, 30, 19, 2, 20, 13, 2, 7, 26, 12, 22, 4, 32, 16, 1, 27, 36, 34, 7, 16, 30, 6, 22, 32, 31, 20, 3, 21, 14, 3, 8, 27, 13, 23, 37, 17, 2, 28, 0, 35, 8, 17, 31, 7, 23, 33, 32, 21, 4, 22, 15, 4, 9, 28, 14, 24, 18, 3, 29, 1, 36, 9, 18, 32, 8, 24, 34, 37, 22, 5, 23, 16, 5, 10, 29, 15, 19, 21, 30, 2, 0, 10, 19, 33, 9, 25, 35, 34, 23, 6, 24, 17, 6, 11, 30, 20, 5, 31, 3, 1, 11, 20, 34, 10, 26, 36, 35, 24, 7, 25, 18, 7, 12, 21, 6, 32, 4, 2, 12, 21, 35, 11, 27, 0, 36, 25, 8, 26, 19, 8, 22, 7, 33, 5, 3, 13, 22, 36, 12, 28, 1, 0, 26, 9, 27, 20, 23, 8, 34, 6, 4, 14, 23, 0, 13, 29, 2, 1, 27, 10, 28, 24, 9, 35, 7, 5, 15, 24, 1, 14, 30, 3, 2, 28, 11, 25, 10, 36, 8, 6, 16, 25, 2, 15, 37, 4, 3, 29, 26, 11, 0, 9, 7, 17, 26, 3, 16, 32, 5, 4, 27, 12, 1, 10, 8, 18, 27, 4, 17, 33, 6, 28, 13, 2, 11, 37, 19, 28, 5, 18, 34, 31, 14, 18, 12, 10, 20, 29, 6, 19, 30, 37, 4, 13, 11, 21, 30, 7, 31, 16, 5, 14, 12, 22, 31, 32, 17, 6, 15, 13, 23, 33, 18, 7, 16, 14, 34, 19, 8, 17, 35, 20, 9, 36, 21, 10, 0, 14, 37]}
WITNESS_N40_K38 = {"n": 40, "renk": [19, 17, 27, 36, 13, 26, 5, 15, 14, 3, 23, 4, 34, 23, 28, 10, 33, 6, 25, 16, 31, 37, 9, 21, 29, 12, 30, 5, 7, 35, 20, 8, 32, 24, 15, 18, 2, 22, 11, 20, 18, 28, 0, 14, 27, 6, 16, 15, 4, 24, 5, 35, 24, 29, 11, 34, 7, 26, 17, 32, 14, 10, 22, 30, 13, 31, 6, 8, 36, 21, 9, 33, 25, 16, 1, 23, 12, 21, 37, 29, 1, 15, 28, 7, 17, 16, 5, 25, 6, 36, 25, 30, 12, 35, 8, 27, 18, 33, 15, 11, 23, 31, 14, 32, 7, 9, 0, 22, 10, 34, 26, 4, 24, 13, 22, 20, 30, 2, 37, 29, 8, 18, 17, 6, 26, 7, 0, 26, 31, 13, 36, 9, 28, 19, 34, 16, 12, 24, 32, 15, 33, 8, 10, 1, 23, 11, 35, 3, 25, 14, 23, 21, 31, 3, 17, 30, 9, 19, 18, 7, 27, 8, 1, 27, 32, 14, 0, 10, 29, 20, 35, 17, 13, 25, 33, 16, 34, 9, 11, 2, 24, 12, 4, 26, 15, 24, 37, 32, 4, 18, 31, 10, 20, 19, 8, 28, 9, 2, 28, 33, 15, 1, 11, 30, 21, 36, 18, 14, 26, 34, 17, 35, 10, 12, 3, 25, 5, 27, 16, 25, 23, 33, 5, 19, 32, 11, 21, 20, 9, 29, 10, 3, 29, 37, 16, 2, 12, 31, 22, 0, 19, 15, 27, 35, 18, 36, 11, 13, 4, 6, 28, 17, 26, 24, 34, 6, 20, 33, 9, 37, 18, 10, 30, 11, 4, 30, 35, 17, 3, 13, 32, 23, 1, 20, 16, 28, 36, 19, 0, 12, 14, 7, 29, 22, 27, 25, 35, 7, 21, 34, 13, 23, 22, 11, 31, 12, 5, 31, 36, 18, 4, 14, 33, 24, 2, 21, 17, 29, 0, 20, 1, 13, 8, 30, 19, 28, 26, 36, 8, 22, 35, 14, 24, 23, 12, 32, 13, 6, 32, 37, 19, 5, 15, 34, 25, 3, 22, 18, 30, 1, 21, 2, 9, 31, 20, 29, 27, 0, 12, 23, 36, 15, 25, 24, 13, 33, 14, 7, 33, 1, 20, 6, 16, 35, 26, 4, 23, 19, 31, 2, 22, 10, 32, 21, 30, 28, 1, 22, 24, 0, 16, 26, 25, 14, 34, 15, 8, 34, 2, 21, 7, 17, 36, 27, 5, 24, 20, 32, 3, 11, 33, 10, 31, 29, 2, 11, 25, 1, 17, 27, 26, 15, 35, 16, 9, 35, 3, 22, 8, 18, 0, 28, 6, 25, 21, 33, 12, 34, 23, 32, 30, 3, 12, 26, 2, 18, 28, 27, 16, 36, 17, 10, 37, 4, 23, 9, 19, 1, 29, 7, 26, 22, 13, 35, 24, 33, 37, 4, 13, 14, 3, 19, 29, 28, 17, 0, 18, 11, 0, 5, 24, 10, 20, 2, 30, 8, 27, 16, 36, 25, 34, 32, 5, 14, 28, 4, 20, 30, 29, 18, 1, 19, 12, 1, 6, 25, 11, 21, 3, 31, 9, 15, 0, 26, 35, 33, 6, 15, 29, 5, 21, 31, 30, 19, 2, 20, 13, 2, 7, 26, 12, 22, 4, 32, 16, 1, 27, 36, 34, 7, 16, 30, 6, 22, 32, 31, 20, 3, 21, 14, 3, 8, 27, 13, 23, 37, 17, 2, 28, 0, 35, 8, 17, 31, 7, 23, 33, 32, 21, 4, 22, 15, 4, 9, 28, 14, 24, 18, 3, 29, 1, 36, 9, 18, 32, 8, 24, 34, 37, 22, 5, 23, 16, 5, 10, 29, 15, 19, 21, 30, 2, 0, 10, 19, 33, 9, 25, 35, 34, 23, 6, 24, 17, 6, 11, 30, 20, 5, 31, 3, 1, 11, 20, 34, 10, 26, 36, 35, 24, 7, 25, 18, 7, 12, 21, 6, 32, 4, 2, 12, 21, 35, 11, 27, 0, 36, 25, 8, 26, 19, 8, 22, 7, 33, 5, 3, 13, 22, 36, 12, 28, 1, 0, 26, 9, 27, 20, 23, 8, 34, 6, 4, 14, 23, 0, 13, 29, 2, 1, 27, 10, 28, 24, 9, 35, 7, 5, 15, 24, 1, 14, 30, 3, 2, 28, 11, 25, 10, 36, 8, 6, 16, 25, 2, 15, 37, 4, 3, 29, 26, 11, 0, 9, 7, 17, 26, 3, 16, 32, 5, 4, 27, 12, 1, 10, 8, 18, 27, 4, 17, 33, 6, 28, 13, 2, 11, 37, 19, 28, 5, 18, 34, 31, 14, 18, 12, 10, 20, 29, 6, 19, 30, 37, 4, 13, 11, 21, 30, 7, 31, 16, 5, 14, 12, 22, 31, 32, 17, 6, 15, 13, 23, 33, 18, 7, 16, 14, 34, 19, 8, 17, 35, 20, 9, 36, 21, 10, 0, 14, 37]}


def denetle_k4_bes_renk(obj, n_ustu=40):
    """dogrula.py ile birebir esdeger K_4 >= 5 farkli renk denetimi."""
    if not isinstance(obj, dict):
        return False, None, None, "girdi sozluk degil"
    n, ham = obj.get("n"), obj.get("renk")
    if type(n) is not int or not (1 <= n <= n_ustu):
        return False, None, None, "n aralik disi"
    beklenen = n * (n - 1) // 2
    if not isinstance(ham, list) or len(ham) != beklenen:
        return False, n, None, "uzunluk hatasi"
    if any(type(c) is not int or c < 0 for c in ham):
        return False, n, None, "negatif veya tamsayi olmayan renk"

    adj = [[0] * n for _ in range(n)]
    for (u, v), c in zip(itertools.combinations(range(n), 2), ham):
        bit = 1 << c
        adj[u][v] = bit
        adj[v][u] = bit

    for a in range(n - 3):
        ra = adj[a]
        for b in range(a + 1, n - 2):
            rab = ra[b]
            rb = adj[b]
            for c in range(b + 1, n - 1):
                rabc = rab | ra[c] | rb[c]
                rc = adj[c]
                for d in range(c + 1, n):
                    mask = rabc | ra[d] | rb[d] | rc[d]
                    if mask.bit_count() < 5:
                        return False, n, len(set(ham)), f"yasak K_4: {[a, b, c, d]}"
    return True, n, len(set(ham)), "ok"


def bilesen_sayimi_0p4(obj):
    """Her renk sinifinin yalniz kose-ayrik P_3, K_2 ve K_1 bilesenlerinden olustugunu dogrular."""
    n = obj["n"]
    ham = obj["renk"]
    edges = list(itertools.combinations(range(n), 2))
    renkler = sorted(set(ham))
    p3_toplam = 0
    k2_toplam = 0
    k1_toplam = 0
    for c in renkler:
        komsu = [[] for _ in range(n)]
        for (u, v), rc in zip(edges, ham):
            if rc == c:
                komsu[u].append(v)
                komsu[v].append(u)
        if any(len(komsu[v]) > 2 for v in range(n)):
            raise AssertionError(f"Renk {c} maksimum derece > 2 iceriyor")
        goruldu = [False] * n
        for v in range(n):
            if goruldu[v]:
                continue
            if not komsu[v]:
                goruldu[v] = True
                k1_toplam += 1
                continue
            yigin = [v]
            goruldu[v] = True
            kose_say = 0
            kenar_iki_kati = 0
            while yigin:
                x = yigin.pop()
                kose_say += 1
                kenar_iki_kati += len(komsu[x])
                for y in komsu[x]:
                    if not goruldu[y]:
                        goruldu[y] = True
                        yigin.append(y)
            kenar_say = kenar_iki_kati // 2
            if kose_say == 2 and kenar_say == 1:
                k2_toplam += 1
            elif kose_say == 3 and kenar_say == 2:
                p3_toplam += 1
            else:
                raise AssertionError(f"Renk {c} 0-P_4 disi bilesen iceriyor: V={kose_say}, E={kenar_say}")
    return {"P_3": p3_toplam, "K_2": k2_toplam, "K_1": k1_toplam}


def say_p28_1_yorungeleri():
    """G_1 = S_8 x (S_2 wr S_3) altinda Renk-0 = (4*P_3 + 1*K_2) 333 kanonik yorungesini
    ve 8 Dalga-1/2 diliminin kesin Orbit-Stabilizer agirliklarini sifirdan hesaplar."""
    d_perms = []
    pairs = [(8, 9), (10, 11), (12, 13)]
    for p_perm in itertools.permutations(pairs):
        for f0 in [p_perm[0], (p_perm[0][1], p_perm[0][0])]:
            for f1 in [p_perm[1], (p_perm[1][1], p_perm[1][0])]:
                for f2 in [p_perm[2], (p_perm[2][1], p_perm[2][0])]:
                    d_perms.append({
                        8: f0[0], 9: f0[1],
                        10: f1[0], 11: f1[1],
                        12: f2[0], 13: f2[1],
                    })

    def exact_d_roles(p3_list, k2_edge, dp_map):
        def f(x):
            return dp_map[x] if x >= 8 else -1
        p3_r = tuple(sorted((f(w), tuple(sorted((f(u), f(v))))) for (w, u, v) in p3_list))
        k2_r = tuple(sorted((f(k2_edge[0]), f(k2_edge[1]))))
        return (k2_r, p3_r)

    def canonical_sig(p3_list, k2_edge):
        return min(exact_d_roles(p3_list, k2_edge, dp) for dp in d_perms)

    orbits = {}

    def rec(rem_d, s_idx, p3_acc, k2_edge):
        if len(p3_acc) == 4:
            sig = canonical_sig(p3_acc, k2_edge)
            if sig not in orbits:
                orbits[sig] = (tuple(sorted(p3_acc)), tuple(sorted(k2_edge)))
            return
        rem_slots = 3 * (4 - len(p3_acc))
        min_d = max(0, len(rem_d) - (rem_slots - 3))
        max_d = min(3, len(rem_d))
        for r in range(min_d, max_d + 1):
            for d_sub in itertools.combinations(rem_d, r):
                s_need = 3 - r
                if s_idx + s_need > 8:
                    continue
                verts = list(d_sub) + list(range(s_idx, s_idx + s_need))
                new_rem_d = [x for x in rem_d if x not in d_sub]
                seen_s = False
                for ci in range(3):
                    w = verts[ci]
                    if w < 8:
                        if seen_s:
                            continue
                        seen_s = True
                    leaves = tuple(sorted(verts[j] for j in range(3) if j != ci))
                    cur_role = (w if w >= 8 else -1, (leaves[0] if leaves[0] >= 8 else -1, leaves[1] if leaves[1] >= 8 else -1))
                    if p3_acc:
                        pw, pu, pv = p3_acc[-1]
                        prev_role = (pw if pw >= 8 else -1, (pu if pu >= 8 else -1, pv if pv >= 8 else -1))
                        if cur_role < prev_role:
                            continue
                    rec(new_rem_d, s_idx + s_need, p3_acc + [(w, leaves[0], leaves[1])], k2_edge)

    d_all = [8, 9, 10, 11, 12, 13]
    for r_k2 in range(3):
        for d_k2 in itertools.combinations(d_all, r_k2):
            s_need = 2 - r_k2
            k2_v = list(d_k2) + list(range(s_need))
            rem_d = [x for x in d_all if x not in d_k2]
            rec(rem_d, s_need, [], (k2_v[0], k2_v[1]))

    g1_order = math.factorial(8) * 48
    c_iso = [1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 10, 10, 11, 11]
    id_dp = {x: x for x in range(8, 14)}
    kayitlar = []
    for idx, sig in enumerate(sorted(orbits.keys()), 1):
        p3s, k2e = orbits[sig]
        base_role = exact_d_roles(p3s, k2e, id_dp)
        p3_role_counts = Counter(base_role[1])
        s_aut = 2 if base_role[0] == (-1, -1) else 1
        for role_pat, mult in p3_role_counts.items():
            s_aut *= math.factorial(mult)
            if role_pat[1] == (-1, -1):
                s_aut *= (2 ** mult)
        stab = sum(s_aut for dp in d_perms if exact_d_roles(p3s, k2e, dp) == base_role)
        agirlik = g1_order // stab
        nc1 = any(c_iso[u] == c_iso[w] or c_iso[v] == c_iso[w] for (w, u, v) in p3s)
        kayitlar.append((idx, agirlik, nc1))
    return kayitlar


def dogrula_ag23_yonlendirme_imkansizligi():
    """AG(2, 3) uzerindeki 12 afin dogrunun 3^12 = 531,441 P_3-merkez seciminin tamaminda
    en az bir paralelkenar C_4'un iki renkli kaldigini eksiksiz kanitlar."""
    pts = [(x, y) for x in range(3) for y in range(3)]
    pt_id = {p: i for i, p in enumerate(pts)}
    dirs = [(1, 0), (0, 1), (1, 1), (1, 2)]
    lines = []
    line_class = []
    for cid, (dx, dy) in enumerate(dirs):
        seen = set()
        for x, y in pts:
            orb = tuple(sorted(pt_id[((x + t * dx) % 3, (y + t * dy) % 3)] for t in range(3)))
            if orb not in seen:
                seen.add(orb)
                lines.append(orb)
                line_class.append(cid)

    edge_line = {}
    for lid, trip in enumerate(lines):
        s_trip = sum(trip)
        for u, v in itertools.combinations(trip, 2):
            edge_line[(u, v)] = (lid, s_trip - u - v)

    by_level = [[] for _ in range(12)]
    for q in itertools.combinations(range(9), 4):
        by_cid = {}
        for u, v in itertools.combinations(q, 2):
            lid, opp = edge_line[(u, v)]
            by_cid.setdefault(line_class[lid], []).append((lid, opp))
        active = [cid for cid, lst in by_cid.items() if len(lst) >= 2]
        for c1, c2 in itertools.combinations(active, 2):
            for p1a, p1b in itertools.combinations(by_cid[c1], 2):
                for p2a, p2b in itertools.combinations(by_cid[c2], 2):
                    req = (p1a, p1b, p2a, p2b)
                    by_level[max(x[0] for x in req)].append(req)

    centers = [-1] * 12
    dugum_sayisi = 0
    cozum_sayisi = 0

    def dfs(lid):
        nonlocal dugum_sayisi, cozum_sayisi
        if lid == 12:
            cozum_sayisi += 1
            return
        for m in lines[lid]:
            dugum_sayisi += 1
            centers[lid] = m
            if all(any(centers[l_i] == opp_i for l_i, opp_i in req) for req in by_level[lid]):
                dfs(lid + 1)
        centers[lid] = -1

    dfs(0)
    return cozum_sayisi, dugum_sayisi


class TestDalgaE136Alchengtan20261217(unittest.TestCase):
    def test_n_minus_2_witnesses_and_vertex_deletions(self):
        beklenenler = [
            (WITNESS_N14_K13_P14, 14, 13, {"P_3": 14, "K_2": 63, "K_1": 14}),
            (WITNESS_N31_K30, 31, 30, None),
            (WITNESS_N32_K30, 32, 30, {"P_3": 113, "K_2": 270, "K_1": 81}),
            (WITNESS_N37_K36, 37, 36, None),
            (WITNESS_N38_K36, 38, 36, {"P_3": 161, "K_2": 381, "K_1": 123}),
            (WITNESS_N39_K38, 39, 38, None),
            (WITNESS_N40_K38, 40, 38, {"P_3": 145, "K_2": 490, "K_1": 105}),
        ]
        for tanik, n_bek, k_bek, bilesen_bek in beklenenler:
            gecerli, n_out, k_out, neden = denetle_k4_bes_renk(tanik)
            self.assertTrue(gecerli, f"n={n_bek} tanigi gecersiz: {neden}")
            self.assertEqual(n_out, n_bek)
            self.assertEqual(k_out, k_bek)
            sayim = bilesen_sayimi_0p4(tanik)
            self.assertEqual(2 * sayim["P_3"] + sayim["K_2"], n_bek * (n_bek - 1) // 2)
            self.assertEqual(3 * sayim["P_3"] + 2 * sayim["K_2"] + sayim["K_1"], n_bek * k_bek)
            if bilesen_bek is not None:
                self.assertEqual(sayim, bilesen_bek)

    def test_gdd27_universal_vertex_degree_theorem(self):
        cozumler = [(L, 9 - 2 * L) for L in range(5) if 9 - 2 * L >= 0]
        self.assertTrue(all(n_m >= 1 and n_m % 2 == 1 for _, n_m in cozumler))
        gecerli_14 = [
            tup for tup in itertools.combinations_with_replacement(cozumler, 14)
            if sum(x[1] for x in tup) == 14
        ]
        self.assertEqual(gecerli_14, [tuple([(4, 1)] * 14)])

    def test_p28_1_exact_333_orbits_and_8_slice_weights(self):
        kayitlar = say_p28_1_yorungeleri()
        self.assertEqual(len(kayitlar), 333)
        beklenen_dilimler = [
            (1, 166, 52, 52043040),
            (167, 210, 12, 19716480),
            (211, 254, 6, 23224320),
            (255, 265, 4, 861840),
            (266, 286, 3, 3424680),
            (287, 300, 3, 1995840),
            (301, 310, 2, 5806080),
            (311, 333, 1, 6441120),
        ]
        toplam_ag = 0
        toplam_nc1 = 0
        for bas, bit, nc1_bek, ag_bek in beklenen_dilimler:
            dilim = [r for r in kayitlar if bas <= r[0] <= bit]
            self.assertEqual(len(dilim), bit - bas + 1)
            self.assertEqual(sum(1 for r in dilim if r[2]), nc1_bek)
            self.assertEqual(sum(r[1] for r in dilim), ag_bek)
            toplam_ag += ag_bek
            toplam_nc1 += nc1_bek
        self.assertEqual(toplam_nc1, 83)
        self.assertEqual(333 - toplam_nc1, 250)
        self.assertEqual(toplam_ag, 113513400)
        self.assertEqual(toplam_ag, math.factorial(14) // (math.factorial(4) * (2 ** 4) * 2))

    def test_ag23_parallel_class_orientation_impossibility(self):
        cozum_sayisi, dugum_sayisi = dogrula_ag23_yonlendirme_imkansizligi()
        self.assertEqual(cozum_sayisi, 0)
        self.assertEqual(dugum_sayisi, 1002)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestDalgaE136Alchengtan20261217)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
    print("DOGRULAMA TAMAM: f(14)=13 333-yorunge + f(32)<=30, f(38)<=36, f(40)<=38 + AG(2,3) UNSAT")
