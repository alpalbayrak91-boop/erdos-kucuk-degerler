#!/bin/sh
# Builds Davies's programs (Apache-2.0, revision b33dcd2; ten_points24/borders24 differ from the originals only
# in the bound on the number of blocks).  Needs a C++20 compiler and nauty (libnauty-dev).
set -e
cd "$(dirname "$0")"; mkdir -p bin
T=third_party_davies
c++ -std=c++20 -O3 -march=native $T/z17x18-k33/fives.cpp -o bin/fives -lnauty
c++ -std=c++20 -O3 -march=native $T/z18-k33/ten_points24.cpp -o bin/ten_points24 -lnauty
c++ -std=c++20 -O3 -march=native $T/z16x18-k33/borders.cpp -o bin/borders
c++ -std=c++20 -O3 -march=native $T/z16x18-k33/borders24.cpp -o bin/borders24
