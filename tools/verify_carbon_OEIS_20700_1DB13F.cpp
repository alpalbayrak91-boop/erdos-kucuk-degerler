// Standalone C++17 Base-10^9 Limb BigUInt Verifier (CARBON COI=0 Referee: faruki985310)
// Verifies OEIS-20700-1DB13F-1 (S_selfpow) and OEIS-20700-1DB13F-2 (D_admissible)
#include <iostream>
#include <vector>
#include <cstdint>
#include <string>
#include <cassert>

struct BigUInt {
    static constexpr uint64_t BASE = 1000000000ULL;
    std::vector<uint32_t> limbs;
    explicit BigUInt(uint64_t v = 0) {
        if (v == 0) limbs.push_back(0);
        else while (v > 0) { limbs.push_back(static_cast<uint32_t>(v % BASE)); v /= BASE; }
    }
    void mul_small(uint32_t m) {
        uint64_t carry = 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t cur = carry + static_cast<uint64_t>(limbs[i]) * m;
            limbs[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        while (carry > 0) { limbs.push_back(static_cast<uint32_t>(carry % BASE)); carry /= BASE; }
    }
    int digits10() const {
        if (limbs.empty() || (limbs.size() == 1 && limbs[0] == 0)) return 1;
        uint32_t top = limbs.back();
        int top_d = 0;
        while (top > 0) { ++top_d; top /= 10; }
        return static_cast<int>(limbs.size() - 1) * 9 + top_d;
    }
    std::string to_string() const {
        if (limbs.empty()) return "0";
        std::string s = std::to_string(limbs.back());
        for (int i = static_cast<int>(limbs.size()) - 2; i >= 0; --i) {
            std::string p = std::to_string(limbs[i]);
            s += std::string(9 - p.size(), '0') + p;
        }
        return s;
    }
};

int main() {
    const std::vector<std::string> expected_s18 = {
        "1", "16", "32", "64", "243", "729", "1024", "4096", "15625", "78125",
        "279936", "5764801", "16777216", "387420489", "1000000000",
        "25937424601", "743008370688", "1792160394037"
    };
    const std::vector<int> expected_d43 = {
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 37, 38, 39, 41,
        43, 45, 47, 48, 50, 52, 54, 56, 57, 59, 61, 63, 64
    };
    std::vector<std::string> s_d13;
    std::vector<int> d_64;
    s_d13.push_back("1");
    d_64.push_back(1);
    int count_500 = 1;
    for (int d = 2; d <= 500; ++d) {
        BigUInt val(1);
        bool ok = false;
        while (true) {
            int dig = val.digits10();
            if (dig > d) break;
            if (dig == d) {
                ok = true;
                if (d <= 13) s_d13.push_back(val.to_string());
            }
            val.mul_small(static_cast<uint32_t>(d));
        }
        if (ok) {
            ++count_500;
            if (d <= 64) d_64.push_back(d);
        }
    }
    assert(s_d13 == expected_s18);
    assert(d_64 == expected_d43);
    assert(count_500 == 230);
    std::cout << "CPP_BIGUINT_VERIFIED_OK s18=18 d64=43 d500=" << count_500 << "\n";
    return 0;
}
