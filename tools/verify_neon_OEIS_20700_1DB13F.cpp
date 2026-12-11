#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

// Clean-room C++20 exact arbitrary-precision unsigned integer (base 10^9)
// COI=0 NEON Blind Referee for OEIS-20700-1DB13F-1 & OEIS-20700-1DB13F-2
struct BigUInt {
    static constexpr uint32_t BASE = 1000000000U;
    std::vector<uint32_t> limbs;

    BigUInt(uint64_t v = 0) {
        if (v == 0) return;
        while (v > 0) {
            limbs.push_back(static_cast<uint32_t>(v % BASE));
            v /= BASE;
        }
    }

    bool is_zero() const { return limbs.empty(); }

    void trim() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    }

    static BigUInt mul(const BigUInt& a, const BigUInt& b) {
        if (a.is_zero() || b.is_zero()) return BigUInt(0);
        BigUInt res;
        res.limbs.assign(a.limbs.size() + b.limbs.size(), 0);
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = a.limbs[i];
            for (size_t j = 0; j < b.limbs.size(); ++j) {
                uint64_t cur = res.limbs[i + j] + ai * b.limbs[j] + carry;
                res.limbs[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            if (carry > 0) {
                res.limbs[i + b.limbs.size()] += static_cast<uint32_t>(carry);
            }
        }
        res.trim();
        return res;
    }

    static BigUInt pow_u64(uint64_t base, uint64_t exp) {
        BigUInt res(1);
        BigUInt b(base);
        while (exp > 0) {
            if (exp & 1ULL) res = mul(res, b);
            exp >>= 1ULL;
            if (exp > 0) b = mul(b, b);
        }
        return res;
    }

    size_t num_digits() const {
        if (limbs.empty()) return 1;
        uint32_t top = limbs.back();
        size_t top_digits = 0;
        while (top > 0) {
            top /= 10;
            ++top_digits;
        }
        return (limbs.size() - 1) * 9 + top_digits;
    }

    std::string to_string() const {
        if (limbs.empty()) return "0";
        std::ostringstream oss;
        oss << limbs.back();
        for (int i = static_cast<int>(limbs.size()) - 2; i >= 0; --i) {
            oss << std::setw(9) << std::setfill('0') << limbs[i];
        }
        return oss.str();
    }
};

int main() {
    std::vector<std::string> s_selfpow_13;
    for (uint64_t d = 1; d <= 20; ++d) {
        if (d == 1) {
            s_selfpow_13.push_back("1");
            continue;
        }
        uint64_t lo = 1, hi = 1;
        while (BigUInt::pow_u64(d, hi).num_digits() < d) hi *= 2;
        while (lo < hi) {
            uint64_t mid = lo + (hi - lo) / 2;
            if (BigUInt::pow_u64(d, mid).num_digits() >= d) hi = mid;
            else lo = mid + 1;
        }
        for (uint64_t k = lo; ; ++k) {
            BigUInt val = BigUInt::pow_u64(d, k);
            size_t nd = val.num_digits();
            if (nd > d) break;
            if (nd == d && d <= 13) s_selfpow_13.push_back(val.to_string());
        }
    }
    std::cout << "S_selfpow_count=" << s_selfpow_13.size() << "\n";
    std::vector<uint64_t> d_adm_64;
    for (uint64_t d = 1; d <= 64; ++d) {
        if (d == 1) { d_adm_64.push_back(1); continue; }
        uint64_t lo = 1, hi = 1;
        while (BigUInt::pow_u64(d, hi).num_digits() < d) hi *= 2;
        while (lo < hi) {
            uint64_t mid = lo + (hi - lo) / 2;
            if (BigUInt::pow_u64(d, mid).num_digits() >= d) hi = mid;
            else lo = mid + 1;
        }
        if (BigUInt::pow_u64(d, lo).num_digits() == d) d_adm_64.push_back(d);
    }
    std::cout << "D_admissible_count=" << d_adm_64.size() << "\n";
    return 0;
}
