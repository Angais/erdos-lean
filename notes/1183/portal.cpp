/*
 * Rank-word certificate generator for the 7/11 bound in Erdos #1183.
 * Start with Uyar's chain, join and double recipes. A second recursion
 * tracks the widths of a chosen atom and coatom so a join may insert
 * one more set crossing its interface. The generated Lean modules check
 * every proposed recipe independently.
 *
 * Build with clang++ -O3 -std=c++17 portal.cpp -o portal
 * Run ./portal > portals.tsv
 */
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using Mask = __uint128_t;
inline int lo(Mask m) {
    return uint64_t(m) ? __builtin_ctzll(uint64_t(m)) : 64 + __builtin_ctzll(uint64_t(m >> 64));
}
inline int hi(Mask m) {
    return m >> 64 ? 127 - __builtin_clzll(uint64_t(m >> 64)) : 63 - __builtin_clzll(uint64_t(m));
}
inline int count(Mask m) {
    return __builtin_popcountll(uint64_t(m)) + __builtin_popcountll(uint64_t(m >> 64));
}
inline Mask bit(int i) { return Mask(1) << i; }

struct Form {
    int value, cost, cut; // cut = 0 for chain, >0 for join, <0 for double
    int left = -1, right = -1;
    bool swap = false;
    bool improves(const Form& b) const {
        return value > b.value || (value == b.value && cost < b.cost);
    }
};
struct Option {
    int first, last;
    Form form;
};
struct Choices {
    Form regular = {0, 1, 0};
    std::vector<Option> options;
    int best = 0, index = -1;
    void regular_offer(Form f) {
        if (f.improves(regular)) regular = f;
    }
    void expose(int f, int l, Form c) {
        if (c.value + 1 < best) return;
        if (c.value > best) {
            best = c.value;
            for (size_t j = 0; j < options.size();) {
                if (options[j].form.value + 1 < best) {
                    options[j] = options.back();
                    options.pop_back();
                } else ++j;
            }
        }
        for (auto& o : options) {
            if (o.first == f && o.last == l) {
                if (c.improves(o.form)) o.form = c;
                return;
            }
            if (o.form.value > c.value && (o.first == f || o.last == l)) return;
        }
        options.push_back({f, l, c});
    }
    void finish() {
        for (int j = 0; j < int(options.size()); ++j)
            if (index < 0 || options[j].form.improves(options[index].form)) index = j;
        if (index >= 0)
            regular_offer({best, options[index].form.cost + 1, 0, index});
    }
};

// A cache miss or collision only forces recomputation.
constexpr int LOG_SIZE = 19;
struct Entry { Mask m; Choices s; };
Entry cache[1 << LOG_SIZE];
Entry& bucket(Mask m) {
    uint64_t z = uint64_t(m) ^ uint64_t(m >> 64) * 0x9e3779b97f4a7c15ull;
    z ^= z >> 25;
    z *= 0x2d358dccaa6c78a5ull;
    return cache[z >> (64 - LOG_SIZE)];
}

Choices score(Mask x) {
    Choices r;
    r.regular.value = count(x);
    if (r.regular.value < 2) return r;
    x >>= lo(x);
    auto& e = bucket(x);
    if (e.m == x) return e.s;
    int m = hi(x);
    r.expose(m, m, {2, 1, 0});
    Mask interior = x - bit(m) - 1;
    for (Mask t = interior; t; t &= t - 1) {
        int d = lo(t);
        if (!(x & bit(m - d))) continue;
        Mask y = x & (x >> d);
        Choices a = score(y);
        r.regular_offer({2 * a.regular.value, a.regular.cost + 1, -d});
        auto& f = a.options.at(a.index).form;
        r.expose(d, d, {2 * f.value, f.cost + 1, -d, a.index});
    }
    for (Mask t = interior; t; t &= t - 1) {
        int i = lo(t);
        Choices a = score(x & (bit(i + 1) - 1)), b = score(x >> i);
        r.regular_offer({a.regular.value + b.regular.value - 1,
                         a.regular.cost + b.regular.cost + 1, i});
        if (a.best + b.best + 1 < r.best) continue;
        for (int j = 0; j < int(a.options.size()); ++j)
            for (int k = 0; k < int(b.options.size()); ++k) {
                auto& l = a.options[j];
                auto& h = b.options[k];
                bool cross = (x & bit(i - l.last + h.first)) != 0;
                r.expose(l.first, h.last,
                         {l.form.value + h.form.value - 1 + int(cross),
                          l.form.cost + h.form.cost + 1, i, j, k, cross});
            }
    }
    r.finish();
    e = {x, r};
    return r;
}

// x is normalized to start at zero on entry to this function.
std::string portal(Mask x, int index) {
    assert(x & 1);
    Form s = score(x).options.at(index).form;
    if (!s.cut) return "(.edge " + std::to_string(hi(x) - 1) + ")";
    if (s.cut < 0) {
        int d = -s.cut;
        return "(.double " + std::to_string(d - 1) + " " + portal(x & (x >> d), s.left) + ")";
    }
    int j = s.cut;
    return std::string("(.join ") + (s.swap ? "true " : "false ") +
           portal(x & (bit(j + 1) - 1), s.left) + " " + portal(x >> j, s.right) + ")";
}

std::string witness(Mask x, int target) {
    if (target <= count(x)) return "chain";
    Form s = score(x).regular;
    assert(target <= s.value);
    if (!s.cut) {
        assert(s.left >= 0);
        return "(.portal " + std::to_string(lo(x)) + " " + portal(x >> lo(x), s.left) + ")";
    }
    if (s.cut < 0) {
        int d = -s.cut;
        return "(double " + std::to_string(d) + " " + witness(x & (x >> d), (target + 1) / 2) + ")";
    }
    int j = s.cut + lo(x);
    Mask left = x & (bit(j + 1) - 1), right = x >> j;
    int u = score(left).regular.value, v = score(right).regular.value;
    if (u + count(right) - 1 >= target) v = count(right);
    u = target + 1 - v;
    return "(join " + std::to_string(j) + " " + witness(left, u) + " " + witness(right, v) + ")";
}

long long leaves = 0;
int longest = 0;
int num = 14, den = 11;
bool output = true;

void visit(Mask x, Mask y, int n) {
    int u = score(x).regular.value, v = score(y).regular.value;
    int target = 1 + (num * (n - 1) + den - 1) / den;
    if (n >= 2 && u + v >= target) {
        if (output) {
            if (u + count(y) >= target) v = count(y);
            u = target - v;
            for (int i = 0; i < n; ++i) putchar(x & bit(i) ? '0' : '1');
            printf("\t%s\t%s\n", witness(x, u).c_str(), witness(y, v).c_str());
        }
        ++leaves; longest = std::max(longest, n);
        return;
    }
    assert(n < 126);
    visit(x | bit(n), y, n + 1);
    visit(x, y | bit(n), n + 1);
}

int main(int argc, char** argv) {
    if (argc >= 3) { num = atoi(argv[1]); den = atoi(argv[2]); output = argc >= 4; }
    visit(1, 0, 1);
    fprintf(stderr, "%lld leaves, %d letters\n", leaves, longest);
}
