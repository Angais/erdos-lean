/*
   Independent checker for finite witnesses in Erdos problem 789.
   A candidate subset is admitted if each sum of nonempty subsets
   occurs at a single cardinality. Zero is treated like any other sum.
   Usage: c++ -std=c++17 -O3 notes/789/check.cpp -o check789
          ./check789 9 < notes/789/host78.txt
*/
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string>

constexpr int K = 12;
constexpr int MAXE = 300;
constexpr int R = K * MAXE;
struct State {
    int requested;
    std::vector<int> host;
    std::array<int, K> chosen{};
    std::array<int, 1 << K> sums{};
    std::array<int, 1 << K> sizes{};
    std::array<int, 2 * R + 1> first{};
    std::array<std::uint64_t, K+1> calls{};

    void dfs(int depth, int start) {
        ++calls[depth];
        if (depth == requested) {
            if (calls[depth] == 1) {
                std::cout << "Example";
                for (int i = 0; i < depth; ++i)
                    std::cout << ' ' << chosen[i];
                std::cout << '\n';
            }
            return;
        }
        // Every old subset is indexed by a mask in [0,2^depth).
        int width = 1 << depth;
        for (int i = start; i + requested - depth <= static_cast<int>(host.size()); ++i) {
            int x = host[i];
            int top = width;
            for (int u = 0; u < width; ++u) {
                int s = sums[u] + x;
                int t = sizes[u] + 1;
                int &j = first[R + s];
                if (j != 0 && sizes[j] != t) break;
                if (j == 0) j = top;
                sums[top] = s;
                sizes[top++] = t;
            }
            if (top == 2*width) {
                chosen[depth] = x;
                dfs(depth + 1, i + 1);
            }
            while (top > width) {
                --top;
                int &j = first[R + sums[top]];
                if (j == top) j = 0;
            }
        }
    }
};
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    State state;
    state.requested = std::stoi(argv[1]);
    if (state.requested < 1 || state.requested > K) return 2;
    int x;
    while (std::cin >> x) {
        if (x < -MAXE || x > MAXE) return 3;
        state.host.push_back(x);
    }
    if (!std::cin.eof()) return 4;
    std::sort(state.host.begin(), state.host.end());
    if (std::adjacent_find(state.host.begin(), state.host.end()) != state.host.end()) return 5;
    std::stable_sort(state.host.begin(), state.host.end(), [](int a, int b) {
        return std::abs(a) < std::abs(b);
    });
    state.dfs(0,0);
    std::cout << "n=" << state.host.size() << " k=" << state.requested
              << " admissible=" << state.calls[state.requested] << "\n";
}
