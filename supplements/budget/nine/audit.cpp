// C++17. Read a 26-item tree, check every leaf, and check the 27-item lift.
// This verifier uses only the OR test rule. It never calls a search routine.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>

namespace {
using Mask = std::uint32_t;
using Family = std::vector<Mask>;
using It = Family::iterator;
constexpr Mask all26 = (1u << 26) - 1;
constexpr Mask p = 1u << 15;  // item 16
constexpr Mask x = 1u << 26;  // item 27
constexpr int count26 = 1562275, count27 = 4686825;
constexpr int words = 2 * count26 - 1;
Family pools(words);
std::vector<int> right_child(words);

void require(bool ok, const char* reason) {
    if (!ok) {
        std::cerr << "Verification failed: " << reason << '\n';
        std::exit(1);
    }
}

int weight(Mask m) {
    int n = 0;
    for (; m; m &= m - 1) ++n;
    return n;
}

void read_tree(const char* name) {
    std::ifstream file(name, std::ios::binary);
    require(file.is_open(), "cannot open raw tree");
    std::vector<unsigned char> buf(4 * words);
    file.read(reinterpret_cast<char*>(buf.data()), buf.size());
    require(file.gcount() == 4 * words, "truncated tree");
    require(file.peek() == std::char_traits<char>::eof() && !file.bad(),
            "trailing bytes or read error");
    for (int i = 0; i < words; ++i) {
        const unsigned char* b = &buf[4*i];
        pools[i] = Mask(b[0]) | (Mask(b[1]) << 8) |
                   (Mask(b[2]) << 16) | (Mask(b[3]) << 24);
    }
}

// Return the first word following this subtree.
int parse(int i, int depth, bool positive_prefix) {
    require(i < words && depth <= 23, "missing node or excessive depth");
    Mask q = pools[i];
    require(!(q & ~all26), "out-of-range item");
    if (positive_prefix && depth < 6) {
        Mask expected = depth < 5 ? (7u << (3*depth)) : (15u << 15);
        require(q == expected, "incorrect opening");
    }
    if (!q) return i + 1;
    right_child[i] = parse(i + 1, depth + 1, false);
    return parse(right_child[i], depth + 1, positive_prefix);
}

struct Stats {
    int leaves = 0, height = 0, tests[28] = {}, width = 0;
    int worst = 0, profile[26] = {};
    int worst_positive = 0, positives[26] = {};
    void leaf(int depth, int charged = 0, int positive = 0) {
        ++positives[positive];
        worst_positive = std::max(worst_positive, positive);
        ++profile[charged];
        worst = std::max(worst, charged);
        ++leaves;
        height = std::max(height, depth);
    }
    void test(Mask q) {
        int k = weight(q);
        require(k >= 1 && k <= 27, "invalid test size");
        ++tests[k];
        width = std::max(width, k);
    }
    void report(int n, int d, int expected, int h) const {
        int nodes = 0;
        for (int i = 1; i <= width; ++i) nodes += tests[i];
        require(leaves == expected && nodes == leaves-1, "incorrect tree size");
        require(height == h, "incorrect height");
        std::cout << "n=" << n << " d=" << d << " leaves=" << leaves
                  << " height=" << height << " width=" << width
                  << " max_charged=" << worst
                  << " max_positive_charged=" << worst_positive << '\n';
        std::cout << "nodes by pool size";
        for (int i = 1; i <= width; ++i) std::cout << ' ' << i << '=' << tests[i];
        std::cout << '\n';
        std::cout << "inputs by charged test count";
        for (int i = 0; i <= worst; ++i) std::cout << ' ' << i << '=' << profile[i];
        std::cout << "\ninputs by positive charged test count";
        for (int i = 0; i <= worst_positive; ++i) std::cout << ' ' << i << '=' << positives[i];
        std::cout << '\n';
    }
};
using Result = std::array<int,3>;

void enumerate(Family& f, int n, int d, Mask fixed = 0) {
    if (!d) { f.push_back(fixed); return; }
    if (n < d) return;
    enumerate(f, n-1, d, fixed);
    enumerate(f, n-1, d-1, fixed | (1u << (n-1)));
}

It split(It begin, It end, Mask q) {
    return std::partition(begin, end, [q](Mask v) { return !(v & q); });
}

// A suppressed item plays the role of a known good item. Only on this
// restricted copy may a deterministic test be skipped.
void replay(It begin, It end, int i, int depth, Mask suppressed,
            Stats& stats, int charged = 0, int positive = 0) {
    require(begin != end, "empty branch");
    if (!pools[i]) {
        require(end - begin == 1, "ambiguous leaf");
        stats.leaf(depth, charged, positive);
        return;
    }
    Mask q = pools[i] & ~suppressed;
    It m = split(begin, end, q);
    if (m == begin || m == end) {
        require(suppressed != 0, "redundant test in raw tree");
        replay(begin, end, m == begin ? right_child[i] : i+1, depth, suppressed,
               stats, charged, positive);
        return;
    }
    stats.test(q);
    charged += weight(q) >= 3;
    replay(begin, m, i+1, depth+1, suppressed, stats, charged, positive);
    replay(m, end, right_child[i], depth+1, suppressed, stats, charged,
           positive + (weight(q) >= 3));
}

void singletons(It begin, It end, Mask available, int depth, Stats& stats) {
    require(begin != end, "empty singleton branch");
    if (end - begin == 1) { stats.leaf(depth); return; }
    require(available != 0, "indistinguishable inputs");
    Mask q = available & -available;
    It m = split(begin, end, q);
    if (m == begin || m == end) {
        singletons(begin, end, available ^ q, depth, stats);
        return;
    }
    stats.test(q);
    singletons(begin, m, available ^ q, depth+1, stats);
    singletons(m, end, available ^ q, depth+1, stats);
}

Result verify26() {
    Family f;
    f.reserve(count26);
    enumerate(f, 26, 8);
    require(f.size() == count26, "incorrect 26-item family");
    Stats stats;
    replay(f.begin(), f.end(), 0, 0, 0, stats);
    stats.report(26, 8, count26, 23);
    return {stats.worst, stats.width, stats.worst_positive};
}

Result verify27() {
    Family f;
    f.reserve(count27);
    enumerate(f, 27, 9);
    require(f.size() == count27, "incorrect 27-item family");
    Stats stats;
    stats.test(x | p);
    It a = split(f.begin(), f.end(), x | p);
    singletons(f.begin(), a, all26 ^ p, 1, stats);
    stats.test(x);
    It b = split(a, f.end(), x);
    replay(a, b, 0, 2, p, stats);       // 27 good, 16 defective
    replay(b, f.end(), 0, 2, 0, stats); // 27 defective
    stats.report(27, 9, count27, 25);
    return {stats.worst, stats.width, stats.worst_positive};
}
} // namespace

int main(int argc, char** argv) {
    require(argc >= 2 && argc <= 5, "usage: audit tree [total [width [positive]]]");
    read_tree(argv[1]);
    require(parse(0, 0, true) == words, "unused nodes");
    Result r = verify26();
    require(verify27() == r, "lifting changed the worst-case counts");
    for (int i = 2; i < argc; ++i)
        require(r[i-2] == std::atoi(argv[i]), "unexpected maximum");
    std::cout << "Both trees verified.\n";
}
