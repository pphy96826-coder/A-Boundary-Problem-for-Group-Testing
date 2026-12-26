// C++17. Read a 26-item tree, check every leaf, and check the 27-item lift.
// This verifier uses only the OR test rule. It never calls a search routine.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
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
    } else {
        require(weight(q) <= 3, "unexpected large test");
    }
    if (!q) return i + 1;
    right_child[i] = parse(i + 1, depth + 1, false);
    return parse(right_child[i], depth + 1, positive_prefix);
}

struct Stats {
    int leaves = 0, height = 0, tests[5] = {}, through_four = 0;
    void leaf(int depth) {
        ++leaves;
        height = std::max(height, depth);
    }
    void test(Mask q, int count) {
        int k = weight(q);
        require(k >= 1 && k <= 4, "invalid test size");
        ++tests[k];
        if (k == 4) through_four += count;
    }
    void report(int n, int d, int expected, int h) const {
        int nodes = tests[1] + tests[2] + tests[3] + tests[4];
        require(leaves == expected && nodes == leaves-1, "incorrect tree size");
        require(height == h && tests[4] == 1 && through_four == 142155,
                "incorrect height or four-item count");
        std::cout << "n=" << n << " d=" << d << " leaves=" << leaves
                  << " height=" << height << " tests_by_size="
                  << tests[1] << ',' << tests[2] << ',' << tests[3] << ',' << tests[4]
                  << " through_four=" << through_four << '\n';
    }
};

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
void replay(It begin, It end, int i, int depth, Mask suppressed, Stats& stats) {
    require(begin != end, "empty branch");
    if (!pools[i]) {
        require(end - begin == 1, "ambiguous leaf");
        stats.leaf(depth);
        return;
    }
    Mask q = pools[i] & ~suppressed;
    It m = split(begin, end, q);
    if (m == begin || m == end) {
        require(suppressed != 0, "redundant test in raw tree");
        replay(begin, end, m == begin ? right_child[i] : i+1, depth, suppressed, stats);
        return;
    }
    stats.test(q, int(end-begin));
    replay(begin, m, i+1, depth+1, suppressed, stats);
    replay(m, end, right_child[i], depth+1, suppressed, stats);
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
    stats.test(q, int(end-begin));
    singletons(begin, m, available ^ q, depth+1, stats);
    singletons(m, end, available ^ q, depth+1, stats);
}

void verify26() {
    Family f;
    f.reserve(count26);
    enumerate(f, 26, 8);
    require(f.size() == count26, "incorrect 26-item family");
    Stats stats;
    replay(f.begin(), f.end(), 0, 0, 0, stats);
    stats.report(26, 8, count26, 23);
}

void verify27() {
    Family f;
    f.reserve(count27);
    enumerate(f, 27, 9);
    require(f.size() == count27, "incorrect 27-item family");
    Stats stats;
    stats.test(x | p, count27);
    It a = split(f.begin(), f.end(), x | p);
    singletons(f.begin(), a, all26 ^ p, 1, stats);
    stats.test(x, int(f.end() - a));
    It b = split(a, f.end(), x);
    replay(a, b, 0, 2, p, stats);       // 27 good, 16 defective
    replay(b, f.end(), 0, 2, 0, stats); // 27 defective
    stats.report(27, 9, count27, 25);
}
} // namespace

int main(int argc, char** argv) {
    require(argc == 2, "usage: replay single.tree");
    read_tree(argv[1]);
    require(parse(0, 0, true) == words, "unused nodes");
    verify26();
    verify27();
    std::cout << "Both trees verified.\n";
}
