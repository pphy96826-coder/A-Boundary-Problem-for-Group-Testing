"""Instrument two independent tree verifiers to check the order of answers."""
from pathlib import Path
import sys


def apply(file, target, edits):
    source = file.read_text(encoding="utf-8")
    for old, new in edits:
        if source.count(old) != 1:
            raise ValueError(f"Unexpected {file.name} near {old!r}")
        source = source.replace(old, new)
    Path(target).write_text(source, encoding="utf-8")


base = Path(sys.argv[1])
# The recursive verifier carries the answer word as binary digits.
# The pattern +^8-+ has binary value 1111111101, or 1021.
apply(base / "audit.cpp", "recursive.cpp", [
    ("int leaves = 0,", "int matches = 0, leaves = 0,"),
    ("void leaf(int depth, int charged = 0, int positive = 0) {",
     """void leaf(int depth, int charged = 0, int positive = 0, unsigned word = 0) {
        if (charged == 10 && positive == 9) {
            require(word == 1021, "wrong 10-answer word");
            ++matches;
        }"""),
    ('require(height == h, "incorrect height");',
     '''require(height == h, "incorrect height");
        require(matches == (n==26 ? 1159:1824), "wrong number of matches");
        std::cout << "Inputs with +^8-+ = " << matches << '\\n';'''),
    ("Stats& stats, int charged = 0, int positive = 0) {",
     "Stats& stats, int charged = 0, int positive = 0, unsigned word = 0) {"),
    ("stats.leaf(depth, charged, positive);", "stats.leaf(depth, charged, positive, word);"),
    ("               stats, charged, positive);", "               stats, charged, positive, word);"),
    ("suppressed, stats, charged, positive);",
     "suppressed, stats, charged, positive, weight(q)>=3 ? 2*word:word);"),
    ("positive + (weight(q) >= 3));",
     "positive + (weight(q) >= 3), weight(q)>=3 ? 2*word+1:word);"),
])
# The input-by-input verifier stores only the position of the last negative.
apply(base / "independent/forward.cpp", "forward.cpp", [
    ("int count=0, depth=0,", "int matches=0, count=0, depth=0,"),
    ("pos=0;", "pos=0, neg=0;"),
    ("pos+=(pop(q)>=3 && (x&q));",
     "pos+=(pop(q)>=3 && (x&q));\n"
     "                            if(pop(q)>=3 && !(x&q)) neg=b;"),
    ("++positive[pos];", """++positive[pos];
                if(pass && pos==9 && b==10) {
                    check(neg==9);
                    ++matches;
                }"""),
    ('puts("");', '''puts("");
            if(pass) {
                check(matches==(n==26 ? 1159:1824));
                printf("Inputs with sole negative at position nine = %d\\n",matches);
            }'''),
])
