"""Check the penultimate answer on all paths using ten large tests."""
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
# A negative ninth answer means the second lowest bit vanishes.
apply(base / "audit.cpp", "recursive.cpp", [
    ("int leaves = 0,", "int ends[2] = {}, leaves = 0,"),
    ("void leaf(int depth, int charged = 0, int positive = 0) {",
     """void leaf(int depth, int charged = 0, int positive = 0, unsigned word = 0) {
        if (charged == 10) {
            require((word & 2u) == 0, "positive ninth answer");
            ++ends[word & 1u];
        }"""),
    ('require(height == h, "incorrect height");',
     '''require(height == h, "incorrect height");
        require(ends[0] == (n==26 ? 1685:2477), "wrong -- count");
        require(ends[1] == (n==26 ? 1629:2502), "wrong -+ count");
        std::cout << "Ends -- " << ends[0] << ", ends -+ " << ends[1] << '\\n';'''),
    ("Stats& stats, int charged = 0, int positive = 0) {",
     "Stats& stats, int charged = 0, int positive = 0, unsigned word = 0) {"),
    ("stats.leaf(depth, charged, positive);", "stats.leaf(depth, charged, positive, word);"),
    ("               stats, charged, positive);", "               stats, charged, positive, word);"),
    ("suppressed, stats, charged, positive);",
     "suppressed, stats, charged, positive, weight(q)>=3 ? 2*word:word);"),
    ("positive + (weight(q) >= 3));",
     "positive + (weight(q) >= 3), weight(q)>=3 ? 2*word+1:word);"),
])
# The separate simulator reads only the ninth and tenth large answers.
apply(base / "independent/forward.cpp", "forward.cpp", [
    ("int count=0, depth=0,", "int ends[2]={}, count=0, depth=0,"),
    ("pos=0;", "pos=0, ninth=-1, tenth=-1;"),
    ("pos+=(pop(q)>=3 && (x&q));",
     "pos+=(pop(q)>=3 && (x&q));\n"
     "                            if(pop(q)>=3 && b==9) ninth=bool(x&q);\n"
     "                            if(pop(q)>=3 && b==10) tenth=bool(x&q);"),
    ("++positive[pos];", """++positive[pos];
                if(pass && b==10) {
                    check(ninth==0 && tenth>=0);
                    ++ends[tenth];
                }"""),
    ('puts("");', '''puts("");
            if(pass) check(ends[0]==(n==26 ? 1685:2477) && ends[1]==(n==26 ? 1629:2502));
            if(pass) printf("Ends -- %d, ends -+ %d\\n",ends[0],ends[1]);'''),
])
