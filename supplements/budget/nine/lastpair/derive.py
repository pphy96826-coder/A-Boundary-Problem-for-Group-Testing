"""Prepare disposable source files in the current working directory.

Charge a large negative only at allowance two, i.e. b == 1 and c == 1.
The positive transition still reduces the allowance by two.
"""
from pathlib import Path
import sys


def adjust(file, dest, edits):
    s = file.read_text(encoding="utf-8")
    for old, new in edits:
        if s.count(old) != 1:
            raise ValueError(f"Unexpected {file.name} near {old!r}")
        s = s.replace(old, new)
    Path(dest).write_text(s, encoding="utf-8")


base = Path(sys.argv[1])
adjust(base / "samepath/check_path.cpp", "check.cpp", [
    ("// Adaptive OR testing with width <=4. Each positive large test and\n"
     "// only the first negative large test on a path are charged.\n"
     "// c=1 means that the first negative large test has not yet occurred.",
     "// The allowance is 2*b+1-c. A positive large test costs two.\n"
     "// A negative large test costs one only at allowance two."),
    ("the first-negative flag", "the even-allowance flag"),
    ("lower(n-4,d,b-c,0)", "lower(n-4,d,b-(c && b==1),c && b!=1)"),
    ("positive || c", "positive || (c && b==1)"),
    ("positive || size<=2", "positive || size<=2 || b!=1"),
    ("c || positive", "(c && b==1) || positive"),
    ("positive || w<3", "positive || w<3 || b!=1"),
    ("at most nine combined charges", "score at most eighteen"),
])
adjust(base / "samepath/replay_path.cpp", "replay.cpp", [
    ("fresh records whether a negative large query has yet to be charged.",
     "fresh records whether the remaining allowance is even."),
    ("k<=2 ? 1+L(n-k,d,b,fresh)", "k<=2 || b!=1 ? 1+L(n-k,d,b,fresh)"),
    ("auto works=[&](Word yes,int pay) {",
     "auto works=[&](Word yes,int pay) {\n"
     "            int debit=(pay && fresh && budget==1);"),
    ("budget-pay*fresh,pay ? 0:fresh);", "budget-debit,fresh-debit);"),
    ("budget-pay*fresh,pay ? 0:fresh) &&", "budget-debit,fresh-debit) &&"),
    ("else {\n                child.b -= s.fresh;",
     "else if (s.b==1) {\n                child.b -= s.fresh;"),
    ("the same-path obstruction", "the last-pair obstruction"),
])
adjust(base / "independent/forward.cpp", "count.cpp", [
    ("positive={};", "positive={}, order={};"),
    ("pos=0;", "pos=0, neg=0;"),
    ("pos+=(pop(q)>=3 && (x&q));",
     "pos+=(pop(q)>=3 && (x&q));\n"
     "                            if(pop(q)>=3 && !(x&q)) neg=b;"),
    ("++positive[pos];", "++positive[pos];\n"
     "                if(pass && pos==9 && b==10) ++order[neg];"),
    ('puts("");', '''puts("");
            if (pass) {
                int joint=0;
                for(int k=0;k<=10;++k) joint+=order[k];
                check(order[7]==24 && order[8]==(n==26 ? 268:387));
                check(order[9]==(n==26 ? 1106:1748));
                check(joint==order[7]+order[8]+order[9]);
                printf("Sole negative position among ten large tests with nine positives:");
                for(int k=1;k<=10;++k) printf(" %d=%d",k,order[k]);
                puts("");
            }'''),
])
