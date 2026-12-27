"""Log signed test hints for the three roots needed by the width argument."""
from pathlib import Path
import sys

src=Path(sys.argv[1]).read_text(encoding="utf-8")
base=sys.argv[2]=="base"
if base:
    # The unrestricted roots seed both calculations in the parent
    # checker. The positive-only phase is independent of the width phase.
    start=src.index("    if (!reject(26,8,23,8,{}))")
    end=src.index("    width_four = true;",start)
    src=src[:start]+src[end:]
needle="    memo[key] = 3;\n"
if src.count(needle)!=1:
    raise ValueError("Unexpected search source")
inject='''
    printf("%d %d %d %d %d %d", PHASE, n,d,h,b,int(p.size()));
    for (int x : p) printf(" %d",x);
    for (auto *list : {&hard_yes,&hard_no}) {
        printf(" %d",int(list->size()));
        for (int x : *list) printf(" %d",x);
    }
    printf("\\n");
'''.replace("PHASE","2*int(width_four)" if base else "3")
Path("extract.cpp").write_text(src.replace(needle,inject+needle),encoding="utf-8")
