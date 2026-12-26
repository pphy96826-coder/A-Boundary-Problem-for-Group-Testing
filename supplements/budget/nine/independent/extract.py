"""Write a disposable copy of the search that prints signed branch choices."""
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text(encoding="utf-8")
needle = '    memo[key] = 3;\n'
if source.count(needle) != 1:
    raise ValueError("could not uniquely locate the completed query enumeration")
inject = '''
    printf("%d %d %d %d %d %d", int(boundary_proved)+int(width_four), n,d,h,b,int(p.size()));
    for (int x : p) printf(" %d",x);
    for (auto *list : {&hard_yes,&hard_no}) {
        printf(" %d",int(list->size()));
        for (int x : *list) printf(" %d",x);
    }
    printf("\\n");
'''
Path("extract.cpp").write_text(source.replace(needle,inject+needle),encoding="utf-8")
