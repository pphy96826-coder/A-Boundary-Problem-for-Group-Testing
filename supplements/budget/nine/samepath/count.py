"""Add a joint counter to a disposable copy of the forward simulation."""
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text(encoding="utf-8")
changes = [
    ("int count=0, depth=0,", "int joint=0, count=0, depth=0,"),
    ("++positive[pos];", "++positive[pos];\n                joint+=(pos>=9 && b>=10);"),
    ('puts("");', '''puts("");
            if (pass) {
                printf("Inputs meeting both lower bounds: %d\\n",joint);
                check(joint==(n==26 ? 1398:2159));
            }''')
]
for pattern, replacement in changes:
    if source.count(pattern) != 1:
        raise ValueError("Unexpected forward simulator")
    source = source.replace(pattern, replacement)
Path("counts.cpp").write_text(source,encoding="utf-8")
