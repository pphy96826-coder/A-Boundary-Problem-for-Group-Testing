"""Recompute the strategy and lower-table encodings in a temporary directory.

Requires the sibling certificates directory. No Lean files are overwritten.
The Lean proofs do not depend on these scripts.
"""
from pathlib import Path
import argparse
import tempfile
import gen, compile26, translate


def main():
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificates', type=Path, default=root.parent/'certificates')
    source = parser.parse_args().certificates
    if not __debug__:
        raise SystemExit('Use standard Python without -O')
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        tree = gen.build(gen.read(source/'tree26.bin.gz'), 26, 8, 23)
        compile26.write(tree, tmp/'Upper/Proof')
        table = (source/'lower27.txt').read_text().splitlines()
        stats, rows = translate.build(table)
        print(len(rows), 'lower rows,', sum(stats.values()), 'witnesses')
        (tmp/'Lower').mkdir()
        (tmp/'Lower/Data.lean').write_text('\n'.join(translate.render(rows))+'\n')
        expected = {p.relative_to(root) for p in (root/'Upper/Proof').glob('*.lean')}
        expected.update([Path('Upper/Certified.lean'), Path('Lower/Data.lean')])
        found = {p.relative_to(tmp) for p in tmp.rglob('*.lean')}
        if expected != found:
            raise SystemExit(f'Unexpected file set: {expected ^ found}')
        for path in sorted(found):
            if (root/path).read_bytes() != (tmp/path).read_bytes():
                raise SystemExit(f'Difference at {path}')
        print(f'PASS {tree.size} strategy instructions. All {len(found)} files match.')


if __name__ == '__main__':
    main()
