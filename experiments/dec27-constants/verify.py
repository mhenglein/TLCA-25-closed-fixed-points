"""Verify the two studies and replay their original experiments."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / 'notes/dec27-constants'
PYTHON = {
    'monoid/slots.py': 'split-copies/slots.log',
    'split-copies/adverse.py': 'split-copies/adverse.log',
    'erasure/tables.py': 'erasure/tables.log',
    'erasure-restoration/adverse.py': 'erasure-restoration/adverse.log',
}
LEAN = {
    'monoid/Test.lean': 'monoid/Test.lean.log',
    'monoid/Bridge.lean': 'monoid/Bridge.lean.log',
    'split-copies/Replay.lean': 'split-copies/Replay.log',
    'tolerance-rows/Test.lean': 'tolerance-rows/lean.log',
    'erasure/Test.lean': 'erasure/Test.lean.log',
    'erasure-restoration/attempt1.lean': 'erasure-restoration/attempt1.log',
    'erasure-restoration/Scope.lean': 'erasure-restoration/Scope.log',
    'unit-witness/Check.lean': 'unit-witness/lean.log',
}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def restore():
    data = {}
    with (DOC / 'catalog.tsv').open(newline='', encoding='utf8') as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            name = row['source']
            path = (ROOT / row['path']).resolve()
            require(path.is_relative_to(ROOT) and name not in data, name)
            raw = path.read_bytes()
            require(sha256(raw).hexdigest() == row['archive_sha256'], name)
            if row['mode'] in ('lean', 'output'):
                tag = b'lean' if row['mode'] == 'lean' else b'text'
                raw = raw.split(b'\n```' + tag + b'\n', 1)[1]
                require(raw.endswith(b'\n```\n'), name)
                raw = raw[:-5]
            if row['mode'] not in ('linked', 'adapted'):
                require(sha256(raw).hexdigest() == row['source_sha256'], name)
            data[name] = raw
    require(len(data) == 53, 'unexpected archive size')
    return data


def verify(data):
    bridge = data['monoid/Bridge.lean'].splitlines(keepends=True)
    laws = data['erasure/Test.lean'].splitlines(keepends=True)
    # The two reviewers supplied fragments as well as complete stdin inputs.
    rows = b''.join(bridge[:1] + bridge[154:157] + bridge[124:126] + bridge[157:213])
    require(rows + data['tolerance-rows/Rows.lean'] == data['tolerance-rows/Test.lean'], 'rows')
    lift = b'import Init\n' + b''.join(laws[136:148]) + data['unit-witness/Lift.lean']
    require(lift == data['unit-witness/Check.lean'], 'lift')
    for name in ('erasure/tables.log', 'erasure/Test.lean.log'):
        other = 'tables.log' if name.endswith('tables.log') else 'supplied.log'
        require(data[name] == data['erasure-restoration/' + other], other)
    print('PASS 53 records, two reconstructed inputs and both duplicated outputs')
    for name, output in PYTHON.items():
        path = Path(__file__).resolve().parent / name
        require(path.read_bytes() == data[name], name)
        run = subprocess.run([sys.executable, '-IB', str(path)], cwd=path.parent,
                             capture_output=True, check=True, timeout=120)
        require(not run.stderr and run.stdout == data[output], name)
        print('MATCH', name)


def check_lean(data, formal):
    for name, output in LEAN.items():
        run = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '-j1', '--stdin'],
                             cwd=formal, env=dict(os.environ, LEAN_NUM_THREADS='1'),
                             input=data[name], capture_output=True, timeout=180)
        if name.endswith('/attempt1.lean'):
            require(run.returncode == 1 and b"error: Tactic `rewrite` failed" in run.stdout, name)
            label = 'EXPECTED FAILURE'
        else:
            require(run.returncode == 0, name + ' ' + run.stderr.decode()[-320:])
            label = 'MATCH'
        require(not run.stderr and run.stdout == data[output], name + ' output differs')
        print(label, name)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--lean', nargs='?', const=ROOT / 'formal', type=Path,
                      help='also replay Lean using this built formal checkout')
    mode.add_argument('--extract', help='emit one cataloged Lean input on stdout')
    args = parser.parse_args()
    data = restore()
    if args.extract:
        require(args.extract.endswith('.lean'), args.extract)
        sys.stdout.buffer.write(data[args.extract])
    else:
        verify(data)
        if args.lean:
            check_lean(data, args.lean)
