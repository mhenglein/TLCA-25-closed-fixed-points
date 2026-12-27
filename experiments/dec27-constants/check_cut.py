"""Verify the parameter proof from the archived source, including kernel replay."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / 'notes/dec27-constants/ParameterCut.md'
AUDIT = ROOT / 'results/dec27-constants/axioms.txt'
FORMAL = ROOT / 'formal'
SOURCE_SHA = '073cb0300d4f112b091d121463dd1ebc2f3e7f8b1ee983519f9fe6f0bd2dc032'
DEPS = ['FrontierResearch.Bohm', 'FrontierResearch.Recurrence',
        'FrontierResearch.Order', 'FrontierResearch.Flexible']


def source():
    _, code = DOC.read_bytes().split(b'\n```lean\n', 1)
    if not code.endswith(b'\n```\n') or sha256(code[:-4]).hexdigest() != SOURCE_SHA:
        raise ValueError('Lean input differs from the checked source')
    return code[:-4]


def run(*cmd, **kw):
    return subprocess.run(['lake', *cmd], cwd=FORMAL, check=True, **kw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extract', action='store_true', help='write just the original Lean file')
    parser.add_argument('--build', action='store_true', help='build the dependencies first')
    args = parser.parse_args()
    code = source()
    if args.extract:
        sys.stdout.buffer.write(code)
        return
    if args.build:
        run('build', *DEPS)
    with tempfile.TemporaryDirectory(prefix='parameter-cut-') as d:
        path = Path(d)
        src, obj = path / 'ParameterCut.lean', path / 'ParameterCut.olean'
        src.write_bytes(code)
        out = run('env', 'lean', '-DwarningAsError=true', '-j1', '-R', d,
                  '-o', str(obj), str(src), stdout=subprocess.PIPE).stdout
        if not obj.is_file() or out != AUDIT.read_bytes() or b'sorryAx' in out:
            raise ValueError('Missing module or unexpected axiom report')
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join(filter(None, (d, env.get('LEAN_PATH'))))
        run('env', 'leanchecker', 'ParameterCut', env=env)
        print('PASS ParameterCut', SOURCE_SHA)
        print('PASS axiom report and fresh kernel replay')


if __name__ == '__main__':
    main()
