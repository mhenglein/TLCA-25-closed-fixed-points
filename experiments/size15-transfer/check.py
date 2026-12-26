"""Cross-check named terms, prefix codes, selected rows, Lean inputs and the two-call selection."""
import csv
import hashlib
import pathlib
import re
from collections import Counter

if not __debug__:
    raise SystemExit('Run without -O so the checks execute.')

repo = pathlib.Path(__file__).resolve().parents[2]
root = repo / 'results/size15-transfer'
table = (root / 'full-flow.tsv').read_bytes()
assert hashlib.sha256(table).hexdigest() == '03f650fa595a63814ce1d7f531efe32f6b2064336b5405d62cf6dabb749247c3'

def from_names(text):
    """Parse printed lambda notation directly, without using the prefix parser."""
    chars = list(reversed(''.join(text.split())))
    def parse(scope):
        if chars[-1] == 'λ':
            chars.pop()
            binders = []
            while chars[-1] != '.':
                binders.append(chars.pop())
            chars.pop()
            assert binders
            return 'L'*len(binders) + parse(scope+binders)
        value = ''
        while chars and chars[-1] != ')':
            name = chars.pop()
            if name == '(':
                arg = parse(scope)
                assert chars.pop() == ')'
            else:
                assert name in scope
                arg = format(scope[::-1].index(name), 'x')
            value = 'A'+value+arg if value else arg
        assert value
        return value
    out = parse([])
    assert not chars and len(out)==15
    return out

def from_lean(expr):
    """Read the actual generated F declaration, ignoring the human comment."""
    parts = list(reversed(re.findall(r'[()]|[a-z]+',expr)))
    def read():
        assert parts.pop() == '('
        word = parts.pop()
        if word == 'app':
            out = 'A'+read()+read()
        elif word == 'lam':
            out = 'L'+read()
        else:
            assert word == 'var'
            i = 0
            while parts[-1] == '(':
                parts.pop()
                assert parts.pop() == 'some'
                i += 1
            assert parts.pop() == 'none'
            for _ in range(i):
                assert parts.pop() == ')'
            out = format(i,'x')
        assert parts.pop() == ')'
        return out
    out = read()
    assert not parts
    return out


def arities(code):
    """Check normality and scope. Count arguments of each use of the first binder."""
    stream = iter(code)
    calls = []

    def walk(depth, args):
        node = next(stream)
        if node == 'A':
            walk(depth, args + 1)
            walk(depth, 0)
        elif node == 'L':
            assert not args  # an applied abstraction would be a redex
            walk(depth + 1, 0)
        else:
            index = int(node, 16)
            assert index < depth
            if index == depth - 1:
                calls.append(args)

    walk(0, 0)
    assert next(stream, None) is None
    return calls


picked = []
pairs = []
seen = set()
counts = Counter()
for line in table.decode().splitlines():
    if line.startswith('#'):
        continue
    code, need, verdict, term = line.split('\t')
    assert code not in seen and from_names(term) == code
    seen.add(code)
    assert term.startswith('λx ') and 'λx' not in term[2:]
    calls = arities(code)
    assert len(calls) == term.count('x') - 1
    if verdict == '-':
        counts[len(calls)] += 1
        if len(calls) == 1:
            picked.append([code, need, term])
        if calls == [1, 1]:
            pairs.append([code, need, term])
assert len(seen) == 1297 and counts == {1: 16, 2: 718, 3: 475, 4: 84}


def rows(name):
    with (root / name).open(encoding='utf-8', newline='') as source:
        return list(csv.reader(source, delimiter='\t'))[1:]


cases = rows('cases.tsv')
assert [row[0] for row in cases] == [str(i) for i in range(1, 17)]
assert picked == [row[1:4] for row in cases]
assert Counter(row[1] for row in picked) == {'yes': 9, 'UNKNOWN': 7}
assert pairs == rows('two-calls.tsv') and len(pairs) == 50
source = (repo / 'formal/FrontierResearch/Size15Audit/Single.lean').read_text()
assert not re.search(r'\b(axiom|sorry|admit|unsafe|native_decide)\b',source)
assert [from_lean(t) for t in re.findall(r'^def F : Closed := (.+)$',source,re.M)] == [r[0] for r in picked]
assert source.count('theorem result : Infinite F := by') == 16
print('PASS. 1,297 distinct closed normal forms match their prefixes. '
      'All 16 single-use inputs match Lean. The two-call list has 50 entries.')
