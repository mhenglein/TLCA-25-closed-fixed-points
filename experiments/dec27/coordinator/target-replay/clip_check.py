"""Use the assigned de Bruijn primitives. Stop before the final left step."""
import runpy
import sys
lib = runpy.run_path(sys.argv[1])
a, B, I, P, many, head, step, node, red = [lib[k] for k in
    ('a', 'B', 'I', 'P', 'many', 'head', 'step', 'node', 'red')]
for n in range(1,33):
    start = a(many(B,n),B)
    direct = start
    for i in range(2*n-1):
        p = head(direct)
        assert p == ('0' if i%2 else '')
        direct = step(direct, {p})
    assert p == '' and direct == a(I,B,B) and direct != P
    assert head(direct) == '0' and step(direct, {'0'}) == P
    # Leave the innermost I B uncontracted. Mark the n outer supplies.
    waits = {'0' + '001'*i + '00' for i in range(n-1)}
    assert all(red(node(start,p)) and node(start,p+'0')==I for p in waits)
    prepared = step(start,waits)
    roots = {'00'*i for i in range(n)}
    assert all(red(node(prepared,p)) for p in roots)
    assert step(prepared,roots) == direct
    # Negative control. Contracting that final identity too changes the endpoint.
    extra = '0' + '001'*(n-1) + '00'
    wrong = step(step(start,waits | {extra}),roots)
    assert wrong == P and wrong != direct
print('32/32 exact clips reached (I B) B at lengths 2n-1')
print('32/32 extra inner identity contractions rejected against clip endpoint')
