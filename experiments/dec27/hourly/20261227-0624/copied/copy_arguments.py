"""One marked source occurrence copied into two calls with different args.

De Bruijn terms use an integer, a singleton tuple for lambda, and a pair for
application. The ordered-history reducer is the project's independent small
reducer. A large integer is a passive source mark, not a redex label.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from padded_minimum import advance, bare, decorate
from walk_words import positions, redexes

lam = lambda t: (t,)
app = lambda x, y: (x, y)

I = lam(0)
K_left = lam(lam(1))       # λu.λw.u, the one copied source S
K_right = lam(lam(0))      # λu.λw.w, beta-inequivalent closed argument
C = I

# S has a marked internal application. After S is called, that inner
# application becomes (λa.C) argument and its result root keeps the mark.
S = lam(app(lam(C), 0))

# The one source occurrence S is duplicated by the root beta step. The two
# copies are called with I and K_right, then their marked results are exposed
# through the two persistent inner redexes.
body = app(app(0, I), app(0, K_right))
term = app(lam(body), S)
plain_source_path = '10'  # the inner marked application inside the one S

def add_mark(t, path):
    word, tree = t
    if not path:
        return word + (999999,), tree
    return word, tuple(
        add_mark(child, path[1:]) if i == int(path[0]) else child
        for i, child in enumerate(tree)
    )

decorated = add_mark(decorate(term), plain_source_path)
assert redexes(term) == ['', '10']

# Copy S. The marked source application appears in both descendants.
after_copy, paid = advance(decorated, {''})
assert paid['']
assert redexes(bare(after_copy)) == ['0', '000', '1', '100']

# Call the first and second copies. The marked applications are now at 000
# and 100 and have arguments I and K_right respectively.
after_left, _ = advance(after_copy, {'0'})
after_calls, _ = advance(after_left, {'1'})
assert bare(after_calls) == app(app(lam(C), I), app(lam(C), K_right))

# Fire both marked inner applications. The passive source mark appears at
# both endpoint roots, even though their actual source arguments differed.
endpoint, _ = advance(after_calls, {'0', '1'})
assert bare(endpoint) == app(C, C)
left_word, right_word = endpoint[1][0][0], endpoint[1][1][0]
assert 999999 in left_word and 999999 in right_word

def route_shape(word):
    return tuple(
        ('bracket', item[0], route_shape(item[1]))
        if isinstance(item, tuple) else ('leaf', item == 999999)
        for item in word
    )

assert route_shape(left_word) == route_shape(right_word)

print('one marked source occurrence: inner path', plain_source_path)
print('different copy arguments: I and K_right')
print('marked endpoint roots:', 999999 in left_word, 999999 in right_word)
print('same R/A route shape:', route_shape(left_word) == route_shape(right_word))
print('identical endpoint syntax:', bare(endpoint) == app(C, C))
print('left endpoint word:', left_word)
print('right endpoint word:', right_word)
