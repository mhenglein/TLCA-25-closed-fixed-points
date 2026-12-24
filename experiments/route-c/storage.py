"""Controller history and padding controls. No printer or route oracle."""
from directions import label, step, branches
from doubling import x, w, right, get
from recurrence import at, erase
from copy_patterns import fire


def length(word):
    return sum(1 + (length(s[1]) if s and s[0] in ('R', 'A') else 0)
               for s in word)


def check(k, early):
    # Fire all recursive self-applications before supplying y,h,
    # or complete each field before touching the recursive call.
    t = label(x(w))
    p = ()
    for i in range(k):
        q = p + (0, 0)
        a, b = [at(t, q+(j,))[0] for j in (0, 1)]
        for word in a, b:
            assert max(map(len, branches(word))) == i
            assert length(word) == 3*2**i-2
        t = step(t, q)
        if early:
            p += (0,)*4 + right
        else:
            t = step(step(t, p+(0,)), p)
            p += right
    if early:
        for i in range(k):
            p = right*i
            t = step(step(t, p+(0,)), p)
    # Independent unlabelled beta substitution, with the canonical order.
    y = x(w)
    for i in range(k):
        for j in [2, 1, 0]:
            y = fire(y, right*i+(0,)*j)
    assert y == erase(t)
    assert get(y, right*k+(0, 0)) == get(x(w), (0, 0))
    assert right.count(1) == 4
    return t


def budgets():
    # Even the weaker linear bound suffices at the worst possible split.
    for layers in range(20, 2001):
        for pre in range(layers+1):
            k = 1+2*max(0, layers-1-pre)
            m = 4*((2*k)//3)
            assert max(2*pre, m+10) > layers
        k = 1+2*(layers-3)
        assert 4*((2*k)//3) > layers
    # Without a bound on pre-work the general numerical implication fails.
    assert 4*((2*1)//3)+10 < 20


if __name__ == '__main__':
    for n in range(1, 9):
        assert check(n, True) == check(n, False)
    budgets()
    print('8 delayed and direct head chains agree, all splits at lengths 20..2000')
