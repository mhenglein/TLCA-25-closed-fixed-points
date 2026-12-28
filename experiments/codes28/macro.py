T = ('lam','a',('lam','b',('var','a')))
F = ('lam','a',('lam','b',('var','b')))
def q(n,a,b,z):
    if n == 0:
        return z
    return ('app', ('app', a, q(n-1,a,b,z)), b)
def beta_once(t):
    if t[0] == 'app' and t[1][0] == 'app' and t[1][1] == T and t[2] == F:
        return t[1][2], True
    return t, False
for n in range(1,6):
    t = q(n,T,F,('z',))
    steps = 0
    while True:
        t2, changed = beta_once(t)
        if not changed: break
        t, steps = t2, steps + 1
    print(n, 'steps=', steps, 'result=', t)
