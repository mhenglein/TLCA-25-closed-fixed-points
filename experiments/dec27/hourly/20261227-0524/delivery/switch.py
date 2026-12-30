"""Finite shape check for the preloaded earlier-print switch.

This checks syntax only. Fixedness is the ordinary congruence fact
F(x)=beta x => F^k(x)=beta x.
"""

def F(key, child):
    return ("F", key, child)

def iterate(key, n, child):
    for _ in range(n):
        child = F(key, child)
    return child

e = ("e",)
xw = ("xw",)
r, w = 3, 11
xr = iterate(e, w-r, xw)
earlier = iterate(e, r+1, xr)
target = iterate(e, w+1, xw)
assert earlier == target
assert len(earlier) == len(target)
print({"r": r, "w": w, "preloaded": w-r, "roots": w+1, "same_syntax": earlier == target})
