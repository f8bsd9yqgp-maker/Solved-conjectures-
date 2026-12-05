"""Independent exact evaluation from the definition; Python standard library only."""
from itertools import permutations
from fractions import Fraction
from math import factorial
def evaluations(k, use_core):
    n = 4*k
    a = set(range(k)) | set(range(3*k,n))
    edges = [(v,v+2*k) for v in range(2*k)]
    if use_core:
        edges += [(x,y) for x in range(k) for y in range(k,2*k)]
    nb = [{y if x==v else x for x,y in edges if v in (x,y)} for v in range(n)]
    totals = [0,0]
    for p in permutations(range(n)):
        active = {v for v in range(n) if all(p[v]>p[w] for w in nb[v])}
        if active <= a: totals[0] += 2**len(active)
        if active.isdisjoint(a): totals[1] += 2**len(active)
    return tuple(Fraction(t,factorial(n)) for t in totals)
for k, expected in [(1,Fraction(7,6)),(2,Fraction(277,210))]:
    assert evaluations(k,False) == (1,1)
    assert evaluations(k,True) == (expected,expected)
    print(k,expected)
