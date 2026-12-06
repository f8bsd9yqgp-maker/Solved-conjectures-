"""Independent enumeration by horizontal Catalan words and shuffle masks."""
from collections import Counter
from itertools import combinations
from math import comb

def horizontal(r, l, h=0):
    if r == l == 0:
        yield ''
    if r > 0:
        yield from ('R' + w for w in horizontal(r-1,l,h+1))
    if l and h:
        yield from ('L' + w for w in horizontal(r,l-1,h-1))

def counts(v, r, l):
    a,b = Counter(),Counter()
    for h in horizontal(r,l):
        for slots in combinations(range(len(v)+len(h)),len(v)):
            indices = set(slots)
            i,j = iter(v),iter(h)
            w = ''.join(next(i) if k in indices else next(j) for k in range(len(v)+len(h)))
            x,y = w.count('UL'),w.count('RD')
            a[x+y] += 1
            b[abs(x-y)] += 1
    return a,b

def ordinary(freq):
    return [freq[k] for k in range(max(freq)+1)]

def shifted(freq):
    return [sum(value * comb(n,k) * (-1)**(n-k) for n,value in freq.items() if n>=k)
            for k in range(max(freq)+1)]

for r,l,vertical in ((3,1,('UDUDUDUUUUU','UDUDUUDUUUU')), (5,5,('UDUDUDU','UUUUDDD'))):
    for v in vertical:
        for freq in counts(v,r,l):
            print(r,l,v,ordinary(freq),shifted(freq))
