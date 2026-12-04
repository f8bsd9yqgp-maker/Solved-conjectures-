"""Small sanity checks, not part of the general proof. Python 3."""
from itertools import product

def test(r, m, M):
    V = list(product(*([range(m)] * r), range(M + 1)))
    def adj(v, w):
        return all(abs(a-b) == 1 for a,b in zip(v[:-1],w[:-1])) and (
            (v[-1] == 0) != (w[-1] == 0)
        )
    E = {(v,w) for v in V for w in V if adj(v,w)}
    assert len(V) == (M+1)*m**r
    assert len(E) == 2*M*(2*(m-1))**r
    if r:
        H = {v[1:] for v in V}
        for i in range(m-1):
            window = {v for v in V if v[0] in (i,i+1)}
            parity = lambda v: ((v[0]-i) + (v[-1] == 0)) % 2
            for b in (0,1):
                fiber = {v for v in window if parity(v) == b}
                assert len(fiber) == len(H)
                assert {v[1:] for v in fiber} == H
            assert all(parity(v)==parity(w) for v,w in E if v in window and w in window)

for r,m,M in product(range(4),range(1,5),range(5)):
    test(r,m,M)
print("80 parameter triples: vertex counts, edge counts, and window partitions passed.")
