"""Independent finite sanity check; not used by Lean or the general proof."""
from itertools import permutations, product
import random

def keys(p):
    x,y=p
    return x,y,x+y,x-y

def lines(S):
    z=[set() for _ in range(4)]
    for p in S:
        for j,v in enumerate(keys(p)):
            z[j].add(v)
    return z

def hits(z,p):
    return any(v in z[j] for j,v in enumerate(keys(p)))

def instance(A,B,C):
    m=len(A)
    assert m==len(B)==len(C)
    R,S,D=[{2*a for a in v} for v in (A,B,C)]
    J=range(1,2*(3*m+1),2)
    parts=({(r,t) for r in R for t in J},
           {(t,s) for s in S for t in J},
           {(t,d-t) for d in D for t in J})
    T=set.union(*parts)
    assert len(T)==3*m*(3*m+1)
    H=max((abs(x) for x in (*A,*B,*C)),default=0)
    K=2*H+6*m+1
    N=K+3*len(T)+1
    assert all(max(map(abs,t))<=K for t in T)
    coords=range(-N,N+1)
    L=lines(T)
    Q={p for p in product(coords,repeat=2) if not hits(L,p)}
    QL=lines(Q)
    assert all(not hits(QL,p) for p in T)
    for p in product(coords,repeat=2):
        if p[0] not in R and p[1] not in S and sum(p) not in D:
            assert hits(QL,p),(A,B,C,p)
    reference=False
    for perm in permutations(B):
        solution={a+b for a,b in zip(A,perm)}==set(C)
        U={(2*a,2*b) for a,b in zip(A,perm)}
        assert U.isdisjoint(Q) and len(U)==m
        ul=lines(U)
        if solution:
            assert all(hits(QL,p) or hits(ul,p) for p in product(coords,repeat=2))
        else:
            assert any(not hits(ul,t) for t in T)
        reference |= solution
    if m<=1:
        # For m=1, test every candidate directly without imposing line constraints.
        admissible=[p for p in product(coords,repeat=2) if p not in Q and
                    all(hits(lines([p]),t) for t in T)] if m==1 else [None]
        found=False
        for p in admissible:
            ul=lines([] if p is None else [p])
            found |= all(hits(QL,x) or hits(ul,x) for x in product(coords,repeat=2))
        assert found==reference
    return (2*N+1)**2,reference

def main():
    cases=[([],[],[]),([1],[2],[3]),([1],[3],[2]),([1,4],[10,20],[11,24]),
           ([1,4],[10,20],[12,23]),([1,6,9],[20,30,45],[21,36,54])]
    rng=random.Random(2308)
    for _ in range(20):
        a=rng.sample(range(1,18),3)
        b=rng.sample(range(40,70),3)
        c=[x+y for x,y in zip(a,b)]
        if len(set(a+b+c))==9:
            cases.append((a,b,c))
            c=[c[0]+1,c[1]-1,c[2]]
            if len(set(a+b+c))==9:
                cases.append((a,b,c))
    stats=[instance(*case) for case in cases]
    print(f"{len(stats)} instances, {sum(a for a,_ in stats):,} board squares, "
          f"{sum(b for _,b in stats)} matching yes instances. All assertions passed.")
if __name__=="__main__":
    main()
