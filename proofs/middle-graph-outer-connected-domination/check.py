from itertools import combinations

E = [(0,1),(0,2),(0,3),(1,2),(1,3),(0,4),(0,5),(4,5),(1,6),(1,7),(6,7)]
G = [set() for _ in range(8)]
M = [set() for _ in range(19)]
for i, (x,y) in enumerate(E):
    G[x].add(y); G[y].add(x)
    M[8+i] |= {x,y}
    M[x].add(8+i); M[y].add(8+i)
    for j, (a,b) in enumerate(E[:i]):
        if {x,y} & {a,b}:
            M[8+i].add(8+j); M[8+j].add(8+i)

def domination(adj, D):
    return all(v in D or (D & nbs) for v,nbs in enumerate(adj))

def connected(adj, D):
    C=set(range(len(adj)))-D
    if not C: return False
    seen={min(C)}
    q=list(seen)
    for v in q:
        for w in (adj[v] & C) - seen:
            seen.add(w); q.append(w)
    return seen==C

def verify(adj, D):
    assert len(D)==4 and domination(adj,D) and connected(adj,D)
    checked=0
    for k in range(4):
        for Q in combinations(range(len(adj)),k):
            Q=set(Q)
            assert not (domination(adj,Q) and connected(adj,Q))
            checked+=1
    return checked
assert connected(G,set()) and connected(M,set())
print("original small sets checked:",verify(G,{2,3,4,6}))
print("middle small sets checked:",verify(M,{9,12,15,18}))

def construct(r,s):
    m=r+s
    E=[(0,1),(0,2),(0,3),(1,2),(1,3)]
    D0={2,3}
    matching={1,4}
    for i in range(m):
        a,b=4+2*i,5+2*i
        hub=(i>=r)
        matching.add(len(E)+2)
        E.extend([(hub,a),(hub,b),(a,b)])
        D0.add(a)
    V=set(range(4+2*m))
    H=[set() for _ in V]
    for a,b in E:
        H[a].add(b); H[b].add(a)
    assert len(D0)==m+2 and connected(H,D0) and domination(H,D0)
    flat=[v for e in matching for v in E[e]]
    assert sorted(flat)==sorted(V)
    H=[set() for _ in V]
    for i,(a,b) in enumerate(E):
        if i not in matching:
            H[a].add(b); H[b].add(a)
    assert connected(H,set())
    return len(V),len(E)
for r,s in [(1,1),(1,8),(7,1),(8,12),(50,73)]:
    print(f"family witnesses r={r},s={s}:",construct(r,s))
