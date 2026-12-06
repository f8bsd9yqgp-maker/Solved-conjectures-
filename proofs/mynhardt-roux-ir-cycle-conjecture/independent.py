from itertools import combinations
edge={tuple(map(int,e.split(','))) for e in open('witness.txt').read().splitlines()[1].split()}
V=set(range(12))
N={x:{x}|{y for y in V if tuple(sorted((x,y))) in edge} for x in V}
def irr(S):return all(any(N[w]&S=={x} for w in N[x]) for x in S)
msets=[]
for k in range(13):
  ss=[frozenset(s) for s in combinations(V,k) if irr(set(s))]
  print(k,len(ss))
  if ss:msets=ss
def link(s,t):
 a,b=s-t,t-s
 return len(a)==len(b)==1 and tuple(sorted(a|b)) in edge
adj={s:[t for t in msets if link(s,t)] for s in msets}
assert {len(v) for v in adj.values()}=={2}
walk=[msets[0],adj[msets[0]][0]]
while (t:=next(t for t in adj[walk[-1]] if t!=walk[-2]))!=walk[0]:walk.append(t)
assert len(set(walk))==len(msets)==16
print([sorted(s) for s in walk])
print([sum(1<<i for i in s) for s in walk])
print([sum(1<<i for i in N[v]) for v in V])
