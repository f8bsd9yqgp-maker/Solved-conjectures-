from itertools import product,combinations
import networkx as nx
from random import Random
C=list(map(int,"122000000111211112222222111022200002111202000222222111011000000111011000222222002"))
V=range(81)
E={tuple(sorted((x,3*(x%27)+z))) for x in V for z in range(3) if x!=3*(x%27)+z}
def pairs(w):
 p={x:[i for i,y in enumerate(w) if y==x] for x in V}
 return {(a,b) for a,b in combinations(V,2) if p[a][0]<p[b][0]<p[a][1]<p[b][1] or p[b][0]<p[a][0]<p[b][1]<p[a][1]}
g=nx.DiGraph()
g.add_nodes_from(range(162))
for x in V:g.add_edge(x,x+81)
for x,y in E:
 if C[x]>C[y]:x,y=y,x
 assert C[x]<C[y]
 g.add_edges_from([(x,y),(y,x+81),(x+81,y+81)])
todo=set(combinations(V,2))-E
witness=[]; rng=Random(63)
def trial(q):
 w=list(nx.lexicographical_topological_sort(q,key=lambda _:rng.random()))
 w=[x%81 for x in w]
 assert E <= pairs(w)
 return w,todo-pairs(w)
while todo:
 best=[],set()
 for _ in range(35):
  a,b=rng.choice(sorted(todo))
  for path in [(a,a+81,b,b+81),(a,b,b+81,a+81),(b,a,a+81,b+81),(b,b+81,a,a+81)]:
   q=g.copy()
   q.add_edges_from(zip(path,path[1:]))
   if nx.is_directed_acyclic_graph(q):
    w,hit=trial(q)
    if len(hit)>len(best[1]):best=w,hit
 assert best[1]
 witness.extend(best[0])
 todo -= best[1]
 print(len(todo),len(witness),flush=True)
with open('word.txt','w') as f:f.write(''.join(chr(i+33) for i in witness)+'\n')
