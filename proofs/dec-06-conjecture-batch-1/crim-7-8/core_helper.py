"""Independent deterministic parity/BFS checks for the paper's word proofs."""
from collections import deque
D0=(0,2,4,6,2,9,3,8,6,11,12,9,10,15,12,12,10)
D1=(1,3,5,7,8,10,8,3,6,1,13,14,14,10,12,16,15)
D=(D0,D1)
A={0,1,3,7,9,15,16}
def f(q,w):
 for c in w:q=D[c][q]
 return q
def go(start, transitions, test):
 found={start}; Q=deque([start])
 while Q:
  x=Q.popleft()
  for b in (0,1):
   y=transitions(x,b); assert test(y,b)
   if y not in found:found.add(y);Q.append(y)
 return found
s=go((1,frozenset({0}),1),lambda x,b:(D[b][x[0]],frozenset({x[0]}|{D[b][q] for q in x[1]}),1-x[2]),
     lambda y,b:b or ((y[0] in A)==A.isdisjoint(y[1]) and (y[0] not in A or y[2]==0)))
print(len(s), 'parity-aware game transition states')
for a in range(4):
 for b in range(4):
  if (a+b)%2:continue
  s=go((1,f(f(1,[0]*a),[1])),lambda x,b:(D[b][x[0]],D[b][x[1]]),
       lambda y,c: True)
  assert all(D0[q] not in A or f(D0[t],[1]*b+[0]) in A for q,t in s)
print('all stack parity cases pass')
