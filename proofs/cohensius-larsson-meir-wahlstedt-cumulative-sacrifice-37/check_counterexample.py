S=(5,9,20,22)
v=[0]*40
def choices(x):
    return {s:s-v[x-s] for s in S if s<=x}
for x in range(40):
    v[x]=max(choices(x).values(),default=0)
x=39
moves=[]
sacrifices=[[],[]]
while opts:=choices(x):
    best=[s for s,r in opts.items() if r==v[x]]
    assert len(best)==1
    s=best[0]
    print(x,opts,"unique optimum",s)
    gap=max(opts)-s
    if gap:
        sacrifices[len(moves)%2].append(gap)
    moves.append(s)
    x-=s
assert moves==[20,5,9,5] and sacrifices==[[2],[4]]
