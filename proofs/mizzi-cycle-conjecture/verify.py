"""Exact finite sanity checks for the orbit-parity proof. Not a proof.
Run: python verify.py. Standard library only.
"""
from math import gcd
from random import Random

rng = Random(20261128)
def v2(n):
    return (n & -n).bit_length()-1

def verify_even_cycle(m, c):
    k=len(m)
    d=[gcd(m[i],m[(i+1)%k]) for i in range(k)]
    j=(min(range(k),key=lambda i:v2(d[i]))+1)%k
    m=m[j:]+m[:j]; c=c[j:]+c[:j]; d=d[j:]+d[:j]
    e=c if sum(c)%2==0 else [a-1 for a in c]
    f=[a-1 for a in c] if sum(c)%2==0 else c
    x=[sum((-1)**i*a for i,a in enumerate(e))//2]
    for i in range(k-1): x.append(e[i]-x[-1])
    t=d[-1]//2
    y=[a+(-1)**i*t for i,a in enumerate(x)]
    for labels in (x,y):
        assert all((labels[i]+labels[(i+1)%k]-e[i])%d[i]==0 for i in range(k))
    assert all((a-b)%n!=0 for a,b,n in zip(x,y,m))
    z=[0]
    for i in range(2*k): z.append(f[i%k]-z[-1])
    assert z[-1]==z[0]
    assert len({(i%k,z[i]%m[i%k]) for i in range(2*k)})==2*k
    assert all((z[i]+z[i+1]-f[i%k])%d[i%k]==0 for i in range(2*k))

def verify_bipartite_shifts(m, colors):
    shifts=[]
    for n,color in zip(m,colors):
        power=1<<v2(n); q=n//power
        t=next(t for t in range(n) if (2*t+1)%q==0 and (t+color)%power==0)
        shifts.append(t)
    for i in range(len(m)):
        for j in range(i+1,len(m)):
            if m[i]%2 or m[j]%2 or colors[i]!=colors[j]:
                assert (shifts[i]+shifts[j]+1)%gcd(m[i],m[j])==0

def verify_odd_prime_cycle(p,k,c):
    def transport(x):
        labels=[x]
        for a in c: labels.append((a-labels[-1])%p)
        return labels
    fixed=[x for x in range(p) if transport(x)[-1]==x]
    assert len(fixed)==1
    x=next(x for x in range(p) if x!=fixed[0])
    a=transport(fixed[0]); b=transport(x); cc=transport(b[-1])
    assert cc[-1]==x
    assert all(len({a[i],b[i],cc[i]})==3 for i in range(k))

for _ in range(10000):
    k=rng.randrange(3,20,2)
    m=[2*rng.randrange(1,101) for i in range(k)]
    c=[rng.randrange(gcd(m[i],m[(i+1)%k])) for i in range(k)]
    verify_even_cycle(m,c)
    m=[rng.randrange(1,201) for i in range(k)]
    verify_bipartite_shifts(m,[rng.randrange(2) for i in m])
    p=rng.choice([3,5,7,11,13,17,19,23,29,31])
    verify_odd_prime_cycle(p,k,[rng.randrange(p) for i in range(k)])
print('PASS: 10,000 even-cycle lifts, 10,000 CRT shift cases, 10,000 prime-order reflection lifts.')
