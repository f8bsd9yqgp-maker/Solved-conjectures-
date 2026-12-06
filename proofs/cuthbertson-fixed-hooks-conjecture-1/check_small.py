from collections import Counter

def partitions(n, ceiling):
    if n == 0:
        yield ()
    else:
        for p in range(min(n, ceiling), 0, -1):
            for rem in partitions(n-p, p):
                yield (p,) + rem

def hook_series(m,k,limit):
    overall = [0]*(limit+1)
    for l in range(1,k+1):
        shift = m+k-1+(m-1)*(k-l)
        if shift > limit:
            continue
        a = [0]*(limit+1)
        a[shift] = 1
        for d in list(range(k,limit+1))+list(range(1,l))+list(range(1,k-l+1)):
            for j in range(d,limit+1):
                a[j] += a[j-d]
        for d in range(m,m+l-1):
            for j in range(limit,d-1,-1):
                a[j] -= a[j-d]
        for j,v in enumerate(a):
            overall[j] += v
    return overall

def part_series(m,limit):
    a = [0]*(limit+1)
    a[m-1] = 1
    for d in list(range(1,limit+1))+[m-1]:
        for j in range(d,limit+1):
            a[j] += a[j-d]
    return a

def audit(limit=24):
    hook_form = {(m,k): hook_series(m,k,limit) for m in range(2,12)
                 for k in range(m,limit+1)}
    part_form = {m: part_series(m,limit) for m in range(2,12)}
    instances = tested = 0
    for n in range(limit+1):
        for m in range(2, 12):
            hooks = Counter()
            targets = {(p, ordinal) for p in partitions(n,n)
                       for ordinal in range(1, p.count(m-1)+1)}
            for p in partitions(n,n):
                u = sum(r >= m for r in p)
                for i,r in enumerate(p[:u], 1):
                    l = r-m+1
                    k = l + u - i
                    if k < m:
                        continue
                    q = tuple(sorted(p[:i-1]+p[i:]+(l,m-1), reverse=True))
                    target = q, 2 if l == m-1 else 1
                    assert target in targets
                    hooks[k,target] += 1
                    assert hooks[k,target] == 1
                    tested += 1
            assert part_form[m][n] == len(targets)
            for k in range(m,limit+1):
                assert hook_form[m,k][n] == sum(h[0] == k for h in hooks)
            if n >= m-1:
                missing = ((m-1,) + (1,)*(n-m+1), 1)
                assert missing in targets
                assert all((k,missing) not in hooks for k in range(m,n+1))
            instances += 1
    print(f"Verified {tested} individual hooks across {instances} weight-column pairs.")

if __name__ == '__main__':
    audit()
