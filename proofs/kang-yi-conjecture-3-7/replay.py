"""Independent verifier: only exact metric signatures are used."""
from functools import cache
from pathlib import Path

n = 15
all_vertices = (1 << n) - 1
encoding = Path(__file__).with_name('strategy.txt').read_text()
assert len(encoding) % 7 == 0
table = {}
for i in range(0, len(encoding), 7):
    key = sum((ord(encoding[i + j]) - 65) * 32 ** j for j in range(6))
    assert key not in table
    table[key] = ord(encoding[i + 6]) - 65

def dist(x, y):
    return min((x-y) % n, (y-x) % n, 2)

different = [
    sum(1 << v for v in range(n) if dist(v, a) != dist(v, b))
    for a in range(n) for b in range(a)
]

@cache
def replay(maker, breaker, rounds):
    assert maker & breaker == 0
    assert any(maker & mask == 0 for mask in different)
    if any(breaker & mask == mask for mask in different):
        return
    if rounds == 0:
        return
    for a in range(n):
        if (maker | breaker) >> a & 1:
            continue
        m = maker | 1 << a
        c = table[(breaker << 15) + m]
        assert 0 <= c < n and not (((m | breaker) >> c) & 1)
        replay(m, breaker | 1 << c, rounds-1)

replay(0, 1, 7)
print(f'{len(table)} explicit Breaker replies; {replay.cache_info().currsize} checked states')
