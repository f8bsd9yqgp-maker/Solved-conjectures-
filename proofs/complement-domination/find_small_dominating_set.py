"""Find a ≤ floor(sqrt(n))-vertex dominating set on one side of (G, complement)."""
from itertools import combinations
from math import isqrt


def _result(adj, audit=False):
    n = len(adj)
    if not n:
        return False, []
    blocks = [[v] for v in range(n)]
    owner = list(range(n))

    def universal(x, block):
        return all(x == y or adj[x][y] for y in block)

    def potential():
        return (n + 1) * (n - sum(bool(a) for a in blocks)) + sum(
            universal(x, a) for a in blocks for x in a)

    for _ in range(n * n):
        witness = next(((i, x) for i, a in enumerate(blocks) if a
                        for x in range(n) if owner[x] != i and
                        all(adj[x][y] for y in a)), None)
        if witness is None:
            nonempty = [a for a in blocks if a]
            if len(nonempty) <= isqrt(n):
                return False, [next(x for x in a if universal(x, a))
                               for a in nonempty]
            return True, min(nonempty, key=len).copy()

        if audit:
            old = potential()
        i, x = witness
        j = owner[x]
        if universal(x, blocks[j]):
            for y in blocks[j]:
                owner[y] = i
            blocks[i].extend(blocks[j])
            blocks[j] = []
        else:
            blocks[j].remove(x)
            blocks[i].append(x)
            owner[x] = i
        if audit:
            assert potential() > old
            assert all(not a or any(universal(y, a) for y in a) for a in blocks)
            assert sorted(x for a in blocks for x in a) == list(range(n))
            assert all(owner[y] == i for i, a in enumerate(blocks) for y in a)

    raise AssertionError("The partition potential bounds the number of iterations.")


def find_small_dominating_set(adj):
    """adj is a symmetric, zero-diagonal Boolean adjacency matrix.

    Returns (in_complement, vertices), with a certificate on the flagged side.
    """
    return _result(adj)


def self_test(max_n=6):
    checked = 0
    for n in range(max_n + 1):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            adj = [[False] * n for _ in range(n)]
            for bit, (u, v) in enumerate(edges):
                adj[u][v] = adj[v][u] = bool((mask >> bit) & 1)
            complement, d = _result(adj, audit=True)
            assert len(set(d)) == len(d) <= isqrt(n)
            assert all(v in d or any(adj[v][u] != complement for u in d)
                       for v in range(n))
            checked += 1
    print(f"All {checked:,} labeled graphs on 0–{max_n} vertices passed.")


if __name__ == "__main__":
    self_test()
