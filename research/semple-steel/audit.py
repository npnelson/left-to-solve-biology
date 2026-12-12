"""Independent checks on the output trees. These tests are not proof premises."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import prod
from random import Random
from construct import colour


@cache
def shapes(m):
    if m == 1:
        return [None]
    out = []
    for i in range(1, m//2+1):
        if 2*i == m:
            out.extend(combinations_with_replacement(shapes(i), 2))
        else:
            out.extend((x, y) for x in shapes(i) for y in shapes(m-i))
    return out


def label(t, it):
    return next(it) if t is None else (label(t[0], it), label(t[1], it))


def shape(m, cut):
    if m == 1:
        return None
    a = cut(m)
    return shape(a, cut), shape(m-a, cut)


def check(t, n, k):
    # Each internal bag is the vector of connected component identifiers.
    load = [0]*k
    bags = [tuple((i, 0) for i in range(k))]
    leaves = {0: bags[0], 1: bags[0]}
    splits = set()

    def visit(sub, bag, parent=None):
        if isinstance(sub, int):
            assert sub not in leaves
            leaves[sub] = bag
            return 1 << sub
        c, x, y = sub
        incident = [c]+[z[0] for z in (x, y) if isinstance(z, tuple)]
        assert len(incident) == len(set(incident)) and c != parent
        load[c] += 1
        v = bag[:c]+((c, load[c]),)+bag[c+1:]
        bags.append(v)
        mask = visit(x, v, c) | visit(y, v, c)
        splits.add(mask)
        return mask

    visit(colour(t, k), bags[0])
    assert sum(load) == n-3 and max(load)-min(load) <= 1
    assert set(leaves) == set(range(n))

    def source(s):
        if isinstance(s, int):
            return 1 << s
        m = source(s[0]) | source(s[1])
        splits.remove(m)
        return m

    source(t)
    assert not splits
    parts = [{} for i in range(k)]
    for leaf, bag in leaves.items():
        for i, j in bag:
            parts[i][j] = parts[i].get(j, 0) | (1 << leaf)
    for i, states in enumerate(parts):
        assert len(states) == load[i]+1 and min(x.bit_count() for x in states.values()) >= 2

    # Global graph of actual leaf-state intersections. No branch profiles here.
    facts = set()
    for bag in leaves.values():
        facts.update(combinations(bag, 2))
    missing = {e for b in bags for e in combinations(b, 2)} - facts
    while missing:
        changed = set()
        neighbours = {}
        for i, j in facts:
            neighbours.setdefault(i, set()).add(j)
            neighbours.setdefault(j, set()).add(i)
        for a, b in missing:
            common = neighbours[a] & neighbours[b]
            if len({x[0] for x in common}) < len(common):
                changed.add((a, b))
        assert changed, (n, k, missing)
        missing -= changed
        facts |= changed
    return tuple(pair for part in parts for pair in combinations(part.values(), 2))


def rooted(mask):
    # Enumerate unordered labelled binary trees by their splits below leaf 0.
    if mask.bit_count() == 1:
        yield ()
        return
    first = mask & -mask
    rest = mask ^ first
    r = rest
    while r:
        for x in rooted(mask ^ r):
            for y in rooted(r):
                yield x+y+(mask,)
        r = (r-1) & rest


def all_displays(n):
    families = [check(label(s, iter(range(2,n))), n, k)
                for s in shapes(n-2) for k in (4, 5, 6)]
    counts = [0]*len(families)
    total = 0
    # Disjoint hulls of two states iff some edge separates their whole leaf sets.
    for splits in rooted((1 << n)-2):
        total += 1
        for idx, family in enumerate(families):
            if all(any((s & a == a and not s & b) or (s & b == b and not s & a)
                       for s in splits) for a,b in family):
                counts[idx] += 1
    assert total == prod(range(3, 2*n-4, 2)) and set(counts) == {1}
    print(n, "leaves,", len(families), "families,", total, "competitors each, all unique")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for n in range(4, 9):
        all_displays(n)
    count = 0
    for n in range(4, 14):
        for s in shapes(n-2):
            for k in range(4, 10):
                check(label(s, iter(range(2,n))), n, k)
                count += 1
    print(count, "small constructions checked by global intersection closure")
    rng = Random(1234567)
    count = 0
    for n in (14, 15, 19, 23, 27, 33, 66, 129, 258):
        for split in [lambda m:m//2, lambda m:1]+[lambda m:rng.randrange(1,m)]*6:
            t = label(shape(n-2, split), iter(range(2,n)))
            for k in (4, 5, 6, 7, 8, 9, 13):
                check(t, n, k)
                count += 1
    print(count, "larger constructions checked by global intersection closure")
