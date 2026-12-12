"""Verify the finite induction using only the Python standard library."""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path


def parse(word):
    digits, holes = word.split("-")
    load = tuple(map(int, digits))
    assert min(load) == 0 and len(holes) % 2 == 0
    missing = frozenset((int(i), int(j)) for i, j in zip(holes[::2], holes[1::2]))
    assert all(0 <= i < j < len(load) for i, j in missing)
    return load, missing


def pair(i, j):
    return (min(i, j), max(i, j))


@cache
def pairs(k):
    return frozenset(combinations(range(k), 2))


@cache
def shared(k, a):
    return frozenset(e for e in pairs(k) if a not in e)


@cache
def choices(k, row):
    # Index all relabelled profiles by their exact load. The new stem is 0.
    out = {}
    if row is None:
        return {(0,) * k: [(None, None, None, None)]}
    for word in row:
        load, holes = parse(word)
        for perm in permutations(range(k)):
            if perm[0] == 0:
                continue
            counts = [0] * k
            for i in range(k):
                counts[perm[i]] = load[i]
            known = pairs(k) - {pair(perm[i], perm[j]) for i, j in holes}
            group = out.setdefault(tuple(counts), {})
            group[perm[0], known] = (perm[0], known, word, perm)
    return {key: list(group.values()) for key, group in out.items()}


@cache
def force(k, a, A, b, B, exterior):
    # Facts at the new vertex, with either no input or all shared pairs from above.
    if a is None or b is None:
        return pairs(k)
    here = set(shared(k, 0)) if exterior else set()
    while True:
        old = len(here)
        for t, base in ((a, A), (b, B)):
            common = shared(k, t)
            there = pairs(k) if common <= here else base
            here.update(there & common)
            # Two distinct t-states each meet both the i- and j-state.
            neighbours = [i for i in range(k) if i != t and
                          pair(i, t) in here and pair(i, t) in there]
            here.update(combinations(neighbours, 2))
        if len(here) == old:
            return frozenset(here)


def witness(k, left, right, target):
    want, omit = parse(target)
    R = choices(k, right)
    for u, options in choices(k, left).items():
        # want plus a common offset equals u + v + one cut of colour 0.
        raw = tuple(want[i] - u[i] - int(i == 0) for i in range(k))
        v = tuple(x - min(raw) for x in raw)
        if v not in R:
            continue
        for a, A, x, s in options:
            for b, B, y, t in R[v]:
                if a is not None and a == b:
                    continue
                if not pairs(k) - omit <= force(k, a, A, b, B, False):
                    continue
                if force(k, a, A, b, B, True) == pairs(k):
                    return (x, s), (y, t)


def prove(k, rows):
    # The row with index 0 denotes a single uncoloured pendant edge.
    assert rows[0] is None
    for row in rows[1:]:
        assert row and all(len(parse(w)[0]) == k for w in row)
        assert any(max(parse(w)[0]) <= 1 for w in row)
    rules = {}
    for i, j in combinations_with_replacement(range(len(rows)), 2):
        for h, row in enumerate(rows[1:], 1):
            recipes = {}
            for word in row:
                proof = witness(k, rows[i], rows[j], word)
                if not proof:
                    break
                recipes[word] = proof
            else:
                rules[i, j] = h, recipes
                break
        else:
            raise ValueError(f"No rule for k={k}, child classes {i},{j}")
    return rules


def tables():
    groups = Path(__file__).with_name("profiles.txt").read_text().strip().split("\n\n")
    assert len(groups) == 2
    for k, group in enumerate(groups, 4):
        yield k, [None] + [tuple(row.split()) for row in group.splitlines()]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for k, rows in tables():
        rules = prove(k, rows)
        print(k, "colours,", len(rows)-1, "rows,", len(rules), "joins,",
              sum(len(v) for h, v in rules.values()), "recipes", flush=True)
