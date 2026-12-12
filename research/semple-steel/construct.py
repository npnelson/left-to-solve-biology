"""Construct a colouring. Root at a cherry and pass the remaining branch as
a nested pair with integer leaves. Each output fork is (stem, left, right).
"""
from functools import cache
from verify import prove, tables, parse


@cache
def data(k):
    rows = dict(tables())[k]
    return rows, prove(k, rows)


def small(tree, k):
    rows, rules = data(k)

    def assign(t):
        if isinstance(t, int):
            return 0, t
        x, y = sorted(map(assign, t), key=lambda z: z[0])
        h, recipes = rules[x[0], y[0]]
        return h, (recipes, x[1], y[1])

    def expand(t, word, mapping):
        if isinstance(t, int):
            return t
        recipes, left, right = t
        kids = []
        for kid, (name, perm) in zip((left, right), recipes[word]):
            labels = tuple(mapping[i] for i in perm) if perm else None
            kids.append(expand(kid, name, labels))
        return mapping[0], *kids

    index, plan = assign(tree)
    word = next(w for w in rows[index] if max(parse(w)[0]) <= 1)
    return expand(plan, word, tuple(range(k)))


def permute_branch(t, images):
    if isinstance(t, int):
        return t
    p, x, y = t
    return images[p], permute_branch(x, images), permute_branch(y, images)


def blocked(t):
    if isinstance(t, int):
        return set()
    return {child[0] for child in t[1:] if not isinstance(child, int)}


def large(tree, k):
    """Realise the high sets in section 4 directly."""
    C = set(range(k))

    def fit(t, H, target, stem, sibling):
        if isinstance(t, int):
            return t
        img = {t[0]: stem}
        if sibling is not None:
            src = H if sibling in target else C-H
            img[min(src - blocked(t) - {t[0]})] = sibling
        for u, v in ((H, target), (C-H, C-target)):
            x, y = sorted(u-img.keys()), sorted(v-set(img.values()))
            assert len(x) == len(y)
            img.update(zip(x, y))
        assert set(img.values()) == C
        return permute_branch(t, img)

    def go(t):
        if isinstance(t, int):
            return t, set()
        (x, A), (y, B) = sorted(map(go, t), key=lambda z: -len(z[1]))
        i, j = len(A), len(B)
        U, V = set(range(i)), set(range(k-j, k))
        both = U & V
        if i == 0:
            a = None if isinstance(x, int) else 0
            b = None if isinstance(y, int) else 1
            p = 2
        elif j == 0:
            # Keep the nonzero branch fixed, then fit the zero branch.
            U = A
            a, p = x[0], min(C-U)
            pool = U if i == k-2 else C
            b = None if isinstance(y, int) else min(pool-blocked(x)-{a, p})
        elif i+j < k:
            a, b, p = min(U), min(V), min(C-U-V)
        elif k-len(both) >= 4:
            a, b = min(U-V), min(V-U)
            p = min(C-both-{a, b})
        else:
            a, b = sorted(both)[:2]
            p = min(C-both)
        if not (i and not j):
            x = fit(x, A, U, a, b)
        y = fit(y, B, V, b, a)
        assert a not in blocked(y) and b not in blocked(x)
        out = (p, x, y)
        high = U | V | {p}
        if i+j >= k:
            high = (U & V) | {p}
        if high == C:
            high = set()
        assert len(high) == (i+j+1) % k
        assert not high or p in high
        assert len(blocked(out)-high) < k-len(high)
        return out, high

    return go(tree)[0]


def colour(tree, k):
    if not isinstance(tree, tuple) or k < 4:
        raise ValueError("Use a branch with at least two leaves and at least four colours")
    return small(tree, k) if k <= 5 else large(tree, k)
