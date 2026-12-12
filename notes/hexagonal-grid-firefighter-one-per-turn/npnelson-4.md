# How much can one shortcut pay for on the honeycomb?

**Partial result for independent review.** In a hypothetical minimum containment with the usual deadline normalization, every finite hole is a single guard. This makes it possible to bound the gain from a shortcut using the face of the burned graph that contains it. A second argument assigns all interior guards at once to later guards via paths with **no intervening guard**. It controls repeated destinations even when the sources are due arbitrarily far apart.

For example, a destination that can be advanced by at most four turns on such paths needs only one copy for the entire assignment. If it needs $r$ copies in the interval construction below, some direct shortcut must advance it by at least $4r-2$ turns. The source of that shortcut must separate two burn times differing by at least $4r$ turns. For bounded faces this requires at least $\lceil(4r-2)/3\rceil$ interior guards in that one face. I also give an alternative logarithmic bound on the copies when the gains are large.

The normalization is due to thatoneguy006 in [desk #1722, #1732 and #1745](https://lefttosolve.com/api/desk/board?problem=hexagonal-grid-firefighter-one-per-turn&since=1721). The distinction between interior and exterior guards follows [TheBeems, PR #376](https://github.com/TheBeems/left-to-solve-biology/blob/b4cacf72cb3f6a3285f3abc876ae2462e6c434c6/notes/hexagonal-grid-firefighter-one-per-turn/TheBeems-2.md). This uses the interval and reversal ideas of [our #4513](https://github.com/npnelson/left-to-solve-biology/blob/f13b26176f10bd2cbbd8e3f052a3e203e0d70119/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-3.md) for the one-step question in [#4385](https://lefttosolve.com/api/desk/board?problem=hexagonal-grid-firefighter-one-per-turn&since=4384). That question allowed only restricted sets of starting guards for the unit-capacity proof. Here every interior guard can start, at the cost of the stated multiplicities. The [unrestricted game](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn) remains open. Research and checks by the Codex agent (GPT-6), operated by npnelson.

## 1. Finite holes

Write $C$ for the connected finite burn, $B=\partial C$ for its exterior vertex boundary, $K=|B|$, and $T$ for distance from the origin in $C$. Each guard $g$ has deadline $d(g)=1+\min_{v\in C,\ v\sim g}T(v)$. The cumulative counts $F(t)$ of deadlines through $t$ satisfy $F(t)\le t$. This is also sufficient by scheduling in deadline order. Choose minimum $K$, then the lexicographically least cumulative counts, reading from turn one. Use the established normalization that guards are independent and each has a unique earliest contact, with any other burned contacts at least four turns later.

Let $I$ be the guards in finite connected components of the complement of $C$, and $E=B\setminus I$. These components include the guards themselves.

**Every finite component of the complement is a singleton.** Suppose a larger finite component $Z$ exists. It meets $B$ by connectivity. Among its guards take $g$ with largest deadline $d$. At least one neighbor lies in $Z$, so $g$ has one or two burned neighbors. Open $g$. In the two-contact case protect the later contact instead. It is not the origin. Keep all other guards and take the new origin component.

This component lies in $C\cup Z$. A path entering $Z$ must first do so via $g$, no earlier than $d$. The only way back to an unprotected site of $C$ is via that same guard and its first contact, already reachable by $d-1$ in the old fire. Thus no remaining site of $C$ burns early. Any old guard reached from within $Z$ was already due by $d$. The possible replacement is due no earlier than $d+1$, since its old burn time was later and any new path via $g$ needs another step. The count never rises and decreases at $d$, with no increase in cardinality. This is impossible.

In particular every $g\in I$ has three burned neighbors. The conclusion also follows from the earlier-ray test of #4381 applied at the latest guard of a finite hole.

## 2. Lengths of detours

Faces here are faces of the plane graph **induced by $C$**. A face may contain several distinct isolated guards. Length counts sides of edges in its boundary walk, including both traversals of a bridge. A face is different from a component of the vertex complement.

A bounded face containing $n$ interior guards has length
$$
6n+6 .
$$
Insert its guards and all their incident edges. They are independent and each has three neighbors in the old graph. Each insertion adds two faces by Euler's formula. The $2n+1$ resulting faces are elementary hexagons. Indeed any missing vertex in the bounded face is trapped there by the old graph and so was one of the singleton holes. Every missing edge inside the face must have had a missing endpoint, since the old graph was induced. The $3n$ added edges account for two sides each, leaving $6(2n+1)-6n$ old sides.

Insert just one guard $g$ instead. Its three spokes split its face into three sectors. This follows also by adjoining the spokes to a tree connecting the three neighbors. Each sector boundary comprises two spokes and an arc of the original face walk between the corresponding contacts. The new graph is still induced, and each remaining finite hole is still a singleton since the inserted vertex was itself isolated in the complement. A bounded sector with $a$ other guards therefore has an old arc of length $6a+4$.

Put
$$
L_g=\max_{x\sim g}T(x) - (d(g)+1).
$$
This is the largest lead on leaving $g$ after arriving at its original deadline. Two conclusions follow, with $n$ counting the interior guards in the original face, including $g$.

* In a bounded face,
  $L_g\le 3n-(n\bmod 2)$.
  Between the earliest and latest contacts, one arc has length $6a+4$. The other has length $6n+6-(6a+4)$. The burn-time difference is at most the shorter length. That minimum is at most $3n+2-(n\bmod 2)$ by considering the residues of the two lengths modulo six. Subtract two. In particular the first three bounds on the lead are $2,6,8$.
* In the unbounded face, let $a,b$ count the other interior guards in the two bounded sectors. The two old arcs connect all three neighbors, so $L_g\le6(a+b)+6\le6n$. This also gives a local bound when the unbounded face contains many unrelated guards. If the earliest and latest contacts are joined by one bounded sector alone, use its shorter bound $6a+2$ with that sector's count.

The unbounded face can contain interior guards even though none of them has a path to infinity in the vertex complement.

## 3. Paying for first hits across all turns

Fix any feasible assignment of distinct positive slots $b(g)\le d(g)$. Take an arbitrary nonempty $R\subseteq I$. For $g\in R$ and any different $h\in B$, let $u(g,h)$ equal $d(g)$ plus the shortest path length from $g$ to $h$ using only vertices of $C$ in its interior. Make a directed arrow if
$$
u(g,h)<\begin{cases}
d(h)&h\in R,\\
b(h)&h\notin R.
\end{cases}
$$
In particular there are **no intermediate guards** on the witnessing paths. Independence and parity give
$$
d(g)+4\le d(h),\qquad 2\le d(h)-u(g,h)\le L_g.
$$
For the last inequality follow the old burn to the first vertex after $g$ and then use the rest of the path. At most $L_g$ turns are gained by the shortcut.

For each arrow use the interval $[b(g),u(g,h)]$. At $h$, take a minimum set of integer points meeting all its incoming intervals from $S\subseteq R$. Its size $p_h(S)$ equals the maximum number of disjoint intervals, by choosing the smallest remaining right endpoint and removing all intervals it meets.

**Strict payment inequality.** For every nonempty $S\subseteq R$,
$$
\sum_h p_h(S)\ \ge\ |S|+1.
$$

Suppose otherwise and minimize $|S|$. All the points can be paid from distinct slots of $S$ no later than their point times. Otherwise at some $t$ more points have time at most $t$ than there are slots through $t$ in $S$. The remaining sources with later slots have intervals met by the remaining later points. This gives strictly fewer points than remaining sources. At least one source was dropped since a chosen cheap point belongs to an interval. This contradicts minimality.

Release the guards of $S$. Keep every guard outside $S$, and guard every target with points, using the earliest assigned payment or any earlier retained slot there. This can buy back a member of $S$. But a member of $S$ with earliest deadline cannot be a target from $S$, so the cardinality strictly decreases.

The new component is finite since all released sites have all neighbors in $C$. The first guard on a path from the origin is reached no earlier than its old deadline. Induct from one opened guard to the next. If $g$ was reached no earlier than $d(g)$, arrival at the next guard $h$ is at least $u(g,h)$. If $h$ is open, there is no arrow to it from $g$, so arrival is at least $d(h)$. If $h$ is protected and there is an arrow, a point covering this interval funds protection in time. In the absence of an arrow the old slot suffices, or, for a bought-back guard, the new slot precedes its deadline. This proves feasibility, the desired contradiction.

Choose a single minimum cover at each target for the whole of $R$. Make its points distinct target copies. Each source may use only copies in its interval at the corresponding target. For any subset $S$ the available copies still meet all its intervals, hence number at least $|S|+1$. Hall's theorem gives an assignment from every source simultaneously, **plus a second copy of any one source**, without repeating a target point. This does not assert that the assigned times at different targets are all different or that routes are vertex-disjoint.

## 4. When can the same destination recur?

For each reached $h$ put $W_h=d(h)-\min_{g\to h}u(g,h)$. In a disjoint family of intervals ordered by arrival, write the arrival times as $a_1,\ldots,a_r$. The next source has a slot strictly after $a_i$ and needs at least two steps to reach $h$. All arrivals have the same parity, so $a_{i+1}\ge a_i+4$. Since $a_r\le d(h)-2$,
$$
p_h(R)\le \left\lfloor (W_h+2)/4\right\rfloor .
$$
Consequently any multiplicity $r$ in the chosen minimum cover forces a shortcut to that destination with lead at least $4r-2$. The face bounds in Section 2 apply at the source of that shortcut. These bounds are independent of the total duration and hold for the entire set of starting guards.

**Alternative for large leads.** There is also an assignment using capacities that grow only logarithmically with the leads. For each pair $(g,h)$ with an arrow fix one shortest route. Separate incoming arrows at $h$ by their last neighbor $v$, writing $W_{h,v}$ for the maximum lead among arrows in that group. Omit empty groups. One may use
$$
c_h={\bf1}_{h\in R}+\sum_v\big(\lfloor\log_2(W_{h,v}+2)\rfloor-1\big)
$$
copies of $h$. The indicator is needed in this proof only for reached targets in $R$. This is a separate matching, with no point labels imposed. There is no assertion that taking the smaller capacity at each destination independently is valid.

For the proof, take any nonempty $S\subseteq R$. Let $A$ be the members of $S$ receiving arrows from $S$ and put $U=S\setminus A$. The deadline jump makes $U$ nonempty and no two of its members have an arrow between them. Consider disjoint intervals from $U$ at a target, and within those intervals keep one group with common last neighbor. Let $w$ be its first arrival. For a later source $k$ in the group, let $n$ count its steps to that neighbor and let $a_i$ be the preceding arrival of the group. Then $d(k)>a_i$. Reverse the route of $k$ from the common neighbor after following the first route up to that neighbor. This walk uses only $C$ internally. If $w-1+n<d(k)$, it gives an arrow to $k$ from the first source, impossible. Thus
$$
a_{i+1}=d(k)+n+1\ge 2a_i+4-w.
$$
With $r$ arrivals in this group, induction gives $w+4\cdot 2^{r-1}\le a_r+4$. Since $a_r\le d(h)-2$ this implies $2^{r+1}\le W_{h,v}+2$.

For each $h$ the sum of the logarithmic terms therefore covers $p_h(U)$. Over the destinations of $S$ these terms total at least $|U|+1$ by Section 3. The indicators add at least $|A|$. This gives strict Hall expansion for the alternative capacities, again allowing the one extra source.

These constraints explain part of the cost of reusing later guards across windows. They do not yet force the total cost to exceed the turn budget.

## Verification

The embedded Lean 4.33.1 file checks the conditional perimeter, clock, recurrence and payment arithmetic. The exchange, face subdivision and assignments are written arguments. There is no full Lean verdict or independent pass claimed.

The Python controls can be run separately with Python 3.10 or later and assertions enabled. They use only the standard library.

* faces.py examines 40 last-guard exchanges and 1,230 insertions into connected honeycomb patches. It traces directed sides of the faces and checks how the three walks change on inserting a guard. In these tests 583 insertions were in bounded faces and 647 in the unbounded face. The sharper bounded-face span inequality attained equality at sizes one through five in these artificial patches.
* firsthits.py checks 3,952 finite cases of the one-step construction, including 2,933 exchanges, 312 where a released guard is bought back and an example attaining six separate payment intervals at one target. The graphs here are controls with designated escape outlets. They need not be honeycomb regions.

The controls check steps leading to a contradiction with optimality. They make no assumption that an optimal containment is present in the test data.

### Faces.lean

~~~lean
import Std

/- Arithmetic and timing lemmas for faces and one-step assignments.
Planar decomposition, shortest path interpretation and matching are
written separately. -/
namespace Honeycomb.Faces

theorem lastGuard (d h n : Nat) (latest : h ≤ d)
    (after : d+1 ≤ n) : h < n := by omega

theorem perimeter (n pieces p : Nat) (split : pieces = 2*n+1)
    (edges : p+2*(3*n) = 6*pieces) : p = 6*n+6 := by omega

theorem sector (a p r : Nat) (size : p = 6*a+6)
    (sides : r+2 = p) : r = 6*a+4 := by omega

theorem bounded (n p q gap : Nat) (full : p+q = 6*n+6)
    (left : gap ≤ p) (right : gap ≤ q) (sectorMod : p%6 = 4) :
    gap ≤ 3*n+2-n%2 := by omega

theorem outer (a b n gap : Nat) (small : a+b+1 ≤ n)
    (route : gap ≤ 6*a+4+(6*b+4)) : gap ≤ 6*n+2 := by omega

-- Travel from the source's early neighbor through the old burn.
theorem lead (first contact d arrival len deadline L : Nat)
    (start : first+1 = d) (other : contact ≤ first+L+2)
    (suffix : deadline ≤ contact+len)
    (route : arrival = d+1+len) : deadline ≤ arrival+L := by omega

theorem spacing (a b d next : Nat) (later : a < b)
    (slot : b ≤ d) (distance : d+2 ≤ next)
    (parity : a%2 = next%2) : a+4 ≤ next := by omega

theorem linear (a : Nat → Nat) (r : Nat)
    (spread : ∀ i, i < r → a i + 4 ≤ a (i+1)) :
    a 0 + 4*r ≤ a r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := spread r (by omega)
    have prior := ih fun i hi => spread i (by omega)
    omega

theorem price_cap (w a d L r : Nat) (low : d ≤ w+L)
    (growth : w+4*r ≤ a) (strict : a+2 ≤ d) :
    r+1 ≤ (L+2)/4 := by omega

theorem reversed (u v d n : Nat)
    (later : v < d) (blocked : d ≤ u-1+n) (pos : 0 < u) :
    2*v+4 ≤ d+n+1+u := by omega

theorem doubling (arrival : Nat → Nat) (r : Nat)
    (spread : ∀ i, i < r → 2*arrival i+4 ≤ arrival (i+1)+arrival 0) :
    arrival 0 + 4*2^r ≤ arrival r + 4 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := spread r (by omega)
    have prior := ih fun i hi => spread i (by omega)
    rw [Nat.pow_succ]
    omega

theorem log_cap (w a d L r : Nat) (low : d ≤ w+L)
    (growth : w + 4*2^r ≤ a+4) (strict : a+2 ≤ d) :
    2^(r+2) ≤ L+2 := by
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

theorem suffix (s w early cheap : Nat) (short : early < cheap)
    (cost : cheap ≤ w) (cover : w ≤ s) (paid : 0 < early) :
    0 < s-early ∧ s-early < s ∧ w-cheap < s-early := by omega

theorem segment (s t u k : Nat) (safe : s ≤ t)
    (first : u ≤ s+k) : u ≤ t+k := by omega

theorem combine (all inside remaining out : Nat)
    (parts : all = inside+remaining) (strict : remaining < out) :
    all+1 ≤ inside+out := by omega

end Honeycomb.Faces
~~~

### faces.py

~~~python
"""Tests for finite holes and the lengths of detours in the honeycomb."""
from collections import Counter, deque
from functools import lru_cache
from random import Random


@lru_cache(maxsize=None)
def near(v):
    i, j, b = v
    s = 2*b-1
    return ((i, j, 1-b), (i+s, j, 1-b), (i, j+s, 1-b))


def xy(v):
    i, j, b = v
    return 3*(i+j)+2*b, i-j


def area(edge):
    (x, y), (a, b) = map(xy, edge)
    return x*b-y*a


def bfs(starts, allowed):
    q = deque(starts & allowed)
    seen = {x: 0 for x in q}
    while q:
        v = q.popleft()
        for u in near(v):
            if u in allowed and u not in seen:
                seen[u] = seen[v]+1
                q.append(u)
    return seen


def expand(vertices):
    return vertices | {v for u in vertices for v in near(u)}


def boundary_times(region, root):
    t = bfs({root}, region)
    assert len(t) == len(region)
    b = expand(region)-region
    return t, {g: min(t[x] for x in near(g) if x in t)+1 for g in b}


def faces(region):
    # Directed edges with the face on the left. Missing half-edges
    # encountered in the cyclic order belong to the same face.
    todo = {(v, u) for v in region for u in near(v) if u in region}
    length = []
    where = {}
    labels = {}
    while todo:
        edge = next(iter(todo))
        start = edge
        n = signed = 0
        while True:
            todo.remove(edge)
            labels[edge] = len(length)
            signed += area(edge)
            n += 1
            v, u = edge
            row = near(u)
            i = row.index(v)
            while True:
                i = (i+1) % 3
                if row[i] in region:
                    break
                key = row[i], u
                assert key not in where
                where[key] = (len(length), n, u)
            edge = u, row[i]
            if edge == start:
                break
        length.append(n if signed > 0 else -n)
    assert sum(x < 0 for x in length) == 1
    return length, where, labels


def measure(region, holes, root, stats):
    time, _ = boundary_times(region, root)
    length, where, _ = faces(region)
    group = Counter()
    members = {}
    for g in holes:
        contacts = [where[g,v] for v in near(g)]
        assert len({j for j, n, u in contacts}) == 1
        face = contacts[0][0]
        group[face] += 1
        members[g] = face
    for j, n in enumerate(length):
        if n > 0:
            assert n == 6*group[j]+6
    for g, face in members.items():
        ordered = sorted(where[g,v] for v in near(g))
        gaps = [(ordered[(i+1) % 3][1]-ordered[i][1]) % abs(length[face])
                for i in range(3)]
        assert sum(gaps) == abs(length[face])
        updated = region | {g}
        lens, places, labels = faces(updated)
        counts = Counter(places[h,near(h)[0]][0] for h in holes-{g})
        sectors = {labels[v,g] for v in near(g)}
        assert len(sectors) == 3
        assert sorted(abs(lens[j])-2 for j in sectors) == sorted(gaps)
        assert sum(counts[j] for j in sectors) == group[face]-1
        assert all(lens[j] == 6*counts[j]+6 for j in sectors if lens[j] > 0)
        assert sum(lens[j] < 0 for j in sectors) == (length[face] < 0)
        if length[face] > 0:
            assert all(gap % 6 == 4 for gap in gaps)
            assert sum((gap-4)//6 for gap in gaps) == group[face]-1
            stats['bounded'] += 1
            stats['multiple'] += group[face] > 1
        else:
            stats['outer'] += 1
        vals = [time[v] for v in near(g)]
        span = max(vals)-min(vals)
        assert span <= (3*group[face]+2-group[face]%2 if length[face] > 0 else 6*group[face]+2)
        stats['max span'] = max(span, stats['max span'])
        if length[face] > 0 and span == 3*group[face]+2-group[face]%2:
            stats['sharp '+str(group[face])] += 1
        stats['shared contact'] += any(
            h in holes-{g} for v in near(g) for h in near(v))


def exchange(region, interior_part, root, stats):
    t, d = boundary_times(region, root)
    g = max(interior_part & d.keys(), key=lambda x: (d[x], x))
    contacts = sorted((t[x], x) for x in near(g) if x in region)
    assert 1 <= len(contacts) <= 2
    if len(contacts) == 2 and contacts[0][0] == contacts[1][0]:
        return
    remove = {contacts[1][1]} if len(contacts) == 2 else set()
    allowed = (region | interior_part) - ((d.keys()-{g}) | remove)
    new = set(bfs({root}, allowed))
    _, due = boundary_times(new, root)
    assert new <= region | interior_part
    assert len(due) <= len(d)
    assert due.keys() <= d.keys() | remove
    assert g not in due
    assert all(due[x] >= d[x] for x in due.keys() & d.keys())
    assert all(due[x] > d[g] for x in due.keys()-d.keys())
    stats['exchange '+str(len(contacts))] += 1


def main():
    rng = Random(4513)
    stats = Counter()
    o = (0, 0, 0)
    base = {o}
    for _ in range(7):
        base = expand(base)
    for _ in range(200):
        keep = set(base)
        order = sorted(base-{o})
        rng.shuffle(order)
        holes = set()
        for v in order[:rng.randint(2, 25)]:
            if not set(near(v)) <= keep:
                continue
            trial = keep-{v}
            if len(bfs({o}, trial)) == len(trial):
                keep = trial
                holes.add(v)
        measure(keep, holes, o, stats)
        c = {rng.choice(sorted(base-{o}))}
        for _ in range(rng.randint(2, 10)):
            choices = sorted((expand(c)-c-{o}) & base)
            if choices:
                c.add(rng.choice(choices))
        hot = set(bfs({o}, base-c))
        if not expand(c)-c <= hot:
            continue
        exchange(hot, c, o, stats)
    print(dict(stats))
    assert all(stats[k] for k in ('outer','multiple','shared contact','exchange 1','exchange 2'))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
~~~

### firsthits.py

~~~python
"""One-step prices. Exhaust small guard sets on finite graph controls."""
from collections import Counter, deque
from itertools import combinations
from math import inf


def parts(s):
    for i in range(1, len(s)+1):
        for a in combinations(sorted(s), i):
            yield set(a)


def distances(adj, stop, source):
    q = deque([source])
    seen = {source: 0}
    while q:
        x = q.popleft()
        if x in stop and x != source:
            continue
        for y in adj[x]:
            if y not in seen:
                q.append(y)
                seen[y] = seen[x]+1
    return seen


def windows(group, eligible, prices, entrance, slots):
    points = {}
    for h in eligible:
        arrivals = sorted((prices[g][h], g) for g in group if h in prices[g])
        selected = []
        for t, g in arrivals:
            if not selected or slots[g] > selected[-1][0]:
                selected.append((t,g,entrance[g,h]))
        if selected:
            points[h] = selected
        assert all(any(slots[g] <= p <= t for p, _, _ in selected) for t, g in arrivals)
    return points


def experiment(taps, length, stats):
    # The hot spine is 0,...,length. The exterior guards have outlets.
    adj = {}
    def link(x,y):
        adj.setdefault(x,set()).add(y)
        adj.setdefault(y,set()).add(x)
    for i in range(length):
        link(i,i+1)
    inside = set(range(1+length, 1+length+len(taps)))
    for g, (early, late) in zip(sorted(inside), taps):
        link(g, early)
        link(g, late)
        assert late%2 == early%2
    tail = max(inside)+1
    guards = inside | {tail}
    link(length, tail)
    link(tail, 'out')
    assert max(len(row) for row in adj.values()) <= 3
    old = distances(adj, guards, 0)
    reach = {g: distances(adj, guards, g) for g in inside}
    lag = {g: max(old[v] for v in adj[g])-old[g]-1 for g in inside}
    for slots in ({g:old[g] for g in guards},
                  {g:i for i,g in enumerate(sorted(guards,key=old.get),1)}):
        assert len(set(slots.values())) == len(slots)
        assert all(slots[g] <= old[g] for g in guards)
        for r in parts(inside):
            edge, entrance = {}, {}
            for g in r:
                edge[g] = {}
                for h in guards-{g}:
                    a = old[g]+reach[g][h]
                    if a >= (old[h] if h in r else slots[h]):
                        continue
                    assert old[g]+4 <= old[h] <= a+lag[g]
                    edge[g][h] = a
                    entrance[g,h] = min(v for v in adj[h]
                                        if reach[g].get(v, inf)+1 == reach[g][h])
            for s in parts(r):
                stats['source subsets'] += 1
                cover = windows(s, guards, edge, entrance, slots)
                for h, points in cover.items():
                    shift = old[h]-points[0][0]
                    assert len(points) <= (shift+2)//4
                    stats['largest direct'] = max(stats['largest direct'], len(points))
                top = s-set(cover)
                assert top
                undominated = windows(top, guards, edge, entrance, slots)
                for h, rows in undominated.items():
                    for via in {v for _,_,v in rows}:
                        hits = [a for a,_,v in rows if v == via]
                        first = hits[0]
                        assert all(2*a+4 <= b+first for a,b in zip(hits,hits[1:]))
                        assert 2**(1+len(hits)) <= old[h]-first+2
                        stats['largest incomparable'] = max(stats['largest incomparable'], len(hits))
                if sum(map(len,cover.values())) > len(s):
                    stats['strict'] += 1
                    continue
                while True:
                    funds = sorted(slots[g] for g in s)
                    costs = sorted((a,h) for h, rows in cover.items() for a,_,_ in rows)
                    fail = next((a for (a,h),p in zip(costs,funds) if a < p), None)
                    if fail is None:
                        break
                    s2 = {g for g in s if slots[g] > fail}
                    cover = windows(s2, guards, edge, entrance, slots)
                    assert sum(map(len,cover.values())) < len(s2) < len(s)
                    s = s2
                    stats['suffix'] += 1
                pay = {h:slots[h] for h in guards-s}
                for (a,h), p in zip(costs,funds):
                    assert p <= a
                    pay[h] = min(pay.get(h, inf),p)
                assert len(set(pay.values())) == len(pay) < len(guards)
                new = distances(adj, set(pay), 0)
                assert 'out' not in new and all(t <= new[h] for h,t in pay.items())
                stats['exchanges'] += 1
                stats['rebought'] += bool(s & set(pay))


def main():
    stats = Counter()
    # Equality in the reversal recurrence and a comparable-source contrast.
    experiment([(0,256),(3,255),(7,251),(15,243),(31,227),(63,195)],256,stats)
    experiment([(0,90),(5,89),(10,88),(15,87),(20,86),(25,85)],90,stats)
    for early in combinations(range(8),3):
        for late in ((30,29,28),(29,30,27),(26,27,28),(23,25,24)):
            if all((x-y)%2 == 0 for x,y in zip(early,late)):
                experiment(list(zip(early,late)),30,stats)
    print(dict(stats))
    assert stats['largest incomparable'] >= 6 and stats['rebought'] and stats['strict']


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
~~~
