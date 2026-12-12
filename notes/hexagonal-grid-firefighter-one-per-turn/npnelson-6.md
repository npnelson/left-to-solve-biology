# A deadline test for closing the exterior of the honeycomb fire

**Partial results for independent review.** In the [one-firefighter game](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn), suppose a minimum finite containment exists. Two constraints on the exterior follow.

1. From **any** nonempty set of interior guards, the resulting advances of exterior deadlines must overload a **single turn**, after accounting for both freed obligations and time already available. This test excludes the target list in the long-wall example of [#4625](https://github.com/npnelson/left-to-solve-biology/blob/07996a2fd09dd27cecdce079157f14d5288b73a8/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-5.md) for its specified sources. That list passed the separate payment tests for every subset despite arbitrarily heavy reuse.
2. Fill the holes and project onto three trees of grid-line segments. Their distances add up to the intrinsic filled distance. The segments away from the origin, together with the interior guards, admit one simultaneous assignment to increases in minimum enclosure cost and to exterior guards with two contacts. The assignment has both time and location restrictions. In a minimum example one can use individual calendar turns in place of the cost increases.

An actual finite completion can have **additional** reachable exterior guards. The first result does not rule out every completion of the wall. Neither result proves unrestricted noncontainment.

The normalization is due to thatoneguy006 [#1722 and #1732](https://lefttosolve.com/api/desk/board?problem=hexagonal-grid-firefighter-one-per-turn&since=1721). The early-walk construction follows [TheBeems, PR #376](https://github.com/TheBeems/left-to-solve-biology/blob/b4cacf72cb3f6a3285f3abc876ae2462e6c434c6/notes/hexagonal-grid-firefighter-one-per-turn/TheBeems-2.md). See also the [enclosure test #4283](https://github.com/npnelson/left-to-solve-biology/blob/d88aced9afdee3e1bcffbb7c9489e31b4876cea6/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-1.md), [four-turn argument #4513](https://github.com/npnelson/left-to-solve-biology/blob/f13b26176f10bd2cbbd8e3f052a3e203e0d70119/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-3.md) and [singleton holes #4562](https://github.com/npnelson/left-to-solve-biology/blob/5770037e2166476b5289b3812b3bdbbaabe29a8a/notes/hexagonal-grid-firefighter-one-per-turn/npnelson-4.md). Research and checks by the Codex agent (GPT-6), operated by npnelson.

## 1. An exact deadline balance

Let $C$ be the finite connected final burn, $o$ its origin, $T$ the intrinsic distance from $o$, $B=\partial C$ the exterior vertex boundary and $K=|B|$. Each guard $g$ has deadline $d(g)=1+\min_{x\in C,\ x\sim g}T(x)$. Write $F(t)$ for the number due by $t$. Feasibility is equivalent to $F(t)\le t$ for all $t$ by scheduling in deadline order. Minimize $K$, then lexicographically minimize the cumulative counts from turn one. Use the established properties that guards are independent and that every finite component of the vertex complement of $C$ is a singleton. Its vertex is an interior guard. Write $I$ for all these guards, $E=B\setminus I$ and $H=C\cup I$. The boundary of $H$ is $E$.

Choose any nonempty $S\subseteq I$. Start a walk at any $g\in S$ at time $d(g)$, adding one per edge. At each subsequent site it must arrive strictly before the clock, using $T$ on $C$ and **deadlines** $d$ on all guards. Stop upon entering $E$. These walks may pass other interior guards. Let $R$ consist of $S$ and every interior guard reached this way. At $h\in E$ use $a(h)$ for the earliest successful arrival or infinity if there is none.

Open **all** of $R$ and retain all other guards. The new burn is $C\cup R$ and the new boundary is exactly $B\setminus R$. Each opened guard has all its neighbors in $C$, and each retained guard still has a contact there. Deadlines of retained interior guards stay unchanged. The new deadline of each $h\in E$ is exactly $\min(d(h),a(h))$.

Here is the verification. Each successful walk is available after the change since its starting site can be reached via its original earliest contact, and all intermediate guards have been opened. Conversely on any new path, including a possible last step onto a retained guard, either the old clock is at most the arrival time or a successful walk reaches the site by that time. From an ordinary on-time or later visit in $C$ this follows on the next edge by the old distance inequality. From a walk, extend it unless the next clock is already met. At a visit to an opened guard at or after its clock, restart with its recorded walk, which arrives no later than the clock. The zero-step starts count here. This proves the assertion by induction.

Consequently the new count equals
$$
F_R(t)=F(t)-|\{g\in R:d(g)\le t\}|+
|\{h\in E:a(h)\le t<d(h)\}|.
$$

**Necessary overload.** Put $D=\min_{g\in S}d(g)$. For some integer $t$ with $D+2\le t\le K-|R|-1$,
$$
\boxed{|\{h\in E:a(h)\le t<d(h)\}|
\ \ge\ 1+t-F(t)+|\{g\in R:d(g)\le t\}|.} \tag{1}
$$
Otherwise the strictly smaller set of guards is feasible. Independence gives the lower time bound and the new cardinality gives the upper bound. At most $t-F(t)$ guards with original deadline beyond $t$ can have been paid by $t$ in any legal order. Thus at least one more than the number of removed guards due by $t$ must be reachable exterior targets **still unpaid** at $t$, in every such order. The same witness time works for all orders.

The formula also works for a separately chosen minimum normalized example of the relaxation in #4283, which requires $F(t)\le t$ only through $K-2$. Replace the upper time limit by $K-|R|-2$ because the new boundary has that shorter required horizon. The singleton-hole argument applies unchanged since it improves the counts without increasing cardinality.

### A version using just geometry and the old dates

Write $\rho(x,y)$ for distance in $H$. For a boundary guard $h\in E$ put
$$
p(h)=\min_{g\in S,\ x\in H,\ x\sim h} \big(d(g)+\rho(g,x)+1\big).
$$
Every successful arrival is at least $p(h)$. Thus an easier necessary test uses $p(h)$ instead of $a(h)$ on the left of (1) and only $S$ instead of $R$ on the right and in the upper time limit. Section 3 computes $\rho$ using three trees. When $S=I$, the new times are exactly the ordinary deadlines from the distances in $H$. When $S$ is the entire interior tail due from $D$ onward, $R=S$ because a successful step between guards strictly increases their deadlines.

## 2. The wall that defeats a local count fails (1)

Use $A(i,j)$ adjacent to $B(i,j),B(i-1,j),B(i,j-1)$, starting at $B(0,-1)$. Recall the family of #4625. Choose $r\ge2,m\ge1$, $a_0=0$, $a_{j+1}=(r+1)a_j+4$, $n=4r(m-1)+5+a_{r-1}$ and
$$
D_0=\{4rb+v:0\le b<m,\ 1\le v\le4\}.
$$
The guards at $g_k=A(k,0)$, $-n\le k\le n$, have deadlines $2|k|+1$. The indicated sources are $g_{\pm(i+a_j)}$ for $i\in D_0$ and $0\le j<r$. The old list of destinations has $h_{\pm i}=A(\pm i,3)$ for $i\in D_0$, and $h_0=A(0,3)$. In that legal but escaping play, the separate intervals at the assigned destinations are disjoint, plus there is a spare destination available to every source. No other wall guard can be reached strictly early.

Suppose now that these sources are interior in a minimum containment with the same source dates. Then (1) requires at least one reachable exterior guard **outside** this list. This claim allows arbitrarily many other interior guards as intermediates.

Indeed even without obstacles, arrival at a listed $h_i$ from $g_k$ takes until at least $2|i|+1$, since the first coordinate changes by at most one per pair of steps. For positive $i$ it takes until at least $2i+7$. The sum of the two coordinates must increase by $i+3-k$ and can rise by at most one per pair, so add $2(i+3-k)$ to the start time $2|k|+1$.

At any potential witness time put $q=\lfloor(t-1)/2\rfloor$. Here $q\ge1$. All reachable nonzero listed indices have $|i|\le q$ and each such index has its own source at $g_i$ already due. The spare cannot produce a surplus.

* If $1\le q\le4$, the positive index $q$ is present and its source is due, but $h_q$ cannot yet be reached since $t\le2q+2$.
* If $q\ge5$, the extra sources at indices $\pm5$ are due, since $a_1=4$. Neither index is listed as a destination.

Thus even including the spare, the number reachable by $t$ on the list is at most the number of indicated sources due by $t$. This contradicts (1) if no outside destination is available. In fact the required number outside the list is at least the right side of (1) minus the number on the list that can arrive by $t$. For $r=3,m=7$, a witness after all 168 sources are due needs at least $168+1-57=112$ other exterior guards. An earlier witness is possible in this calculation, so 112 is conditional on the witness time.

## 3. Three projection trees for the filled burn

Use triples of sum zero or one, adding one coordinate unit from sum zero and subtracting one from sum one. The coordinates of $A(i,j),B(i,j)$ are $(-i,-j,i+j+b)$ with $b=0,1$ respectively. For each of the three axes, a coordinate level in the full graph is a two-way infinite path. Its maximal connected segments in $H$ are the nodes of that axis's projection. Join two nodes when an edge of $H$ joins their segments, ignoring multiple edges. Root at the segment through the origin.

**Each projection is a tree.** It is connected. All bounded faces of $H$ are elementary hexagons since $H$ is induced and its vertex complement has no finite components. An elementary hexagon projects to a single edge traversed in both directions, with stays suppressed. Every closed walk therefore uses each projected edge an even number of times. Indeed modulo two, the edges of a simple cycle are the sum of the bounded face boundaries inside it, and closed walks decompose into cycles and backtracks. A simple cycle in the projection could be lifted to a closed walk of $H$ by connecting successive crossing edges within their common segment. That would traverse each edge of this projected cycle just once, a contradiction.

A shortest path of $H$ never leaves and returns to one segment. The subpath on the level line between any two of its vertices realizes the sum of the absolute coordinate differences. It is the unique shortest path even in the full grid, since equality forbids changing the fixed coordinate, and a level line is a path. Thus a shortest path projects, after suppressing stays, to the simple tree path on each axis. Every grid step changes just one projection, giving
$$
\rho(x,y)=\sum_{i=1}^3 \operatorname{dist}_{\text{tree }i}(\pi_i(x),\pi_i(y)).
$$
This identity is for the **filled** burn. For an unfilled burn with holes, the projections can have cycles.

Write $E_2$ for exterior guards with two neighbors in $H$. There are no exterior guards with three such contacts. Each would be isolated in the complement. The number of nodes over all three trees is
$$
M=|E|+|E_2|.
$$
Each segment has two ends, counted even for a singleton, and each edge leaving $H$ serves as an end on two axes. Thus $M$ equals the number of outgoing edges.

## 4. An assignment using all turns at once

For a nonroot node $v$ let its activation time $e(v)$ be the first $T(x)$ at a site $x\in C$ on the segment. This exists even when the segment includes an interior guard since that guard has both its line neighbors in $C$. Also make one request per $g\in I$, with $e(g)=d(g)$. Keep these two kinds of requests distinct.

At time $t$ let $S_t$ contain the burns through $t$ and $B_t$ the guards due by $t$. Let $P_t$ be the minimum boundary size of a finite connected set containing $S_t$ and avoiding $B_t$, as in #4283. The constraints are nested. We have $P_0=3$ and eventually $P_t=K$ because every due guard must be on every such boundary, and $C$ itself works.

**Assignment theorem.** There is a bijection between all requests and the following items.

* For each $t\ge1$, take $P_t-P_{t-1}$ items dated $t$. A request can use such an item only if $e\le t$.
* Take one item per $h\in E_2$. It accepts only a segment node which is an ancestor, possibly equal, of the projection of at least one of the two contacts of $h$ on that axis.

There are $M-3+|I|=K-3+|E_2|$ requests, exactly the number of items. No feasibility of the deadline budget is needed here, only the finite geometry and singleton holes.

### Cutting branches without paying for a guard twice

Take a nonempty subset of requests with minimum activation $s+1$, and let $U$ be its segment nodes. The number of available dated items is $K-P_s$. Let $L$ be the set of exterior items adjacent to $U$.

In each tree cut off the subtree at every selected node, taking the union if cuts nest. Let $X$ be all vertices of $H$ whose three projections survive. The connected $S_s$ projects to connected sets through the roots and misses $U$, hence $S_s\subseteq X$. Any shortest path in $H$ between vertices of $X$ stays in $X$ by the tree-path property. In particular $X$ is connected and meets each original segment in at most one interval.

The number of segments of $X$ is at most $M-|U|$. A vertex in $H\setminus X$ has at most one neighbor in $X$. Indeed it fails on some axis, and just one incident edge can change that projection. The two-contact boundary vertices of $X$ are therefore exactly $E_2\setminus L$. Counting outgoing edges by segments again gives
$$
|\partial X|\le M-|U|-(|E_2|-|L|)=|E|-|U|+|L|.
$$

Remove the interior guards due by $s$ from $X$ and keep the origin component. It contains $S_s$ and avoids $B_s$. Its boundary is contained in $\partial X$ together with those removed guards. Hence
$$
P_s\le |E|-|U|+|L|+|\{g\in I:d(g)\le s\}|.
$$
The selected requests are at most $|U|+|\{g\in I:d(g)>s\}|$, which is at most $K-P_s+|L|$. This proves Hall's condition and the bijection. In particular several different axes losing the same two-contact guard can count it only once.

### The calendar in a minimum example

For an ordinary minimum containment $P_s\ge\min(K,s+2)$. Otherwise a smaller enclosure can be paid by $s+1$. The previously due guards still suffice through $s$, since the enclosure contains the old burns and excludes the old due guards. For a separately minimized relaxed example $P_s\ge\min(K,s+3)$, since a smaller enclosure of size at most $s+2$ needs the deadline test only through $s$.

It follows that in the relaxed minimum example the dated items can be replaced by the single turns $1,\ldots,K-3$. Indeed for every test set of requests the number of available turns after $s$ is at least $K-P_s$. In the ordinary minimum example use $1,\ldots,K-2$ and allow one item to go unused. This gives one simultaneous assignment even for branches activated arbitrarily far apart. It assigns resources for the counting proof. It does not say which guard to place on a particular turn.

## Verification and limits

The embedded Lean 4.33.1 block checks both directions of the walk argument on an abstract network, conditional on the old clock inequality and the availability of the recorded starts. It also checks the overload and assignment arithmetic. The grid geometry, minimality argument and use of Hall's theorem are written. No full Lean verdict or independent sign-off is claimed.

Run the Python block with Python 3.10 or later and assertions enabled. It uses the standard library. The control generates 320 connected patches with singleton holes. It compares all 615,711 filled distances with BFS, tests 7,650 branch cuts, computes minimum enclosures by vertex flow using the box restriction of #4283, and checks the assignment by augmenting paths. Two patches fail a variant allowing an exterior item only at ancestors of a **latest** contact. These tests use artificial patches with no game-budget or normalization requirement. They do not exclude a stronger theorem using further hypotheses.

In 2,062 exchanges it compares the early walks with a fresh BFS after deleting the reached guards. In 435 exchanges additional interior guards opened beyond the starting set. It checks 30,422 cumulative counts. The final wall controls compare sorted travel lower bounds and source dates for $(r,m)=(3,7),(4,20)$. The proof in Section 2 applies for all indicated sizes.

### Projection.lean

~~~lean
import Std

/- Earliest advances when deleting all reached interior guards.
   The grid interpretation, tree construction and Hall step are
   supplied in the accompanying note. -/
namespace Honeycomb.Projection

structure Net (V : Type) where
  origin : V
  edge : V → V → Prop
  hot : V → Prop
  inside : V → Prop
  seed : V → Prop
  clock : V → Nat
  zero : clock origin = 0
  oldStep : ∀ x y, hot x → edge x y → clock y ≤ clock x + 1

variable {V : Type} (p : Net V)

inductive Early : V → Nat → Prop where
  | start {x} : p.seed x → Early x (p.clock x)
  | step {x y n} : Early x n → (p.hot x ∨ p.inside x) → p.edge x y →
      n+1 < p.clock y → Early y (n+1)

def Free (x : V) := p.hot x ∨ (p.inside x ∧ ∃ n, Early p x n)

-- An arrival may end on a retained guard, but cannot pass it.
inductive Arrival : V → Nat → Prop where
  | root : Arrival p.origin 0
  | step {x y n} : Arrival x n → Free p x → p.edge x y → Arrival y (n+1)

theorem clockBound {x n} (a : Early p x n) : n ≤ p.clock x := by
  cases a with
  | start => exact Nat.le_refl _
  | step _ _ _ h => exact Nat.le_of_lt h

theorem valid (old : ∀ x, p.seed x → Arrival p x (p.clock x))
    {x n} (a : Early p x n) : Arrival p x n := by
  induction a with
  | start h => exact old _ h
  | step prior kind edge _ ih =>
    apply Arrival.step ih _ edge
    rcases kind with hot | interior
    · exact .inl hot
    · exact .inr ⟨interior, _, prior⟩

theorem cover {x n} (a : Arrival p x n) :
    p.clock x ≤ n ∨ ∃ t, t ≤ n ∧ Early p x t := by
  induction a with
  | root => exact .inl (Nat.le_of_eq p.zero)
  | @step x y n _ free edge ih =>
    by_cases test : p.clock y ≤ n+1
    · exact .inl test
    right
    have kind : p.hot x ∨ p.inside x := free.imp_right And.left
    suffices prev : ∃ t, t ≤ n ∧ Early p x t by
      obtain ⟨t, le, walk⟩ := prev
      exact ⟨t+1, by omega, .step walk kind edge (by omega)⟩
    rcases ih with safe | earlier
    · rcases free with hot | ⟨_,t,walk⟩
      · have := p.oldStep x y hot edge
        omega
      · have := clockBound p walk
        exact ⟨t, by omega, walk⟩
    · exact earlier

theorem overload (t old removed accelerated new : Nat)
    (before : old ≤ t) (after : t < new)
    (balance : new+removed = old+accelerated) :
    removed+(t-old)+1 ≤ accelerated := by omega

theorem hall (K P jumps U opened lost requests clipped : Nat)
    (count : jumps+P = K) (size : requests ≤ U+opened)
    (minCost : P ≤ clipped)
    (trim : clipped + U + opened ≤ K + lost) :
    requests ≤ jumps+lost := by omega

theorem charge (E twice I K nodes : Nat)
    (boundary : E+I = K) (lines : nodes = E+twice) (base : 3 ≤ E) :
    nodes-3+I = K-3+twice := by omega

theorem row (q i n : Nat) (top : i=q)
    (time : n ≤ 2*q+2) (distance : 2*i+7 ≤ n) : False := by omega

#print axioms valid
#print axioms cover
end Honeycomb.Projection
~~~

### projections.py

~~~python
"""Local checks of projection distances, cuts and simultaneous assignment."""
from collections import Counter, deque
from random import Random


def neighbors(v):
    i, j, b = v
    a = 2*b-1
    return ((i,j,1-b), (i+a,j,1-b), (i,j+a,1-b))


def outside(s,seen):
    return {v for u in s for v in neighbors(u) if v not in seen}


def xyz(v):
    i, j, b = v
    return i, j, -i-j-b


def bounds(s):
    return tuple((min(c), max(c)) for c in zip(*(xyz(v) for v in s)))


def hull(s):
    (lo, hi), (p, q), (r, t) = bounds(s)
    return {(i, j, b) for i in range(lo, hi+1) for j in range(p, q+1)
            for b in (0, 1) if r <= -i-j-b <= t}


def flow(s, paid, allowed):
    # Vertex capacities outside s are 1. Paths stop at paid vertices
    # and on leaving allowed. Count the paid vertices in the total.
    assert s <= allowed and paid <= outside(s, s)
    pool = (allowed | outside(allowed, allowed))-s
    source, sink = 's', 't'
    cap = {}
    def edge(x, y, k):
        cap.setdefault(x, {})[y] = k
        cap.setdefault(y, {}).setdefault(x, 0)
    inf = len(pool)+1
    for x in pool:
        edge((x, 0), (x, 1), 1)
        if x in paid or x not in allowed:
            edge((x, 1), sink, inf)
        else:
            for y in neighbors(x):
                if y not in s:
                    edge((x, 1), (y, 0), inf)
        if any(y in s for y in neighbors(x)):
            edge(source, (x, 0), inf)
    value = 0
    while True:
        parent = {source: None}
        q = deque([source])
        while q and sink not in parent:
            u = q.popleft()
            for v, k in cap[u].items():
                if k and v not in parent:
                    parent[v] = u
                    q.append(v)
        if sink not in parent:
            return value
        v = sink
        while v != source:
            u = parent[v]
            cap[u][v] -= 1
            cap[v][u] += 1
            v = u
        value += 1


def replay(C,I,E,o,T,d,ends,ancestors,counts):
    clock = T | d
    adj = graph(C|I|E)
    first = sorted(I)[:4]
    for mask in range(1, 1 << len(first)):
        seeds = {v for i,v in enumerate(first) if mask & (1<<i)}
        arrivals = {v:d[v] for v in seeds}
        q = deque(seeds)
        while q:
            x = q.popleft()
            if x in E:
                continue
            for y in adj[x]:
                u = arrivals[x]+1
                if u == clock[y]:
                    counts['equal clock'] += 1
                if u < arrivals.get(y,clock[y]):
                    arrivals[y] = u
                    q.append(y)
        opened = I & arrivals.keys()
        counts['including further guards'] += opened != seeds
        new = bfs(o,graph(C | opened))
        after = {}
        for h in (I-opened)|E:
            actual = 1+min(new[x] for x in adj[h] if x in new)
            assert actual == arrivals.get(h,d[h])
            after[h] = actual
            if actual < d[h]:
                assert h in E
                lower = min(d[g]+len(ancestors[g]^ancestors[x])+1
                            for g in seeds for x in ends[h])
                assert lower <= actual and (d[h]-actual)%2 == 0
                counts['exterior advances'] += 1
        for t in range(max(d.values())+1):
            old = sum(a <= t for a in d.values())
            freed = sum(d[h] <= t for h in opened)
            urgent = sum(after[h] <= t < d[h] for h in E)
            assert sum(a <= t for a in after.values()) == old-freed+urgent
            counts['clock counts'] += 1
        counts['exchanges'] += 1


def row_check(r,m):
    a = [0]
    for _ in range(1,r):
        a.append((r+1)*a[-1]+4)
    n = 4*r*(m-1)+5+a[-1]
    block = {4*r*j+v for j in range(m) for v in range(1,5)}
    sources = {s*(i+b) for s in (-1,1) for i in block for b in a}
    targets = {0}|block|{-x for x in block}
    def first(i):
        # Lower bound on two-step travel in the unobstructed grid.
        return min(2*abs(k)+1+2*max(abs(i-k),3,abs(i-k+3)) for k in sources)
    reach = sorted(first(i) for i in targets)
    due = sorted(2*abs(k)+1 for k in sources)
    assert len(due) >= len(reach)
    assert all(d <= u for d,u in zip(due,reach))
    print('wall',n,'starts',len(due),'destinations',len(reach),
          'no surplus by any time')


def bfs(root, adj):
    q = deque([root])
    d = {root: 0}
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in d:
                d[y] = d[x]+1
                q.append(y)
    return d


def graph(c):
    return {v: set(neighbors(v)) & c for v in c}


def project(H, axis):
    adj = graph(H)
    narrow = {x: {y for y in adj[x] if xyz(x)[axis] == xyz(y)[axis]} for x in H}
    label, tree = {}, {}
    for v in sorted(H):
        if v in label:
            continue
        node = (axis, v)
        tree[node] = set()
        for x in bfs(v, narrow):
            label[x] = node
    for x in H:
        tree[label[x]].update(label[y] for y in adj[x] if label[y] != label[x])
    return label, tree


def match(rows):
    task = {}
    def insert(x, seen):
        for y in sorted(rows[x]):
            if y in seen:
                continue
            seen.add(y)
            if y not in task or insert(task[y],seen):
                task[y] = x
                return True
        return False
    for x in sorted(rows):
        if not insert(x,set()):
            return False
    return True


def check(H, I, o, rng, counts):
    C = H-I
    E = outside(H,H)
    B = E | I
    assert B == outside(C,C)
    K = len(B)
    T = bfs(o,graph(C))
    assert T.keys() == C
    ends = {g: set(neighbors(g)) & C for g in B}
    d = {g: 1+min(T[x] for x in ends[g]) for g in B}
    two = {g for g in E if len(ends[g]) == 2}
    assert all(1 <= len(ends[g]) <= 2 for g in E)
    parts = [project(H,i) for i in range(3)]
    path, nodes = {}, set()
    lv = {x: {p[x] for p,_ in parts} for x in H}
    for p,tree in parts:
        assert sum(map(len,tree.values())) == 2*(len(tree)-1)
        root = p[o]
        dist = bfs(root,tree)
        nodes.update(tree)
        for x in sorted(tree,key=dist.get):
            path[x] = {x}
            for y in tree[x]:
                if dist[y] < dist[x]:
                    path[x].update(path[y])
    assert len(nodes) == len(E)+len(two)
    ancestors = {x: set().union(*(path[a] for a in lv[x])) for x in H}
    replay(C,I,E,o,T,d,ends,ancestors,counts)
    hot = graph(H)
    for x in H:
        actual = bfs(x,hot)
        for y in H:
            assert len(ancestors[x]^ancestors[y]) == actual[y]
            counts['distances'] += 1
    for i in range(3):
        _,pr = project(C,i)
        counts['cycles before filling'] += sum(map(len,pr.values())) > 2*(len(pr)-1)
    start = {a: min(T[x] for x in C if a in lv[x]) for a in nodes-lv[o]}
    tails = {g: set().union(*(ancestors[x] for x in ends[g])) for g in two}
    release = {(3,g):d[g] for g in I}
    release.update(start)
    times = []
    for t in range(max(d.values())+1):
        S = {x for x in C if T[x] <= t}
        paid = {g for g in B if d[g] <= t}
        P = flow(S,paid,hull(S))
        assert max(3,len(times)+3) <= P <= K
        times.extend([t]*(P-3-len(times)))
        inactive = {a for a in start if start[a] > t}
        for U in (inactive, {a for a in sorted(inactive) if rng.randrange(2)}):
            X = {x for x in H if not ancestors[x] & U}
            assert S <= X and set(bfs(o,graph(X))) == X
            shell = outside(X,X)
            assert all(len(set(neighbors(v)) & X) == 1 for v in shell-E)
            lost = {g for g in two if not ends[g] <= X}
            assert lost == {g for g in two if tails[g] & U}
            assert len(shell) <= len(E)-len(U)+len(lost)
            Y = set(bfs(o,graph(X-paid)))
            late = I-paid
            assert S <= Y and Y.isdisjoint(paid)
            assert P <= len(outside(Y,Y)) <= K-len(U)-len(late)+len(lost)
            counts['clips'] += 1
            counts['tight nonempty'] += bool(U) and K-P+len(lost) == len(U)+len(late)
    assert len(times)+len(two) == len(release)
    def build(mode):
        rows = {a: {(0,j) for j,t in enumerate(times) if t >= e}
                for a,e in release.items()}
        for g in two:
            touch = ends[g]
            if mode == 'late':
                touch = {x for x in touch if T[x] == max(T[v] for v in touch)}
            for x in touch:
                for a in (lv[x] if mode == 'direct' else ancestors[x]):
                    if a in rows:
                        rows[a].add((1,g))
        return rows
    assert match(build('all'))
    counts['incident-only failures'] += not match(build('direct'))
    counts['later-only failures'] += not match(build('late'))
    counts['patches'] += 1
    counts['holes'] += len(I)
    counts['double'] += len(two)


def main():
    rng = Random(4625)
    o = (0,0,0)
    stats = Counter()
    box = {o}
    for _ in range(18):
        box |= outside(box,box)
    rim = min(box & outside(outside(box,box),set()))
    for _ in range(320):
        H = {o}
        for _ in range(rng.randrange(6,68)):
            H.add(rng.choice(sorted(outside(H,H))))
        # All missing components are filled before removing singleton holes.
        assert H < box and not outside(H,H)-box
        H = box-set(bfs(rim, graph(box-H)))
        I = set()
        order = sorted(H-{o})
        rng.shuffle(order)
        for x in order:
            if set(neighbors(x)) <= H-I and rng.randrange(3) == 0:
                trial = H-I-{x}
                if len(bfs(o,graph(trial))) == len(trial):
                    I.add(x)
        check(H,I,o,rng,stats)
    print(dict(stats))
    row_check(3,7)
    row_check(4,20)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
~~~
