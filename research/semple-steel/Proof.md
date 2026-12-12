# Equitable defining colourings of binary phylogenetic trees

**Research draft for independent review.** This is a proposed proof of [Li and Long, Conjecture 7.1](https://arxiv.org/pdf/2606.06905#page=9). The only finite case check in the proof is in §5. Its input is the 17 rows in [profiles.txt](profiles.txt). [verify.py](verify.py) finds recipes and [Finite.lean](Finite.lean) checks the finite assertions on explicit witnesses. The general tree argument is a mathematical proof in prose.

**Formalization update.** [Lean.md](Lean.md) describes the checked unrestricted threshold and executable construction. The formal argument uses the same finite data for four and five colours, a different uniform induction for six or more, and a direct proof of the required snowflake obstruction. The original draft below records the earlier route.

## 1. Statement

Let $T$ be an unrooted binary phylogenetic tree with $n\ge4$ labelled leaves. A character is a partition of those leaves. It is convex on a tree when the minimal subtrees spanning its different blocks (states) are pairwise vertex-disjoint. A family defines $T$ if the only phylogenetic tree displaying all the characters, up to label-preserving isomorphism, is $T$. Competitors may have internal degrees greater than three.

**Theorem.** For every $k\ge4$ one can properly colour the $m=n-3$ internal edges with $k$ available colours so that

1. the colour counts differ by at most one, and
2. the characters obtained by deleting each colour separately define $T$.

Unused colours give constant characters and may be discarded.

**Consequence.** Take $r\ge4$ and $n\ge3r+1$. Then $m\ge 3(r-1)+1$, so $k=\lceil m/(r-1)\rceil\ge4$. The largest colour class has size $\lceil m/k\rceil\le r-1$. Deleting it creates at most $r$ components. Thus the theorem attains the Semple–Steel lower bound on every tree. The lower bound also precludes duplicates at this optimum.

At $n=3r$ the bound is three. The snowflake obstruction of [Huber, Linz, Moulton and Semple, Theorem 1](https://www.math.canterbury.ac.nz/~c.semple/papers/HLMS23.pdf#page=3) supplies a tree requiring at least four characters, even without a state limit. Start with the 12-leaf tree having an internal snowflake and extend at pendant edges to $3r$ leaves. This is [Li and Long, Proposition 6.1](https://arxiv.org/pdf/2606.06905#page=8). Consequently $n_r=3r+1$.

For completeness, in a defining family every internal edge must have both endpoints in different state hulls of some one character. Otherwise contracting the edge preserves convexity for all characters. A character with $s$ states accounts for at most $s-1$ such edges, since contracting its disjoint hulls gives a tree, and the edges between the $s$ contracted nodes form a forest. This proves the counting lower bound used above.

## 2. Local facts that suffice for global uniqueness

Fix a proper colouring of internal edges, leaving pendant edges uncoloured. For colour $i$, delete the $i$-edges. Every internal vertex retains degree at least two, so every component is the hull of its leaves and contains at least two leaves. Write $A_i(v)$ for the leaf set of the component containing $v$.

Fix **any** competitor $U$ displaying these partitions. Write $H_i(v)$ for the hull of $A_i(v)$ **in $U$**. A fact $ij$ at $v$, with $i\ne j$, means that $H_i(v)$ and $H_j(v)$ meet. The bag at $v$ is full when all these pair facts hold. The following implications are valid for every such $U$.

* A vertex incident to a pendant edge has a full bag. All the states include that leaf.
* Across an edge $vw$ of colour $a$, facts $ij$ with $a\notin\{i,j\}$ are identical on both sides. Call these the shared pairs of $a$, denoted $S_a$.
* **Two-sided inference.** Suppose $ai$ and $aj$ hold at both $v$ and $w$, where $i,j$ are distinct and different from $a$. Then $ij$ holds on both sides. The two $a$-hulls are disjoint in $U$. Each of the two unchanged hulls for $i,j$ meets both, so each contains the unique path bridging the disjoint hulls.

Only positive facts are used. An omitted pair carries no assertion of disjointness.

**Lemma.** If all internal bags are full, then $U$ is isomorphic to $T$ fixing every leaf.

**Proof.** By the Helly property for subtrees, choose a mark $z_v$ common to all the hulls at $v$. For a quick proof, root $U$ arbitrarily and choose the deepest among the closest-to-root vertices of the hulls. It lies in every other hull by pairwise intersection and connectedness. The mark can be chosen internal, since whenever a leaf belongs to every hull its neighbour also does.

For each internal edge $e=vw$ of colour $a$, the path $P_e$ between its marks joins disjoint $a$-hulls. It lies in the common state hull of each other colour. Choose on it the first edge leaving $H_a(v)$ towards $z_w$. This edge is internal and belongs to no $a$-hull, since one endpoint belongs to $H_a(v)$ and the other does not.

This chosen edge cannot lie on **any** other $P_f$. If $f$ has different colour, $P_f$ lies wholly in an $a$-hull. If $f$ also has colour $a$, properness gives an intervening edge of some colour $b\ne a$. The paths $P_e,P_f$ lie in different, disjoint $b$-hulls.

Thus $U$ has at least $n-3$ internal edges. It has at most that many by the degree sum formula, with equality only for a binary tree. Every internal edge is therefore chosen and each $P_e$ consists of exactly its one chosen edge. The marks map the internal tree onto the internal tree of $U$, bijectively since both have $n-2$ internal vertices. For a leaf adjacent to $v$ in $T$, its neighbour in $U$ lies in all hulls at $v$. If different from $z_v$, the path between the two would contain an internal edge in hulls of every colour, whereas every internal edge was chosen to avoid one colour. This establishes the leaf attachments as well. $\square$

## 3. Rooted branches

Choose a cherry in $T$ and root at its common neighbour. Such a pair exists, for example at the end of a longest path. The remaining branch contains all the internal edges. In general a branch is either a single pendant edge (a leaf) or a stem of colour $p$ to a vertex $v$ with two child branches. Count the stem as part of the branch. The vertex above the stem is outside it.

A profile consists of the stem colour, a load vector (the colour counts minus their minimum), and a set $M$ of omitted pairs. A branch realises it if it has a proper colouring with those loads and the following two guarantees, using §2.

* At $v$ we can derive all pairs outside $M$ without information from above.
* Given all of $S_p$ at $v$, we can make every internal bag in this branch full.

The guarantees mean implications from the local rules, valid in any surrounding properly coloured tree. For the entire tree the root has a full bag, so every shared pair of its remaining stem is supplied. The second guarantee and the lemma finish the argument. Permuting the colours of a branch permutes every entry of its profile. Normalisation loses only a common additive constant, immaterial to balancing and to subsequent additions.

Here is the join used throughout. Give the new stem colour $p$, distinct from the colours of the non-leaf child stems, which must also differ from each other. A leaf child makes the new bag full at once. Otherwise, for each child of colour $a$ with base facts $F_a$ (the complement of its omissions), copy $F_a\cap S_a$ to $v$. Once all of $S_a$ are known at $v$, that child may use its second guarantee, making its side full. At any time apply two-sided inference across either child stem, using only facts already obtained. When $v$ is full, both children receive all their shared pairs and complete. These operations only add facts.

## 4. Six or more colours, without a finite search

Call a colouring clean if at each fork the colours of the two child stems, ignoring leaf children, are disjoint from the colours of the stems one level further down in either child. Require properness as well. Every clean branch realises the profile omitting just the pair of child stem colours $ab$ if both exist, and omitting nothing otherwise.

Indeed, suppose there are two child stems $a,b$. By induction all pairs $ai$ with $i\notin\{a,b\}$ arrive from the $b$-child, since its sole possible omission avoids $a$. Likewise $bi$ arrives from the $a$-child. For $i,j$ both outside $\{a,b\}$, two-sided inference across $a$ now gives $ij$, since that child's omission avoids $a$ too. Finally $ab\in S_p$ is supplied from above if needed. A leaf child gives the immediate base case.

We construct clean equitable branch colourings for all $k\ge6$. For a branch with $m'$ internal edges put $h=m'\bmod k$. Its **high** colours are the $h$ entries equal to one in its normalised load vector. A non-leaf branch has a stem and up to two further stems directly below it. Call the colours of these further stems its blocked colours, since a sibling of the branch must avoid them. Maintain

1. for $h>0$ the stem is high,
2. for $h=k-1$ no blocked colour is low, and
3. for $h=k-2$ at most one blocked colour is low.

A leaf has zero load and no stem or blocked colours. A branch with $h>0$ always has a low colour that is not blocked, by the two last conditions and the limit of two blocked colours.

Combine the two child branches, using arbitrary independent permutations. Their high counts are $h_1,h_2$. We specify the two high sets and the positions of the child stems $a,b$ when present. Each child needs only to keep its own stem in the assigned place and avoid blocking the other stem. This is possible whenever the other stem is assigned to a class (high or low) having a free position other than the child's own stem and blocked colours. Map such a position to the other stem and freely complete the bijections within the high and low classes. For a child of residue zero, all positions are low and there are at least $k-3$ free positions.

* **Both residues zero.** Use distinct child stems where present and a different parent stem $p$. The sole high colour becomes $p$.
* **Exactly one positive residue $h_1$.** Choose its high set and stem $a$ and put $p$ outside that set. If the zero-residue child has a stem $b$, put it anywhere except $p,a$ and the first child's blocked colours. If $h_1=k-2$, specifically choose $b$ high, possible since $k-2\ge4$ and at most three positions there are excluded. For $h_1=k-3$, $a$ is already high, so at most one child stem is low. For $h_1=k-1$ all counts become equal. These choices meet all invariants.
* **Both positive and $h_1+h_2<k$.** Choose disjoint high sets, a child stem in each, and $p$ outside both. Each child can leave the other stem unblocked in its low set. The high positions after adding $p$ are the union plus $p$, unless all counts become equal.
* **Both positive and $h_1+h_2\ge k$.** Put $\ell_i=k-h_i$ and $L=\ell_1+\ell_2$. Choose the two low sets disjointly. The high sets cover all colours and overlap in $k-L$ positions. If $L\ge4$, put each child stem in its own high set and the other's low set. Each child can avoid blocking the other stem there. Choose $p$ among the $L$ singly covered positions distinct from both stems. The new high count is $k-L+1\le k-3$. If $L=2$ or $3$, put **both** distinct child stems in the overlap. This has size at least $k-3\ge3$, and each high set has at least $k-2\ge4$ positions, sufficient to avoid blocking the other stem. Put $p$ in any singly covered position. In either case the new high set is the overlap together with $p$, as subtracting one from all loads shows.

The new fork is clean and the child's internal constraints survive relabelling. Induction proves the result for $k\ge6$.

## 5. Four and five colours

Here we use the more general join in §3. There are only 106 pairs of input classes to check, independent of the size of the tree.

Read [profiles.txt](profiles.txt) in two groups, first $k=4$ then $k=5$. A row is a **simultaneous list of options**. For a branch assigned the row, each entry must be realisable, possibly by a different colouring. All stems in the table are 0. Before the dash are the $k$ normalised loads in colour order starting at 0. After the dash are the omitted pairs in consecutive groups of two digits. For example, 1000-0323 has loads $(1,0,0,0)$ and omits $03,23$. Add row 0 for a leaf in each group.

The finite assertions are

1. Each non-leaf row has at least one option with all loads at most one.
2. For every unordered pair of rows, including repetitions and row 0, there exists a non-leaf output row such that **every** option in that row is obtained by the join from some relabelled option of each input row. The input options and permutations may depend on the desired output option.

These assertions immediately imply the result by structural induction. Assign a row to each fork from its children's rows. At the top select an equitable option and work back down through its recipes. There is no assumption that a child branch must have equitable loads in every intermediate colouring.

### Exact finite test

Run `python -I verify.py` from this directory. The checker uses permutations and sets of unordered pairs. Here is the test independently of its implementation.

1. For each pair of input rows try each output row. For each desired option $(w,M)$ use the following search, rejecting the row if an option has no witness.
2. Try the two input options in all colour permutations, with distinct child stems different from 0. A leaf contributes a zero vector and no stem. If their vectors are $u,v$, require $u+v+e_0$ to equal $w$ after subtracting the minimum. Equivalently, the required $v$ is the normalisation of $w-u-e_0$. Here $e_0$ is the unit vector of the parent stem.
3. Start with no facts at the new vertex. Repeatedly use the join of §3 until no pair is added. Require every pair outside $M$ to be present. Separately restart with $S_0$ given and require every pair to be present at the end. Once the new bag is full, all child bags can be completed by induction. With a leaf child, both runs immediately reach the full bag.
4. Accept a pair of rows only once a whole output row passes. Reject if any pair fails.

| Colours | Non-leaf rows | Unordered joins including leaves | Option recipes used by the checker |
|---|---:|---:|---:|
| 4 | 11 | 78 | 135 |
| 5 | 6 | 28 | 29 |

For example, the two leaf branches have a full bag at their fork, so they realise 1000-23 for four colours. For two branches with that option, use stems 1 and 2, each omitting the pair consisting of 0 and the colour 3. The new bag receives $01,02,13,23$. Inference across stem 1 gives $03$. The sole remaining pair $12$ is supplied from above. This produces the option with loads on $0,1,2$ and omitted pair $12$, equivalent by permutation fixing 0 to 1011-23.

Both finite assertions pass. This completes the proposed proof. $\square$

## Reproduction and scope

In this directory run the following commands.

```sh
python -I verify.py
lean Finite.lean
python audit.py
```

The standalone Lean file uses Lean 4.33.1 and its standard library. The lists of rules are indexed by input pairs in lexicographic order with the smaller index first. Each rule gives an output row and, in option order, two input option indices (zero-based within the row) and permutations written as images of the colours. The Lean checker tracks missing pairs, removes facts by simultaneous implications and checks explicit loads. Its theorems `verified4` and `verified5` use kernel reduction, with only `propext` reported by the axiom check. They certify the two finite assertions for these concrete tables. Interpreting the assertions as a structural induction and the remaining sections are outside those Lean statements.

[construct.py](construct.py) implements the construction. Give `colour` the remaining branch after setting aside two leaves of a cherry, as nested pairs with integer tips, and the desired number of colours. Each output triple gives the stem colour and two child branches. The procedure may swap child order. Labels are unchanged.

[audit.py](audit.py) independently computes the leaf partitions from the output and checks the split set and colour counts. It counts all labelled binary displays for each test through eight leaves. It also starts over from leaf intersections, saturates the graph of pairs of states by the two-sided inference, and checks all internal bags. The latter tests use all unordered rooted branch shapes through 13 total leaves and additional samples through 258 leaves. These experiments are separate from the proof.

## Context

The [public biology desk](https://lefttosolve.com/biology/p/semple-steel-threshold-six-states) received [notes 2208–2211](https://lefttosolve.com/api/desk/board?problem=semple-steel-threshold-six-states&since=2207) under npnelson for independent review. Local copies of the proof notes are [part 1](desk-1.txt), [part 2](desk-2.txt), and [part 3 with the runnable certificate](desk-3.txt). The desk version includes the table and a self-contained Python replay. The Lean replay is in this workspace. No pull request or external sign-off is asserted.

[Huber, Moulton and Steel (2005)](https://doi.org/10.1137/S0895480102416696) proved that four unrestricted characters suffice. [Li and Long (2026)](https://arxiv.org/abs/2606.06905) give a near-linear threshold by linked quartets and equitable colouring. [Biology PR 117](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/117) uses branch summaries and leaf insertion for the six-state problem. The present argument uses a different local certificate, based on intersections of connected subtrees, and normalises loads so that the number of states does not enter the finite induction.
