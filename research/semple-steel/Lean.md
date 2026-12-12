# Semple–Steel formalization

**Local Lean result.** For every integer $r\ge 4$, the first size from which every binary phylogenetic tree attains the counting bound is $3r+1$. For every $n\ge 3r+1$, each tree on $n$ labelled leaves has minimum $\lceil(n-3)/(r-1)\rceil$ defining characters with at most $r$ states. An executable Lean function produces such a family.

This is our formalization of [Li and Long, Conjecture 7.1](https://arxiv.org/pdf/2606.06905#page=9). The definitions are local research definitions. The [biology desk](https://lefttosolve.com/biology/p/semple-steel-threshold-six-states) concerns the six-state case. The proof here has no dependency on the status of that project, a prior paper result, a Python run or a submitted certificate from another solver. Independent review should focus first on the correspondence of the definitions with [the paper's model](https://arxiv.org/pdf/2606.06905#page=2).

## Entry points

All names in the table are in the `SempleSteel` namespace.

| Declaration | What Lean checks |
| --- | --- |
| [`sharp_threshold`](SharpThreshold.lean) | `SharpThreshold` with no assumptions. Failure on some tree at $3r$ and success on all trees from $3r+1$ onwards for every $r\ge4$. |
| [`threshold_iff`](SharpThreshold.lean) | For $r\ge4$, every size from $N$ on is optimal if and only if $N\ge 3r+1$. |
| [`Build.explicit_upper`](Construction.lean) | On binary input with numbered internal vertices the executable generator returns a defining family of the required size and state bound, even with no hint. |
| [`sharp_upper`](SharpUpper.lean) | Exact minimality on every tree for $r\ge2$ and $n\ge3r+1$. The upper statement alone allows $r=2,3$. |
| [`palette_attains`](SharpUpper.lean) | Every $k\ge4$ suffices when $n\ge4$, $r\ge2$ and $n-3\le k(r-1)$. |
| [`remaining_proved`](SharpUpper.lean) | Closes the former obligation `Remaining` for $4\le k<16$, without a bound on the size of the tree. |
| [`six_state_sharp_upper`](SharpUpper.lean) | The minimum is attained on every tree with at least 19 leaves for $r=6$. The obstruction supplies failure at 18. |
| [`Snow.impossible`](SharpThreshold.lean) | No three characters define the constructed family of snowflakes, even allowing arbitrarily many states. |
| [`counting_lower`](SempleSteel.lean) | Every defining family satisfies the counting bound, including families with singleton states. |
| [`defines_iff`](SempleSteel.lean) | A definition by connected regions agrees with disjointness of state hulls and uniqueness among all eligible competitors. |

## What the statement quantifies over

A finite internal tree is given by a root, parent map and strictly decreasing natural rank when moving towards the root. Each vertex reaches the root. Every non-root vertex contributes one edge. The root is only an orientation device and need not be preserved by the isomorphism. A map from leaf labels to internal vertices supplies the pendant edges. Degree counts incident internal edges and attached leaves. Binary means degree three everywhere internally, and competitors can have arbitrary internal degrees at least three.

Characters are functions from labels to vectors of states. State names are arbitrary. Only the number of values appearing on leaves is bounded. A singleton state has empty internal hull. For larger states, section 16 constructs the internal hull by intersecting all connected regions containing the corresponding leaf neighbours. Connectivity is proved equivalent to the local parent condition by constructing finite walks and using the separation at a parent edge. Two different states of one character cannot share a leaf.

`Attains` indexes a family by `Fin k`. Indexing permits repeated characters. Repetitions cannot reduce the minimum because a duplicate constraint can be dropped. The same applies to a character with only one state. `Optimal` requires both an attaining family and a lower bound on every attaining family. `ExactAt` quantifies over all finite types of labels and internal vertices of the indicated leaf count. The proof uses the full label-preserving, unrooted notion of `SameTree`.

## Proof outline

1. **Reconstruction.** Each pair of coordinates at an internal vertex represents an intersection of two state regions in a competitor. Leaf attachments supply the first facts. A change in one coordinate leaves every other pair unchanged. Two disjoint regions of the changed coordinate also force any two unchanged regions meeting both of them to intersect. When every pair holds, subtree Helly gives a mark for each target vertex. The marks are distinct and the degree sum forces them to cover the competitor. The common coordinates of an edge recover its endpoints. This is `full_unique` and `Cuts.defines_of_full` in [SempleSteel.lean](SempleSteel.lean).
2. **Branch induction.** [SharpUpper.lean](SharpUpper.lean) orients the core at a cherry. A row lists signatures that the branch can realize. Each signature specifies a stem colour, edge counts up to a common offset, and the pairs that could still be missing. It supplies both an upward guarantee and a guarantee of completion when the unchanged pairs arrive from the parent. `Cert.rooted_model` shows how the two passes force every pair. Common offsets preserve the difference between colour counts.
3. **Four and five colours.** `Cert.Check.bookOf` interprets recipe data as rows with proved combination rules, including colour permutations. `four_checked` and `five_checked` evaluate the sound checker on the explicit lists in [Finite.lean](Finite.lean) using `decide +kernel`. Every output option has a witness. Thus the finite verification applies by induction to arbitrarily large trees. The earlier standalone tests in Finite.lean are retained for comparison.
4. **Six or more colours.** `Cert.Wide.book` replaces the table by a symbolic family. A branch reserves a sibling colour as well as its stem. The colours used once above the minimum form a high set. If this set is nonempty the stem is high, and the sibling may be high only when the set has at least four members. Each child reserves the other child's stem. When the loads overflow the palette, partition the missing colours. If that set is too small to select two separate stems, the overlap is large enough to supply both. This gives one proof for every $k\ge6$. The older separate packing argument for $k\ge16$ is unnecessary for this route.
5. **Sharpness.** [SharpThreshold.lean](SharpThreshold.lean) directly proves the special family of the [Huber, Linz, Moulton and Semple snowflake obstruction](https://www.math.canterbury.ac.nz/~c.semple/papers/HLMS23.pdf#page=3) needed here. Six outer vertices attach in pairs to three joints around a hub. A chain of $3r-12$ extra internal vertices at one outer vertex gives exactly $3r$ leaves. Contracting an undistinguished edge would preserve all characters, and pruning a state hull rules out two incident edges distinguished by the same character at a leaf-free vertex. Three characters therefore force a local colouring. Move each outer vertex to the joint whose hub edge bears the third colour, distinct from the two colours along its old path to the hub. Each new joint gets two outer vertices. For the character of joint $j$, the old hub state goes to $j$, and the old state at $j$ occupies the new hub and the other two joints. The outer regions stay fixed. `Snow.restore` verifies connectivity and `Snow.changed` proves that no leaf-preserving isomorphism survives. The counting target here is three.

## Using the construction

`Build.generate T tip r k` takes a core on `Fin m` and a leaf attachment function. Use `k = target n r`. A fifth argument `some c` optionally supplies a colouring indexed by the deeper endpoint of each edge, with the root entry ignored. `Build.check` checks properness, capacity and closure of pair facts. `Build.accepted` proves correctness for an accepted colouring. A failed check on a candidate gives no impossibility result.

With an absent or rejected hint the function searches the finite space of colourings depth first. **This fallback is exponential.** Its purpose is a verified total construction on valid inputs. The earlier [Python algorithm](construct.py) can supply candidate colourings. The Lean proof is independent of its implementation. [Examples.lean](Examples.lean) includes a binary 13-leaf snowflake with a four-colour hint, checks on paths, and small tests of the fallback. The printed examples are runtime tests separate from the general proof.

## Reproduction

Use Lean 4.33.1 and Mathlib v4.33.1 (tested at commit `0df444a360eaa60ab8c11dca51a86af692955474`). From the root of a Lake project with that dependency built, run the following Bash commands after adjusting the source path. Keep the working directory fixed so relative paths from Lake still resolve.

```sh
set -eu
src=/absolute/path/to/research/semple-steel
out="$(mktemp -d)"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
modules=(SempleSteel Finite SharpUpper SharpThreshold Construction Examples)
for f in "${modules[@]}"
do
  lean --root="$src" -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$out/$f.olean" "$src/$f.lean"
done
"$(lean --print-prefix)/bin/leanchecker" --verbose "${modules[@]}"
```

The six files were compiled locally in this order into a fresh directory against the cached dependencies. Lean's `leanchecker` also replayed all six modules successfully. `sharp_threshold`, `threshold_iff`, `sharp_upper` and `Build.explicit_upper` each report only `propext`, `Classical.choice` and `Quot.sound`. The replay uses Lean's own kernel. Independent mathematical review and project acceptance remain separate.
