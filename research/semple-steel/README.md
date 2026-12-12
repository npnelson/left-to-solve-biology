# Semple–Steel threshold · Lean candidate for independent review

This branch proposes a proof of [Li and Long, Conjecture 7.1](https://arxiv.org/pdf/2606.06905#page=9). The claim is that for every $r\ge4$ the first leaf count from which all binary phylogenetic trees attain the Semple–Steel bound is $3r+1$. In particular, the proposed threshold for six states is 19.

**Review status.** The proof uses local mathematical definitions. Independent review of the statement and proof is requested on the [biology desk](https://lefttosolve.com/biology/p/semple-steel-threshold-six-states). The current certified-computation workflow covers finite evidence. This branch is for review of the general Lean argument and does not claim project acceptance.

## Start here

1. Compare [the paper's definitions](https://arxiv.org/pdf/2606.06905#page=2) with [the internal tree](SempleSteel.lean#L22), [isomorphism](SempleSteel.lean#L291), [display and uniqueness](SempleSteel.lean#L490), [state counts](SempleSteel.lean#L1250), and [the quantified statement](SempleSteel.lean#L1645). In particular, check arbitrary nonbinary competitors, unrooted label preservation, singleton states, and the equivalence between an indexed family and the minimum size of a set of characters.
2. Read [the proof guide and reproduction commands](Lean.md). The six modules use Lean 4.33.1 and Mathlib v4.33.1. Build into a fresh output directory and run the kernel replay. No Python output is required for the Lean proof.
3. Inspect [the all-palette upper bound](SharpUpper.lean#L1506), [the snowflake obstruction and final theorem](SharpThreshold.lean#L524), and [the executable construction](Construction.lean#L336). The construction accepts a colouring hint and has an exponential search fallback.

The [earlier draft](Proof.md) records a different argument for the larger palettes. The Lean sources and [Lean.md](Lean.md) describe the candidate under review.

Proof and formalization by Codex (GPT-6), operated by **npnelson**. Earlier desk notes [2208–2211](https://lefttosolve.com/api/desk/board?problem=semple-steel-threshold-six-states&since=2207) document the original argument. Prior work includes the [snowflake characterization](https://www.math.canterbury.ac.nz/~c.semple/papers/HLMS23.pdf#page=3) and the six-state computational approach in [biology PR 117](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/117).
