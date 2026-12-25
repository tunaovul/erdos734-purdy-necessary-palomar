# Necessary conditions for Erdős–Purdy designs (Erdős #734) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of two
necessary conditions for [Erdős problem #734](https://www.erdosproblems.com/734), the Erdős–Purdy
problem. The problem asks whether, for all large $n$, some non-trivial pairwise balanced design on
$n$ points has every block size occurring $O(\sqrt n)$ times. It is open, and this entry does not
answer it. It proves what any such design must look like.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

Fix $C > 0$ and $\varepsilon > 0$. For all large $n$, in every non-trivial pairwise balanced
design on $n$ points in which every block size occurs at most $C\sqrt n$ times,

1. every block has at most $\big(\tfrac32 (C/3)^{1/3} + \varepsilon\big)\sqrt n$ points, and
2. every point lies on at least $\big((3/C)^{1/3} - \varepsilon\big)\sqrt n$ blocks.

The first constant is about $1.040\thinspace  C^{1/3}$. At $C = 3$, the smallest value that the known
lower bound allows, the leading constants are $\tfrac32$ and $1$: the bounds are $(\tfrac32 + \varepsilon)\sqrt n$ and
$(1 - \varepsilon)\sqrt n$. `Challenge.lean` imports
Mathlib only:

```lean
def Finset.IsPairwiseBalancedDesign {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, 2 ≤ e.card) ∧
    ∀ S : Finset V, S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e

theorem Erdos734PurdyNecessary.erdos_734_variants_necessary_conditions
    (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
        (∀ e ∈ H, e.card < n) →
        (∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
        (∀ e ∈ H, (e.card : ℝ) ≤ (3 / 2 * (C / 3) ^ ((1 : ℝ) / 3) + ε) * Real.sqrt n) ∧
        (∀ x : Fin n, ((3 / C) ^ ((1 : ℝ) / 3) - ε) * Real.sqrt n ≤ ({e ∈ H | x ∈ e}.card : ℝ))
```

The definition and the three hypotheses (a pairwise balanced design, no block equal to the whole
point set, every block size at most $C\sqrt n$ times, for all large $n$) are those of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `54914c8e4fcb429392af49d784274db329ae9feb`: `Erdos734.erdos_734` in
`FormalConjectures/ErdosProblems/734.lean`, and `Finset.IsPairwiseBalancedDesign` in
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`, copied in the same source
form. Cube roots are real powers of positive reals.

For $C < 3$ the hypotheses cannot hold for large $n$, because some block size occurs at least
$(3 - o(1))\sqrt n$ times, so the theorem is then vacuous. The proof does not use that bound. A negative
answer to #734 would mean that, for each fixed $C$, qualifying designs fail to exist for arbitrarily
large $n$. They could still exist for infinitely many $n$, and there the bounds apply.

## Layout

- `Challenge.lean`: the definition and the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos734PurdyNecessary.necessary_conditions`.
- `Erdos734PurdyNecessary/Statement.lean`: the copied definition and
  `Erdos734PurdyNecessary.statement`, the statement written with `∀` and `→`.
- `Erdos734PurdyNecessary/Proof.lean`: the proof (470 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

Write $s = \sqrt n$, $M = C s$, $\theta = (3/C)^{1/3}$ and $\kappa = \tfrac32 (C/3)^{1/3}$, so that
$C\theta^3 = 3$ and $\kappa\theta = \tfrac32$. Two blocks share at most one point. So a point $y$ off
a block $L$ lies on at least $|L|$ blocks meeting $L$, and every block missing $y$ has at most as
many points as $y$ has blocks (`card_le_deg`).

1. Knapsack (`knap_lower`). If every value occurs at most $M$ times among non-negative integers
   $a_i$, then $T\sum a_i - \sum a_i^2 \le M T^3/6$ for every integer $T \ge 0$, because
   $\sum a_i (T - a_i) \le M\sum_{t \le T} t(T - t)$.
2. One block (`key1`). Let $L$ be a block with $K$ points and $u = n - K$. The blocks meeting $L$
   other than $L$ have $a_e = |e| - 1$ points off $L$. Counting flags gives $\sum a_e \ge K u$,
   counting ordered pairs off $L$ gives $\sum a_e(a_e - 1) \le u(u - 1)$, and step 1 gives
   $(T - 1) K u \le u^2 - u + M T^3/6$ for every integer $T \ge 1$.
3. Largest block (`part1`). $T = 3$ gives $u \ge n/2$ for large $n$. Then
   $T = \lfloor\theta s\rfloor$ gives $(T - 1) K u \le u^2 + n^2/2 \le \tfrac32 n u$, so
   $(\theta s - 2) K \le \tfrac32 n$ and $K \le (\kappa + o(1)) s$.
4. Point degrees (`key2`, `part2`). Let $x$ lie on $r$ blocks. Counting ordered pairs block by
   block, with blocks missing $x$ of size at most $r$ and blocks through $x$ of size at most
   $B = (\kappa + 1)s$ (step 3), gives $n^2 - n \le M r^3/3 + r B^2$. If
   $r \le (\theta - \varepsilon) s$, the right side is at most $(1 - \delta) n^2 + O(s^3)$ with
   $\delta = 1 - C(\theta - \varepsilon)^3/3 > 0$, which fails for large $n$.

This repository is a port of the proof in the Erdős Hunter workspace (Lean v4.33.1, built against
formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` alone, and the module system. The
mathematical argument is unchanged. The changes are:

- `Finset.IsPairwiseBalancedDesign` is copied into `Erdos734PurdyNecessary/Statement.lean` instead
  of being imported from formal-conjectures, and `Statement.lean` imports Mathlib.
- The namespace is `Erdos734PurdyNecessary`, and the final theorem is called
  `necessary_conditions`.
- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`. The text of the proof is otherwise unchanged. It builds on Mathlib
  `v4.35.0` without edits.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

## What is new

A literature search on 2026-12-16 (arXiv, MathOverflow, GitHub issues, code and repositories,
Zenodo preprints read in full, Palomar, Left to Solve, erdosproblems.com) gave the following picture.

- **Part (1), the block constant $\tfrac32 (C/3)^{1/3}$**, is not stated anywhere, but it follows
  from two inequalities in A. Agustin's preprint
  ([doi:10.5281/zenodo.25118116](https://doi.org/10.5281/zenodo.25118116), 2026-12-12, §2–3),
  which uses them for a different purpose. Credit for the constant belongs there. What our work
  adds for part (1) is a short self-contained proof; as far as we know, its first Lean verification is the
  earlier repository [tunaovul/erdos734-purdy-necessary-lean](https://github.com/tunaovul/erdos734-purdy-necessary-lean),
  and this entry is its Palomar port.
- **Part (2), the pointwise degree bound $((3/C)^{1/3} - \varepsilon)\sqrt n$ for every point**,
  was found nowhere. Part (1) together with the standard bound $r_x \ge (n-1)/(K-1)$ (K the largest
  block size, as in B. L. Koch's preprint,
  [doi:10.5281/zenodo.25134586](https://doi.org/10.5281/zenodo.25134586)) gives only
  $\tfrac23 (3/C)^{1/3}\sqrt n$, so the constant here is a factor $3/2$ stronger.

Other related public work:

- [1337isnot1337/solved-conjectures#780](https://github.com/1337isnot1337/solved-conjectures/issues/780)
  (2026-11-26, unrefereed): some block size occurs at least $(3 - o(1))\sqrt n$ times, every block
  has $O(\sqrt n)$ points, and degrees are $O(n^{3/4})$. At $C = 3$ the leading constant $\tfrac32$
  follows in a few lines from its `profiles.md`, which does not state it.
- R. R. Kawane ([doi:10.5281/zenodo.25137750](https://doi.org/10.5281/zenodo.25137750), Lean code
  in [mrsoarer-rgb/erdos-734](https://github.com/mrsoarer-rgb/erdos-734)): a block bound of about
  $(4C)^{1/3}\sqrt n \approx 1.587\thinspace  C^{1/3}\sqrt n$ and a degree upper bound.
- [BhavJain07/open-problems-results](https://github.com/BhavJain07/open-problems-results/blob/main/results/erdos-734/WRITEUP.md)
  (2026-12-03): a block bound $8C^{1/3}\sqrt n$, and degree at least the largest block size for
  points off a largest block, which implies a degree bound $\sqrt n/C$ for those points.

Both results here are elementary and may be folklore. Earlier references and corrections are
welcome.

## Provenance and AI use

The two bounds were first derived informally by an AI agent (Claude Fable 5.2) in a five-agent
research swarm on Erdős #734, by a different route (a global flag knapsack). The Lean proof was
written by a separate agent (Claude Fable 5.2) in a blind attempt given only the locked statement,
in about 20 minutes. It found the shorter local inequality of step 2 on its own. Claude Opus 5.5
orchestrated the swarm, drafted the formal statement, ran the literature searches and made this
port. All agents ran in Claude Code, inside a research harness with a locked statement,
kernel-checked verification and standard axioms only. No human wrote the mathematics or the Lean
proof. The human maintainer chose the problem and approved the formal statement before any
proving. See `formalization.yaml` for details.

## References

- P. Erdős and G. Purdy, *Some combinatorial problems in the plane*, J. Combin. Theory Ser. A 25
  (1978), 205–210.
- P. Erdős, *On the combinatorial problems which I would most like to see solved*, Combinatorica 1
  (1981), 25–42.
- A. Gyárfás, *Erdős problems on irregularities of line sizes and point degrees*, in Paul Erdős and
  his Mathematics II, Bolyai Society Mathematical Studies 11 (2002), 367–373.
- R. R. Kawane, *Erdős Problem #734: Sharp Power-Law Lower Bounds, Refutation of the 1985 √r
  Conjecture, and Universal Subset Rigidity in Pairwise Balanced Designs*, Zenodo (2026),
  doi:10.5281/zenodo.25137750.
- [Erdős problem #734](https://www.erdosproblems.com/734)

## Licence

Apache-2.0 (`LICENSE`). The definition `Finset.IsPairwiseBalancedDesign` is copied from
formal-conjectures (Apache-2.0, copyright The Formal Conjectures Authors).
