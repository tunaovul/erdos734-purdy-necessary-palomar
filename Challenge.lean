/-
`Finset.IsPairwiseBalancedDesign` below is copied verbatim from google-deepmind/formal-conjectures,
commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Necessary conditions for the Erdős–Purdy problem (Erdős Problem #734): statement

Erdős Problem #734 (the Erdős–Purdy problem) asks whether, for all large `n`, there is a
non-trivial pairwise balanced design on `n` points in which every block size occurs `O(√n)` times.
The question is open. This theorem says what any such design must look like:

* `Erdos734PurdyNecessary.erdos_734_variants_necessary_conditions`: fix `C > 0` and `ε > 0`. For
  all large `n`, in every non-trivial pairwise balanced design on `n` points in which every block
  size occurs at most `C √n` times, every block has at most `((3/2)(C/3)^{1/3} + ε) √n` points,
  and every point lies on at least `((3/C)^{1/3} - ε) √n` blocks.

## Conventions

* The design notion, the non-triviality condition and the multiplicity bound are those of
  google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/734.lean` (commit
  54914c8e). `H.IsPairwiseBalancedDesign` says that every block has at least two points and every
  2-set of points lies in exactly one block. Non-trivial means `∀ e ∈ H, e.card < n`: no block is
  the whole point set. The multiplicity bound is
  `∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n`, and `∀ᶠ n in atTop` means "for
  all large `n`", as in formal-conjectures' `erdos_734`. The definition
  `Finset.IsPairwiseBalancedDesign` is restated here in the same source form because a Challenge
  may import only Mathlib. Comparator checks that it is the same term as the copy used by the
  proof.
* The number of blocks through a point `x` is `({e ∈ H | x ∈ e}.card : ℝ)`. Cube roots are real
  powers `x ^ ((1 : ℝ) / 3)` of positive reals.
* For `C < 3` no such design exists for large `n` (the known lower bound `(3 - o(1)) √n` on the
  largest multiplicity), so the theorem then holds vacuously. The proof does not use that bound.
  A negative answer to the Erdős–Purdy problem would mean that, for each fixed `C`, qualifying
  designs fail to exist for arbitrarily large `n`; they could still exist for infinitely many `n`,
  and there the bounds apply. It is a necessary-conditions theorem, not an existence claim. At `C = 3` the leading
  constants are `3/2` for block sizes and `1` for point degrees: the bounds are `(3/2 + ε) √n` and
  `(1 − ε) √n`.
* Written with `∀` and `→` in place of named binders, the type is the body of the proposition
  `Erdos734PurdyNecessary.statement` in `Erdos734PurdyNecessary/Statement.lean`, which the proof
  development proves.
-/

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A pairwise balanced design, permitting a block equal to the ground set. -/
def IsPairwiseBalancedDesign (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, 2 ≤ e.card) ∧
    ∀ S : Finset V, S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e

end Finset

open Filter

namespace Erdos734PurdyNecessary

/-- **Necessary conditions for an Erdős–Purdy design.** Fix `C > 0` and `ε > 0`. For all large
`n`, in every non-trivial pairwise balanced design on `n` points in which every block size occurs
at most `C √n` times, every block has at most `((3/2)(C/3)^{1/3} + ε) √n` points and every point
lies on at least `((3/C)^{1/3} - ε) √n` blocks. -/
theorem erdos_734_variants_necessary_conditions (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
        (∀ e ∈ H, e.card < n) →
        (∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
        (∀ e ∈ H, (e.card : ℝ) ≤ (3 / 2 * (C / 3) ^ ((1 : ℝ) / 3) + ε) * Real.sqrt n) ∧
        (∀ x : Fin n, ((3 / C) ^ ((1 : ℝ) / 3) - ε) * Real.sqrt n ≤ ({e ∈ H | x ∈ e}.card : ℝ)) := by
  sorry

end Erdos734PurdyNecessary
