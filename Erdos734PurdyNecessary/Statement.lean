/-
`Finset.IsPairwiseBalancedDesign` below is copied verbatim from google-deepmind/formal-conjectures,
commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Necessary conditions for the Erdős–Purdy problem (Erdős #734): statement

Erdős #734 (the Erdős–Purdy problem) asks for non-trivial pairwise balanced designs on `n` points
in which every block size occurs `O(√n)` times. This statement says what any such design must look
like. Fix `C > 0` and `ε > 0`. For all large `n`, in every non-trivial pairwise balanced design on
`n` points in which every block size occurs at most `C √n` times,

1. every block has at most `((3/2)(C/3)^{1/3} + ε) √n` points, and
2. every point lies on at least `((3/C)^{1/3} - ε) √n` blocks.

The design notion, the non-triviality condition `∀ e ∈ H, e.card < n` and the multiplicity bound
`({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n`, with the quantifier `∀ᶠ n in atTop`, are
those of google-deepmind/formal-conjectures at commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjectures/ErdosProblems/734.lean`. The definition `Finset.IsPairwiseBalancedDesign` is
copied here so that the development depends on Mathlib only. `Challenge.lean` restates it in the
same source form, and Comparator checks that the copies are the same terms. Cube roots are real
powers `x ^ ((1 : ℝ) / 3)` of positive reals.

The body of `statement` is the type of `erdos_734_variants_necessary_conditions` in
`Challenge.lean`, written with `∀` and `→` in place of named binders.

Edge cases:
* For `C < 3` no such design exists for large `n` (the known lower bound `(3 - o(1)) √n`), so the
  statement then holds vacuously. The proof does not use that bound.
* If the Erdős–Purdy problem has a negative answer, the statement is vacuous for large `n` for
  every `C`. It is a necessary-conditions theorem, not an existence claim.
* `C = 3` gives the bounds `(3/2) √n` for block sizes and `√n` for point degrees.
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

/-- Necessary conditions for an Erdős–Purdy design. See the module docstring. -/
def statement : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
      (∀ e ∈ H, e.card < n) →
      (∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
      (∀ e ∈ H, (e.card : ℝ) ≤ (3 / 2 * (C / 3) ^ ((1 : ℝ) / 3) + ε) * Real.sqrt n) ∧
      (∀ x : Fin n, ((3 / C) ^ ((1 : ℝ) / 3) - ε) * Real.sqrt n ≤ ({e ∈ H | x ∈ e}.card : ℝ))

end Erdos734PurdyNecessary
