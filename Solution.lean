module

public import Erdos734PurdyNecessary

/-!
# Necessary conditions for the Erdős–Purdy problem (Erdős #734): proof

The proof development is in `Erdos734PurdyNecessary/`, and `Erdos734PurdyNecessary/Proof.lean`
proves `Erdos734PurdyNecessary.necessary_conditions : Erdos734PurdyNecessary.statement`. The type
of `Erdos734PurdyNecessary.erdos_734_variants_necessary_conditions` below is the body of
`Erdos734PurdyNecessary.statement` (`Erdos734PurdyNecessary/Statement.lean`), with named binders
in place of `∀` and `→`, so the proof is that theorem. `Finset.IsPairwiseBalancedDesign`, copied
from formal-conjectures, is in `Erdos734PurdyNecessary/Statement.lean`.

Comparator checks that `Erdos734PurdyNecessary.erdos_734_variants_necessary_conditions` has the
same type here as in `Challenge.lean`, that the definitions it uses agree, and that the proof uses
only `propext`, `Classical.choice` and `Quot.sound`.
-/

public section

open Filter

namespace Erdos734PurdyNecessary

/-- **Necessary conditions for an Erdős–Purdy design.** See `Challenge.lean`. -/
theorem erdos_734_variants_necessary_conditions (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
        (∀ e ∈ H, e.card < n) →
        (∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
        (∀ e ∈ H, (e.card : ℝ) ≤ (3 / 2 * (C / 3) ^ ((1 : ℝ) / 3) + ε) * Real.sqrt n) ∧
        (∀ x : Fin n, ((3 / C) ^ ((1 : ℝ) / 3) - ε) * Real.sqrt n ≤ ({e ∈ H | x ∈ e}.card : ℝ)) :=
  necessary_conditions C hC ε hε

end Erdos734PurdyNecessary
