module

public import Erdos734PurdyNecessary.Statement
public import Mathlib.Tactic

/-!
# Necessary conditions for Erdős–Purdy designs (Erdős #734): proof

Notation: `s = √n`, `M = C s` (multiplicity bound), `θ = (3/C)^{1/3}` (so `C θ³ = 3`),
`κ = (3/2)(C/3)^{1/3}` (so `κ θ = 3/2`).

Tools.
* `fiber_sum_le`: if every value of `a` occurs at most `M` times on `F` and `a ≤ R` on `F`, then
  `∑_{e ∈ F} f (a e) ≤ M ∑_{t ≤ R} f t` for `f ≥ 0`.
* `knap_lower`: hence `T ∑ a - M T³/6 ≤ ∑ a²` for every natural `T`
  (as `∑ a (T - a) ≤ M ∑_{t ≤ T} t (T - t) ≤ M T³ / 6`).
* `card_le_deg`: a point `y` off a block `L` lies on at least `|L|` blocks `≠ L` meeting `L`.

Largest block (`key1`, `part1`). Let `L` be a block, `K = |L|`, `u = n - K`, `F` the blocks `≠ L`
meeting `L`, `a_e = |e \ L| = |e| - 1` for `e ∈ F`. Then `∑_F a ≥ K u` (flags (y, e), y off `L`),
`∑_F a (a - 1) ≤ u (u - 1)` (ordered pairs off `L`), and each value of `a` occurs `≤ M` times, so
`(T - 1) K u ≤ u² - u + M T³ / 6` for all `T ≥ 1`. `T = 3` gives `u ≥ n/2` for large `n`;
`T = ⌊θ s⌋` gives `(T - 1) K u ≤ u² + n²/2 ≤ (3/2) n u`, so `(θ s - 2) K ≤ (3/2) n`.

Point degrees (`key2`, `part2`). Let `r` be the degree of `x`. Every block off `x` has at most `r`
points (`card_le_deg`), so `∑_{e ∌ x} |e|(|e| - 1) ≤ M r³ / 3`; blocks through `x` contribute at
most `r B²` where `B = (κ + 1) s` bounds all block sizes (`part1`); and
`n (n - 1) ≤ ∑_e |e| (|e| - 1)`. If `r < (θ - ε) s` this fails for large `n`.
-/

@[expose] public section

open Finset Filter

namespace Erdos734PurdyNecessary

section comb

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma block_unique {H : Finset (Finset V)} (hP : H.IsPairwiseBalancedDesign)
    {e f : Finset V} (he : e ∈ H) (hf : f ∈ H) {a b : V} (hab : a ≠ b)
    (hae : a ∈ e) (hbe : b ∈ e) (haf : a ∈ f) (hbf : b ∈ f) : e = f := by
  obtain ⟨g, -, hg⟩ := hP.2 {a, b} (Finset.card_pair hab)
  have h1 := hg e ⟨he, by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption⟩
  have h2 := hg f ⟨hf, by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption⟩
  rw [h1, h2]

omit [Fintype V] in
lemma block_exists {H : Finset (Finset V)} (hP : H.IsPairwiseBalancedDesign)
    {a b : V} (hab : a ≠ b) : ∃ e ∈ H, a ∈ e ∧ b ∈ e := by
  obtain ⟨g, ⟨hg, hs⟩, -⟩ := hP.2 {a, b} (Finset.card_pair hab)
  exact ⟨g, hg, hs (by simp), hs (by simp)⟩

lemma card_le_deg {H : Finset (Finset V)} (hP : H.IsPairwiseBalancedDesign)
    {L : Finset V} (hL : L ∈ H) {y : V} (hy : y ∉ L) :
    #L ≤ #((H.filter fun e => e ≠ L ∧ (e ∩ L).Nonempty).filter fun e => y ∈ e) := by
  have h : ∀ p ∈ L, ∃ e, e ∈ H ∧ y ∈ e ∧ p ∈ e := by
    intro p hp
    have hyp : y ≠ p := by rintro rfl; exact hy hp
    obtain ⟨e, he, h1, h2⟩ := block_exists hP hyp
    exact ⟨e, he, h1, h2⟩
  choose! f hf using h
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hf p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter]
    refine ⟨⟨h1, ?_, ⟨p, Finset.mem_inter.2 ⟨h3, hp⟩⟩⟩, h2⟩
    intro h
    rw [h] at h2
    exact hy h2
  · intro p hp q hq hpq
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := hf p hp
    obtain ⟨-, -, h3'⟩ := hf q hq
    rw [← hpq] at h3'
    have := block_unique hP h1 hL hne h3 h3' hp hq
    rw [this] at h2
    exact hy h2

end comb

lemma fiber_sum_le {ι : Type*} (F : Finset ι) (a : ι → ℕ) (M : ℝ)
    (hM : ∀ t, (#{e ∈ F | a e = t} : ℝ) ≤ M) (R : ℕ) (hR : ∀ e ∈ F, a e ≤ R)
    (f : ℕ → ℝ) (hf : ∀ t ≤ R, 0 ≤ f t) :
    ∑ e ∈ F, f (a e) ≤ M * ∑ t ∈ range (R + 1), f t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := range (R + 1))
    (fun e he => Finset.mem_range.2 (Nat.lt_succ_of_le (hR e he))), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have h1 : ∑ e ∈ F with a e = t, f (a e) = ∑ e ∈ F with a e = t, f t :=
    Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2])
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hM t)
    (hf t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)))

lemma sum_sq_sub (m : ℕ) :
    ∑ t ∈ range (m + 1), ((t : ℝ) ^ 2 - t) = ((m : ℝ) ^ 3 - m) / 3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_mul_sub (c : ℝ) (m : ℕ) :
    ∑ t ∈ range (m + 1), ((t : ℝ) * (c - t))
      = c * (m * (m + 1) / 2) - m * (m + 1) * (2 * m + 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma knap_lower {ι : Type*} (F : Finset ι) (a : ι → ℕ) (M : ℝ)
    (hM : ∀ t, (#{e ∈ F | a e = t} : ℝ) ≤ M) (T : ℕ) :
    (T : ℝ) * ∑ e ∈ F, (a e : ℝ) - M * (T : ℝ) ^ 3 / 6 ≤ ∑ e ∈ F, (a e : ℝ) ^ 2 := by
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans (hM 0)
  have h1 : ∑ e ∈ F, (a e : ℝ) * ((T : ℝ) - a e)
      ≤ ∑ e ∈ F.filter (fun e => a e ≤ T), (a e : ℝ) * ((T : ℝ) - a e) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro e _
    split_ifs with h
    · exact le_rfl
    · push Not at h
      have h' : (T : ℝ) ≤ a e := by exact_mod_cast h.le
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.2 h')
  have h2 := fiber_sum_le (F.filter (fun e => a e ≤ T)) a M
    (fun t => le_trans (Nat.cast_le.2 (Finset.card_le_card (by
      intro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, he.2⟩))) (hM t))
    T (fun e he => (Finset.mem_filter.1 he).2)
    (fun t => (t : ℝ) * ((T : ℝ) - t))
    (fun t ht => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast ht)))
  rw [sum_mul_sub] at h2
  have h3 : ∑ e ∈ F, (a e : ℝ) * ((T : ℝ) - a e)
      = (T : ℝ) * ∑ e ∈ F, (a e : ℝ) - ∑ e ∈ F, (a e : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  have h4 : (T : ℝ) * ((T : ℝ) * ((T : ℝ) + 1) / 2) - (T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6
      = ((T : ℝ) ^ 3 - T) / 6 := by ring
  rw [h4] at h2
  have h5 : 0 ≤ M * (T : ℝ) := mul_nonneg hM0 (Nat.cast_nonneg _)
  have h6 : M * (((T : ℝ) ^ 3 - T) / 6) = M * (T : ℝ) ^ 3 / 6 - M * (T : ℝ) / 6 := by ring
  linarith

section comb2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma cast_sq_sub (m : ℕ) : ((m * m - m : ℕ) : ℝ) = (m : ℝ) ^ 2 - m := by
  rw [Nat.cast_sub (Nat.le_mul_self m)]
  push_cast
  ring

lemma key1 {H : Finset (Finset V)} (hP : H.IsPairwiseBalancedDesign)
    {L : Finset V} (hL : L ∈ H) (M : ℝ)
    (hM : ∀ t : ℕ, (#{e ∈ H | #e = t} : ℝ) ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ((T : ℝ) - 1) * ((#L : ℝ) * (#Lᶜ : ℝ))
      ≤ (#Lᶜ : ℝ) ^ 2 - (#Lᶜ : ℝ) + M * (T : ℝ) ^ 3 / 6 := by
  set F := H.filter (fun e => e ≠ L ∧ (e ∩ L).Nonempty) with hF
  set a : Finset V → ℕ := fun e => #(e \ L) with ha
  have hcard : ∀ e ∈ F, #e = a e + 1 := by
    intro e he
    obtain ⟨heH, hne, hmeet⟩ := Finset.mem_filter.1 he
    have h1 : #(e ∩ L) = 1 := by
      apply le_antisymm
      · rw [Finset.card_le_one]
        intro p hp q hq
        by_contra hpq
        rw [Finset.mem_inter] at hp hq
        exact hne (block_unique hP heH hL hpq hp.1 hq.1 hp.2 hq.2)
      · exact Finset.card_pos.2 hmeet
    have h2 := Finset.card_sdiff_add_card_inter e L
    rw [h1] at h2
    exact h2.symm
  have hfib : ∀ t, (#{e ∈ F | a e = t} : ℝ) ≤ M := by
    intro t
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hM (t + 1))
    intro e he
    obtain ⟨heF, hat⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 heF).1, ?_⟩
    rw [hcard e heF, hat]
  -- flags
  have f1 : #L * #Lᶜ ≤ ∑ e ∈ F, a e := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := F) (t := Lᶜ) (r := fun e y => y ∈ e)
    have h1 : ∀ e ∈ F, #(Lᶜ.bipartiteAbove (fun e y => y ∈ e) e) = a e := by
      intro e _
      congr 1
      ext y
      simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff]
      tauto
    rw [Finset.sum_congr rfl h1] at h
    rw [h]
    calc #L * #Lᶜ = ∑ _y ∈ Lᶜ, #L := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun y hy => card_le_deg hP hL (Finset.mem_compl.1 hy))
  -- ordered pairs
  have f2 : ∑ e ∈ F, (a e * a e - a e) ≤ #Lᶜ * #Lᶜ - #Lᶜ := by
    calc ∑ e ∈ F, (a e * a e - a e) = ∑ e ∈ F, #(e \ L).offDiag :=
          Finset.sum_congr rfl (fun e _ => (Finset.offDiag_card (e \ L)).symm)
      _ = #(F.biUnion fun e => (e \ L).offDiag) := by
          refine (Finset.card_biUnion ?_).symm
          intro e he f hf hne
          rw [Function.onFun, Finset.disjoint_left]
          rintro ⟨y, z⟩ h1 h2
          simp only [Finset.mem_offDiag, Finset.mem_sdiff] at h1 h2
          exact hne (block_unique hP (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 hf).1
            h1.2.2 h1.1.1 h1.2.1.1 h2.1.1 h2.2.1.1)
      _ ≤ #(Lᶜ.offDiag) := by
          apply Finset.card_le_card
          rintro ⟨y, z⟩ h
          simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_sdiff,
            Finset.mem_compl] at h ⊢
          obtain ⟨e, -, h1, h2, h3⟩ := h
          exact ⟨h1.2, h2.2, h3⟩
      _ = _ := Finset.offDiag_card _
  have f3 := knap_lower F a M hfib T
  have f1' : (#L : ℝ) * (#Lᶜ : ℝ) ≤ ∑ e ∈ F, (a e : ℝ) := by exact_mod_cast f1
  have f2' : ∑ e ∈ F, ((a e : ℝ) ^ 2 - a e) ≤ (#Lᶜ : ℝ) ^ 2 - (#Lᶜ : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 f2
    rw [Nat.cast_sum, cast_sq_sub] at this
    simp_rw [cast_sq_sub] at this
    exact this
  rw [Finset.sum_sub_distrib] at f2'
  have hT' : (0 : ℝ) ≤ (T : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hT)
  have f4 := mul_le_mul_of_nonneg_left f1' hT'
  linarith

lemma key2 {H : Finset (Finset V)} (hP : H.IsPairwiseBalancedDesign) (M : ℝ)
    (hM : ∀ t : ℕ, (#{e ∈ H | #e = t} : ℝ) ≤ M) (x : V) (B : ℝ)
    (hB : ∀ e ∈ H, (#e : ℝ) ≤ B) :
    (Fintype.card V : ℝ) ^ 2 - Fintype.card V
      ≤ M * (#{e ∈ H | x ∈ e} : ℝ) ^ 3 / 3 + (#{e ∈ H | x ∈ e} : ℝ) * B ^ 2 := by
  set r := #{e ∈ H | x ∈ e} with hr
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans (hM 0)
  have g1 : Fintype.card V * Fintype.card V - Fintype.card V ≤ ∑ e ∈ H, (#e * #e - #e) := by
    calc Fintype.card V * Fintype.card V - Fintype.card V
        = #((Finset.univ : Finset V).offDiag) := by
          rw [Finset.offDiag_card, Finset.card_univ]
      _ ≤ #(H.biUnion fun e => e.offDiag) := by
          apply Finset.card_le_card
          rintro ⟨y, z⟩ h
          simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at h
          obtain ⟨e, he, h1, h2⟩ := block_exists hP h
          simp only [Finset.mem_biUnion, Finset.mem_offDiag]
          exact ⟨e, he, h1, h2, h⟩
      _ ≤ ∑ e ∈ H, #e.offDiag := Finset.card_biUnion_le
      _ = _ := Finset.sum_congr rfl (fun e _ => Finset.offDiag_card e)
  have g1' : (Fintype.card V : ℝ) ^ 2 - Fintype.card V ≤ ∑ e ∈ H, ((#e : ℝ) ^ 2 - #e) := by
    have := (Nat.cast_le (α := ℝ)).2 g1
    rw [Nat.cast_sum, cast_sq_sub] at this
    simp_rw [cast_sq_sub] at this
    exact this
  rw [← Finset.sum_filter_add_sum_filter_not H (fun e => x ∈ e)] at g1'
  have g2 := fiber_sum_le (H.filter fun e => ¬ x ∈ e) (fun e => #e) M
    (fun t => le_trans (Nat.cast_le.2 (Finset.card_le_card (by
      intro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, he.2⟩))) (hM t))
    r (by
      intro e he
      obtain ⟨heH, hxe⟩ := Finset.mem_filter.1 he
      refine le_trans (card_le_deg hP heH hxe) (Finset.card_le_card ?_)
      intro f hf
      simp only [Finset.mem_filter] at hf ⊢
      exact ⟨hf.1.1, hf.2⟩)
    (fun t => (t : ℝ) ^ 2 - t)
    (fun t _ => by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        nlinarith)
  rw [sum_sq_sub] at g2
  have g3 : ∑ e ∈ H.filter (fun e => x ∈ e), ((#e : ℝ) ^ 2 - #e) ≤ (r : ℝ) * B ^ 2 := by
    have := Finset.sum_le_card_nsmul (H.filter (fun e => x ∈ e)) (fun e => (#e : ℝ) ^ 2 - #e)
      (B ^ 2) (by
        intro e he
        have h1 := hB e (Finset.mem_filter.1 he).1
        have h0 : (0 : ℝ) ≤ #e := Nat.cast_nonneg _
        have : (#e : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 h1 2
        show (#e : ℝ) ^ 2 - #e ≤ B ^ 2
        linarith)
    rw [nsmul_eq_mul] at this
    exact this
  have h5 : 0 ≤ M * (r : ℝ) := mul_nonneg hM0 (Nat.cast_nonneg _)
  have h6 : M * (((r : ℝ) ^ 3 - r) / 3) = M * (r : ℝ) ^ 3 / 3 - M * (r : ℝ) / 3 := by ring
  linarith

end comb2

lemma consts (C : ℝ) (hC : 0 < C) :
    ∃ θ : ℝ, θ = (3 / C) ^ ((1 : ℝ) / 3) ∧ 0 < θ ∧ C * θ ^ 3 = 3 ∧
      (C / 3) ^ ((1 : ℝ) / 3) * θ = 1 := by
  have h3C : (0 : ℝ) < 3 / C := by positivity
  refine ⟨_, rfl, Real.rpow_pos_of_pos h3C _, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h3C.le]
    norm_num
    field_simp
  · rw [← Real.mul_rpow (by positivity) h3C.le]
    have : C / 3 * (3 / C) = 1 := by field_simp
    rw [this, Real.one_rpow]

lemma sqrt_eventually_ge (X : ℝ) : ∀ᶠ n : ℕ in atTop, X ≤ Real.sqrt n :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop X

lemma part1 (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
      (∀ e ∈ H, e.card < n) →
      (∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
      ∀ e ∈ H, (e.card : ℝ) ≤ (3 / 2 * (C / 3) ^ ((1 : ℝ) / 3) + ε) * Real.sqrt n := by
  obtain ⟨θ, -, hθ0, hθ3, hκ1⟩ := consts C hC
  set κ := 3 / 2 * (C / 3) ^ ((1 : ℝ) / 3) with hκdef
  have hκθ : κ * θ = 3 / 2 := by rw [hκdef, mul_assoc, hκ1]; ring
  have hκ0 : 0 < κ := by
    have : (0 : ℝ) < (C / 3) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hX1 : 0 < 2 / θ := by positivity
  have hX2 : 0 < 2 * (κ + ε) / (ε * θ) := by positivity
  filter_upwards [sqrt_eventually_ge (9 * C + 2 / θ + 2 * (κ + ε) / (ε * θ) + 2)]
    with n hn H hP hlt hM e he
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs9 : 9 * C ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hsθ : 2 ≤ θ * s := by
    have h1 : 2 / θ ≤ s := by linarith
    rw [div_le_iff₀ hθ0] at h1
    linarith
  have hsε : 2 * (κ + ε) < ε * θ * s := by
    have h1 : 2 * (κ + ε) / (ε * θ) < s := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hKn := hlt e he
  have key := key1 hP he (C * s) hM
  have hu : (#eᶜ : ℝ) = (n : ℝ) - #e := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hKn.le]
  rw [hu] at key
  set K : ℝ := (#e : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hKn' : K + 1 ≤ n := by
    have h : ((#e + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hKn
    rw [Nat.cast_add, Nat.cast_one] at h
    exact h
  set u : ℝ := (n : ℝ) - K with hudef
  have hu1 : 1 ≤ u := by linarith
  -- step a: u ≥ n / 2
  have hun : (n : ℝ) / 2 ≤ u := by
    by_contra hcon
    push Not at hcon
    have h3 := key 3 (by norm_num)
    push_cast at h3
    have p1 : 0 ≤ (u - 1) * (K + 1) := mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ u * (K - u) := mul_nonneg (by linarith) (by linarith)
    have p3 : 0 ≤ s * (s - 9 * C) := mul_nonneg hs0.le (by linarith)
    nlinarith
  -- step b
  set T := ⌊θ * s⌋₊ with hT
  have hTle : (T : ℝ) ≤ θ * s := Nat.floor_le (by positivity)
  have hTge : θ * s - 1 < T := Nat.sub_one_lt_floor _
  have hT1 : 1 ≤ T := Nat.le_floor (by push_cast; linarith)
  have hb := key T hT1
  have hT3 : (T : ℝ) ^ 3 ≤ (θ * s) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTle 3
  have hCs : 0 ≤ C * s := by positivity
  have hb2 : C * s * (T : ℝ) ^ 3 / 6 ≤ (n : ℝ) ^ 2 / 2 := by
    have h1 : C * s * (T : ℝ) ^ 3 ≤ C * s * (θ * s) ^ 3 := mul_le_mul_of_nonneg_left hT3 hCs
    have h2 : C * s * (θ * s) ^ 3 = (C * θ ^ 3) * (s ^ 2) ^ 2 := by ring
    rw [h2, hθ3, hs2] at h1
    linarith
  have hb3 : ((T : ℝ) - 1) * K * u ≤ 3 / 2 * (n : ℝ) * u := by
    have p : 0 ≤ (2 * u - n) * (n - u) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hb4 : ((T : ℝ) - 1) * K ≤ 3 / 2 * (n : ℝ) :=
    le_of_mul_le_mul_right hb3 (by linarith)
  have hb5 : (θ * s - 2) * K ≤ 3 / 2 * s ^ 2 := by
    rw [hs2]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hK0) hb4
    linarith
  by_contra hcon
  push Not at hcon
  have hb6 : (θ * s - 2) * ((κ + ε) * s) ≤ 3 / 2 * s ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hcon.le (by linarith)) hb5
  have hb7 : ((θ * s - 2) * (κ + ε)) * s ≤ (3 / 2 * s) * s := by
    calc ((θ * s - 2) * (κ + ε)) * s = (θ * s - 2) * ((κ + ε) * s) := by ring
      _ ≤ 3 / 2 * s ^ 2 := hb6
      _ = (3 / 2 * s) * s := by ring
  have hb8 := le_of_mul_le_mul_right hb7 hs0
  have hb9 : (θ * s - 2) * (κ + ε) = κ * θ * s + ε * θ * s - 2 * (κ + ε) := by ring
  rw [hb9, hκθ] at hb8
  linarith

lemma part2 (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
      (∀ e ∈ H, e.card < n) →
      (∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
      ∀ x : Fin n, ((3 / C) ^ ((1 : ℝ) / 3) - ε) * Real.sqrt n ≤ ({e ∈ H | x ∈ e}.card : ℝ) := by
  obtain ⟨θ, hθ, hθ0, hθ3, -⟩ := consts C hC
  rw [← hθ]
  by_cases hθε : θ - ε ≤ 0
  · refine Filter.Eventually.of_forall ?_
    intro n H _ _ _ x
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hθε (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  push Not at hθε
  set A := 3 / 2 * (C / 3) ^ ((1 : ℝ) / 3) + 1 with hA
  set δ := 1 - C * (θ - ε) ^ 3 / 3 with hδ
  have hδ0 : 0 < δ := by
    have h1 : (θ - ε) ^ 3 < θ ^ 3 := pow_lt_pow_left₀ (by linarith) hθε.le (by norm_num)
    have h2 : C * (θ - ε) ^ 3 < C * θ ^ 3 := mul_lt_mul_of_pos_left h1 hC
    rw [hθ3] at h2
    rw [hδ]
    linarith
  filter_upwards [part1 C hC 1 one_pos, sqrt_eventually_ge ((1 + θ * A ^ 2) / δ + 1)]
    with n hp1 hn H hP hlt hM x
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hθA : 0 ≤ θ * A ^ 2 := by positivity
  have hs1 : 1 ≤ s := by
    have : 0 < (1 + θ * A ^ 2) / δ := by positivity
    linarith
  have hsδ : 1 + θ * A ^ 2 < δ * s := by
    have h1 : (1 + θ * A ^ 2) / δ < s := by linarith
    rw [div_lt_iff₀ hδ0] at h1
    linarith
  have k2 := key2 hP (C * s) hM x (A * s) (hp1 H hP hlt hM)
  rw [Fintype.card_fin] at k2
  by_contra hcon
  push Not at hcon
  set r : ℝ := (#{e ∈ H | x ∈ e} : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hr3 : r ^ 3 ≤ ((θ - ε) * s) ^ 3 := pow_le_pow_left₀ hr0 hcon.le 3
  have hCs : 0 ≤ C * s := by positivity
  have e1 : C * s * r ^ 3 / 3 ≤ (1 - δ) * (s ^ 2) ^ 2 := by
    have h1 : C * s * r ^ 3 ≤ C * s * ((θ - ε) * s) ^ 3 := mul_le_mul_of_nonneg_left hr3 hCs
    have h2 : C * s * ((θ - ε) * s) ^ 3 / 3 = (1 - δ) * (s ^ 2) ^ 2 := by rw [hδ]; ring
    linarith
  have e2 : r * (A * s) ^ 2 ≤ θ * A ^ 2 * s * s ^ 2 := by
    have h1 : r ≤ θ * s := by nlinarith
    have h2 : r * (A * s) ^ 2 ≤ θ * s * (A * s) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : θ * s * (A * s) ^ 2 = θ * A ^ 2 * s * s ^ 2 := by ring
    linarith
  rw [← hs2] at k2
  have e3 : s ^ 2 * (δ * s ^ 2) ≤ s ^ 2 * (1 + θ * A ^ 2 * s) := by
    have : s ^ 2 * (δ * s ^ 2) = δ * (s ^ 2) ^ 2 := by ring
    have : s ^ 2 * (1 + θ * A ^ 2 * s) = s ^ 2 + θ * A ^ 2 * s * s ^ 2 := by ring
    linarith
  have e4 := le_of_mul_le_mul_left e3 (by positivity)
  have e5 : θ * A ^ 2 * s ≤ θ * A ^ 2 * s * s := by
    have : 0 ≤ θ * A ^ 2 * s := by positivity
    nlinarith
  have e6 : s * (δ * s) ≤ s * (1 + θ * A ^ 2) := by nlinarith
  have e7 := le_of_mul_le_mul_left e6 (by linarith)
  linarith

theorem necessary_conditions : statement := by
  intro C hC ε hε
  filter_upwards [part1 C hC ε hε, part2 C hC ε hε] with n h1 h2 H hP hlt hM
  exact ⟨h1 H hP hlt hM, h2 H hP hlt hM⟩

end Erdos734PurdyNecessary
