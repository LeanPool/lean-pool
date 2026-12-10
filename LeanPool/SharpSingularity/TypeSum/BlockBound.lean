/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.TypeBound

/-!
# The block-table refinement of the pairing Cauchy bound (estimate (15))

Partition the labels into blocks `blk : Γ → Bl`. Grouping the label maps of the coefficient
extraction by their block pattern `β = blk ∘ F`, each edge `j` of the pattern contributes the
block piece of the quadratic form between the blocks `β(j, 0)` and `β(j, 1)`. If each block
piece is bounded by `Bm I J` on the torus of radii `ρ`, then

  `|∑_σ ∏_s φ(lab s, lab (σ s))| ≤ ∏ c_a! / (m! 2^m) · ∑_β ∏_j Bm(β(j,0), β(j,1)) / ∏ ρ_a^{c_a}`,

the sum running over the patterns with the block counts of `lab`. With `Bm I J = w_I w_J f_IJ`
and `w` a probability vector, the pattern sum is at most the largest pattern product of `f`
(`pattern_sum_le`). For two blocks, every pattern has at least `c_L / 2` edges meeting `L`, and
at least `(c_L - c_T) / 2` edges inside `L` (`two_block_prod_le`).
-/

@[expose] public section


namespace SharpSingularity

open Finset

namespace PairingSum

variable {Γ Bl : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Bl] [DecidableEq Bl] {m : ℕ}

omit [DecidableEq Γ] in
theorem prod_sum_pairs (g : Fin m → Γ → Γ → ℂ) :
    ∏ j, ∑ a, ∑ b, g j a b = ∑ F : Fin m × Bool → Γ, ∏ j, g j (F (j, false)) (F (j, true)) := by
  classical
  have h1 : ∀ j, ∑ a, ∑ b, g j a b = ∑ G : Bool → Γ, g j (G false) (G true) := by
    intro j
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Equiv.boolArrowEquivProd Γ) _ _ (fun G => ?_)).symm
    simp [Equiv.boolArrowEquivProd]
  simp_rw [h1]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin m) Bool Γ).symm _ _ (fun G => rfl)

/-- The block piece of the torus polynomial at a grid point. -/
noncomputable def Qb (blk : Γ → Bl) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) {N : ℕ} [NeZero N] (I J : Bl)
    (k : Γ → ZMod N) : ℂ :=
  ∑ a ∈ univ.filter (fun a => blk a = I), ∑ b ∈ univ.filter (fun b => blk b = J),
    φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ZMod.stdAddChar (k a) * ZMod.stdAddChar (k b)

/-- The half summand, restricted to a block. -/
noncomputable def gb (blk : Γ → Bl) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) {N : ℕ} [NeZero N]
    (k : Γ → ZMod N) (I : Bl) (a b : Γ) : ℂ :=
  if blk a = I then φ a b * (ρ a : ℂ) * ZMod.stdAddChar (k a) else 0

omit [DecidableEq Γ] [Fintype Bl] in
theorem Qb_eq (blk : Γ → Bl) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) {N : ℕ} [NeZero N] (I J : Bl)
    (k : Γ → ZMod N) :
    Qb blk φ ρ I J k = ∑ a, ∑ b, gb blk φ ρ k I a b * gb blk φ ρ k J b a := by
  classical
  unfold Qb gb
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter]
  by_cases ha : blk a = I
  · simp only [ha, ↓reduceIte]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : blk b = J
    · simp only [hb, ↓reduceIte]; push_cast; ring
    · simp only [hb, ↓reduceIte, mul_zero]
  · simp only [ha, ↓reduceIte, zero_mul, sum_const_zero]

omit [DecidableEq Γ] [Fintype Bl] in
theorem prod_Qb (blk : Γ → Bl) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) {N : ℕ} [NeZero N]
    (β : Fin m × Bool → Bl) (k : Γ → ZMod N) :
    ∏ j, Qb blk φ ρ (β (j, false)) (β (j, true)) k =
      ∑ F : Fin m × Bool → Γ, ∏ u, gb blk φ ρ k (β u) (F u) (F (swT m u)) := by
  classical
  simp_rw [Qb_eq]
  rw [prod_sum_pairs (fun j a b => gb blk φ ρ k (β (j, false)) a b *
    gb blk φ ρ k (β (j, true)) b a)]
  refine sum_congr rfl fun F _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool]
  simp only [swT_apply, Bool.not_true, Bool.not_false]
  ring

omit [Fintype Bl] in
theorem prod_gb (blk : Γ → Bl) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) {N : ℕ} [NeZero N]
    (β : Fin m × Bool → Bl) (F : Fin m × Bool → Γ) (k : Γ → ZMod N) :
    ∏ u, gb blk φ ρ k (β u) (F u) (F (swT m u)) =
      if ∀ u, blk (F u) = β u then
        (∏ u, φ (F u) (F (swT m u))) * (∏ a, (ρ a : ℂ) ^ (univ.filter fun t => F t = a).card) *
          ∏ a, (ZMod.stdAddChar (k a) : ℂ) ^ (univ.filter fun t => F t = a).card
      else 0 := by
  unfold gb
  rw [prod_ite_zero]
  simp only [mem_univ, true_implies]
  split_ifs
  · rw [prod_mul_distrib, prod_mul_distrib, prod_comp_fiber F (fun a => (ρ a : ℂ)),
      prod_comp_fiber F (fun a => (ZMod.stdAddChar (k a) : ℂ))]
  · rfl

omit [Fintype Bl] in
/-- **Coefficient extraction for one block pattern.** -/
theorem grid_identity_block (blk : Γ → Bl) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) (c : Γ → ℕ)
    (hc : ∀ a, c a ≤ 2 * m) (β : Fin m × Bool → Bl) :
    (((2 * m + 1 : ℕ) : ℂ) ^ Fintype.card Γ)⁻¹ *
      ∑ k : Γ → ZMod (2 * m + 1), (∏ j, Qb blk φ ρ (β (j, false)) (β (j, true)) k) *
        ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ) =
      (∏ a, (ρ a : ℂ) ^ c a) *
        ∑ F ∈ (univ.filter (fun F : Fin m × Bool → Γ =>
          ∀ a, (univ.filter fun t => F t = a).card = c a)).filter
            (fun F => (fun t => blk (F t)) = β), ∏ t, φ (F t) (F (swT m t)) := by
  classical
  have hQ : ∀ k : Γ → ZMod (2 * m + 1), (∏ j, Qb blk φ ρ (β (j, false)) (β (j, true)) k) *
      ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ) =
      ∑ F : Fin m × Bool → Γ, if ∀ u, blk (F u) = β u then
        ((∏ t, φ (F t) (F (swT m t))) *
          ∏ a, (ρ a : ℂ) ^ (univ.filter fun t => F t = a).card) *
        ((∏ a, (ZMod.stdAddChar (k a) : ℂ) ^ (univ.filter fun t => F t = a).card) *
          ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)) else 0 := by
    intro k
    rw [prod_Qb, sum_mul]
    refine sum_congr rfl fun F _ => ?_
    rw [prod_gb]
    split_ifs <;> ring
  rw [sum_congr rfl fun k _ => hQ k, sum_comm, mul_sum]
  have per : ∀ F : Fin m × Bool → Γ, (((2 * m + 1 : ℕ) : ℂ) ^ Fintype.card Γ)⁻¹ *
      ∑ k : Γ → ZMod (2 * m + 1), (if ∀ u, blk (F u) = β u then
        ((∏ t, φ (F t) (F (swT m t))) *
          ∏ a, (ρ a : ℂ) ^ (univ.filter fun t => F t = a).card) *
        ((∏ a, (ZMod.stdAddChar (k a) : ℂ) ^ (univ.filter fun t => F t = a).card) *
          ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)) else 0) =
      if ∀ u, blk (F u) = β u then
        (if ∀ a, (univ.filter fun t => F t = a).card = c a then
          (∏ t, φ (F t) (F (swT m t))) * ∏ a, (ρ a : ℂ) ^ c a else 0) else 0 := by
    intro F
    by_cases hP : ∀ u, blk (F u) = β u
    · simp only [hP, implies_true, ↓reduceIte]
      rw [← mul_sum, mul_left_comm, grid_avg m (fun a => (univ.filter fun t => F t = a).card) c
        (fun a => card_filter_le_two_mul F a) hc]
      split_ifs with h
      · rw [mul_one]
        congr 1
        exact prod_congr rfl fun a _ => by rw [h a]
      · rw [mul_zero]
    · simp only [hP, ↓reduceIte, sum_const_zero, mul_zero]
  rw [sum_congr rfl fun F _ => per F, mul_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun F _ => ?_
  have hiff : (fun t => blk (F t)) = β ↔ ∀ u, blk (F u) = β u := funext_iff
  by_cases hP : ∀ u, blk (F u) = β u
  · by_cases hC : ∀ a, (univ.filter fun t => F t = a).card = c a
    · simp only [hP, hC, implies_true, ↓reduceIte]
      ring
    · simp only [hC, ↓reduceIte, ite_self]
  · simp only [hP, hiff, ↓reduceIte, ite_self]

omit [Fintype Bl] in
theorem norm_grid_block_le (blk : Γ → Bl) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) (c : Γ → ℕ)
    (Bm : Bl → Bl → ℝ)
    (hB : ∀ I J, ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a ∈ univ.filter (fun a => blk a = I), ∑ b ∈ univ.filter (fun b => blk b = J),
        φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ Bm I J)
    (β : Fin m × Bool → Bl) :
    ‖(((2 * m + 1 : ℕ) : ℂ) ^ Fintype.card Γ)⁻¹ *
      ∑ k : Γ → ZMod (2 * m + 1), (∏ j, Qb blk φ ρ (β (j, false)) (β (j, true)) k) *
        ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)‖ ≤
      ∏ j, Bm (β (j, false)) (β (j, true)) := by
  classical
  have hK : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hterm : ∀ k : Γ → ZMod (2 * m + 1),
      ‖(∏ j, Qb blk φ ρ (β (j, false)) (β (j, true)) k) *
        ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)‖ ≤
      ∏ j, Bm (β (j, false)) (β (j, true)) := by
    intro k
    rw [norm_mul, norm_prod, norm_prod]
    simp only [norm_stdAddChar, prod_const_one, mul_one]
    refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => ?_)
    exact hB _ _ (fun a => ZMod.stdAddChar (k a)) (fun a => norm_stdAddChar _)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc (((2 * m + 1 : ℕ) : ℝ) ^ Fintype.card Γ)⁻¹ *
        ‖∑ k : Γ → ZMod (2 * m + 1), (∏ j, Qb blk φ ρ (β (j, false)) (β (j, true)) k) *
          ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)‖
      ≤ (((2 * m + 1 : ℕ) : ℝ) ^ Fintype.card Γ)⁻¹ *
          ∑ _k : Γ → ZMod (2 * m + 1), ∏ j, Bm (β (j, false)) (β (j, true)) := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => hterm k)
    _ = ∏ j, Bm (β (j, false)) (β (j, true)) := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
        push_cast
        field_simp

omit [Fintype Bl] in
/-- Block counts of a label map are sums of label counts. -/
theorem card_filter_blk {T : Type*} [Fintype T] (F : T → Γ) (blk : Γ → Bl) (I : Bl) :
    (univ.filter fun t => blk (F t) = I).card =
      ∑ a ∈ univ.filter (fun a => blk a = I), (univ.filter fun t => F t = a).card := by
  rw [card_eq_sum_card_fiberwise (f := F) (t := univ.filter fun a => blk a = I)
    (fun t ht => by simpa using ht)]
  refine sum_congr rfl fun a ha => ?_
  rw [filter_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [h]
  simpa using ha

end PairingSum

open PairingSum in
/-- **The block Cauchy bound for pairing sums.** -/
theorem norm_pairingSum_block_le {S Γ Bl : Type*} [Fintype S] [DecidableEq S] [Fintype Γ]
    [DecidableEq Γ] [Fintype Bl] [DecidableEq Bl] {m : ℕ} (hS : Fintype.card S = 2 * m)
    (lab : S → Γ) (blk : Γ → Bl) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) (_hρ : ∀ a, 0 ≤ ρ a)
    (hρpos : ∀ s, 0 < ρ (lab s)) (Bm : Bl → Bl → ℝ)
    (hB : ∀ I J, ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a ∈ univ.filter (fun a => blk a = I), ∑ b ∈ univ.filter (fun b => blk b = J),
        φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ Bm I J) :
    ‖∑ σ ∈ allPairings S, ∏ s, φ (lab s) (lab (σ s))‖ ≤
      (∏ a, ((univ.filter fun s => lab s = a).card.factorial : ℝ)) /
          ((m.factorial * 2 ^ m : ℕ) : ℝ) *
        (∑ β ∈ univ.filter (fun β : Fin m × Bool → Bl => ∀ I,
          (univ.filter fun t => β t = I).card = (univ.filter fun s => blk (lab s) = I).card),
          ∏ j : Fin m, Bm (β (j, false)) (β (j, true))) /
        ∏ a, ρ a ^ (univ.filter fun s => lab s = a).card := by
  classical
  set c : Γ → ℕ := fun a => (univ.filter fun s => lab s = a).card with hcdef
  set V := univ.filter (fun β : Fin m × Bool → Bl => ∀ I,
    (univ.filter fun t => β t = I).card = (univ.filter fun s => blk (lab s) = I).card) with hV
  have hPpos : 0 < ∏ a, ρ a ^ c a := prod_pos fun a _ => by
    by_cases h : c a = 0
    · simp [h]
    · obtain ⟨s, hs⟩ := card_ne_zero.mp h
      have hs' := (mem_filter.mp hs).2
      exact pow_pos (hs' ▸ hρpos s) _
  set X := ∑ σ ∈ allPairings S, ∏ s, φ (lab s) (lab (σ s))
  set U := univ.filter (fun F : Fin m × Bool → Γ =>
    ∀ a, (univ.filter fun t => F t = a).card = c a) with hU
  set Y := ∑ F ∈ U, ∏ t, φ (F t) (F (swT m t))
  have hA := sum_equiv_eq φ lab hS
  have hL := sum_equiv_eq_label (T := Fin m × Bool) lab
    (fun F => ∏ t, φ (F t) (F (swT m t)))
  have hXY : ((2 ^ m * m.factorial : ℕ) : ℂ) * X = ((∏ a, (c a).factorial : ℕ) : ℂ) * Y :=
    hA.symm.trans hL
  have hc : ∀ a, c a ≤ 2 * m := fun a => (card_filter_le _ _).trans (by rw [card_univ, hS])
  have hmaps : ∀ F ∈ U, (fun t => blk (F t)) ∈ V := by
    intro F hF
    rw [hU, mem_filter] at hF
    rw [hV, mem_filter]
    refine ⟨mem_univ _, fun I => ?_⟩
    rw [card_filter_blk F blk I, card_filter_blk lab blk I]
    exact sum_congr rfl fun a _ => hF.2 a
  have hYsplit : Y = ∑ β ∈ V, ∑ F ∈ U.filter (fun F => (fun t => blk (F t)) = β),
      ∏ t, φ (F t) (F (swT m t)) := (sum_fiberwise_of_maps_to hmaps _).symm
  have hYβ : ∀ β : Fin m × Bool → Bl,
      ‖∑ F ∈ U.filter (fun F => (fun t => blk (F t)) = β), ∏ t, φ (F t) (F (swT m t))‖ ≤
        (∏ j, Bm (β (j, false)) (β (j, true))) / ∏ a, ρ a ^ c a := by
    intro β
    have hN := norm_grid_block_le (m := m) blk φ ρ c Bm hB β
    rw [grid_identity_block blk φ ρ c hc β] at hN
    rw [le_div_iff₀ hPpos, mul_comm]
    have hcast : (∏ a, (ρ a : ℂ) ^ c a) = ((∏ a, ρ a ^ c a : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, hcast, Complex.norm_real, Real.norm_of_nonneg hPpos.le] at hN
    exact hN
  have hY : ‖Y‖ ≤ (∑ β ∈ V, ∏ j, Bm (β (j, false)) (β (j, true))) / ∏ a, ρ a ^ c a := by
    rw [hYsplit, sum_div]
    exact (norm_sum_le _ _).trans (sum_le_sum fun β _ => hYβ β)
  have hpos2 : (0 : ℝ) < ((2 ^ m * m.factorial : ℕ) : ℝ) := by positivity
  have hXn : ‖X‖ = (∏ a, ((c a).factorial : ℝ)) * ‖Y‖ / ((2 ^ m * m.factorial : ℕ) : ℝ) := by
    rw [eq_div_iff hpos2.ne']
    have := congrArg norm hXY
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at this
    push_cast at this ⊢
    linarith
  have hfact : (0 : ℝ) ≤ ∏ a, ((c a).factorial : ℝ) := prod_nonneg fun a _ => by positivity
  rw [hXn]
  push_cast
  calc (∏ a, ((c a).factorial : ℝ)) * ‖Y‖ / (2 ^ m * (m.factorial : ℝ))
      ≤ (∏ a, ((c a).factorial : ℝ)) *
          ((∑ β ∈ V, ∏ j, Bm (β (j, false)) (β (j, true))) / ∏ a, ρ a ^ c a) /
          (2 ^ m * (m.factorial : ℝ)) := by gcongr
    _ = (∏ a, ((c a).factorial : ℝ)) / ((m.factorial : ℝ) * 2 ^ m) *
          (∑ β ∈ V, ∏ j, Bm (β (j, false)) (β (j, true))) / ∏ a, ρ a ^ c a := by ring

variable {d : ℕ}

/-- **The block bound for one word.** -/
theorem word_block_bound {Γ Bl : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Bl]
    [DecidableEq Bl] {N : ℕ} (hN : Even (N * d)) (φ : Γ → Γ → ℂ) (t : Fin N → Γ)
    (blk : Γ → Bl) (ρ : Γ → ℝ) (hρ : ∀ a, 0 ≤ ρ a) (hρpos : ∀ i, 0 < ρ (t i))
    (Bm : Bl → Bl → ℝ)
    (hB : ∀ I J, ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a ∈ univ.filter (fun a => blk a = I), ∑ b ∈ univ.filter (fun b => blk b = J),
        φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ Bm I J) :
    ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, φ (t s.1) (t (σ s).1)‖ /
        (pairings N d).card ≤
      (∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ) /
          (∏ a, ρ a ^ (d * cnt t a)) *
        ∑ β ∈ univ.filter (fun β : Fin (N * d / 2) × Bool → Bl => ∀ I,
          (univ.filter fun u => β u = I).card =
            d * ∑ a ∈ univ.filter (fun a => blk a = I), cnt t a),
          ∏ j, Bm (β (j, false)) (β (j, true)) := by
  classical
  set m := N * d / 2 with hmdef
  have hS : Fintype.card (Fin N × Fin d) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; obtain ⟨r, hr⟩ := hN; omega
  have key := norm_pairingSum_block_le (S := Fin N × Fin d) hS (fun s => t s.1) blk φ ρ hρ
    (fun s => hρpos s.1) Bm hB
  have hval : ∀ I, (univ.filter fun s : Fin N × Fin d => blk (t s.1) = I).card =
      d * ∑ a ∈ univ.filter (fun a => blk a = I), cnt t a := by
    intro I
    rw [PairingSum.card_filter_blk (fun s : Fin N × Fin d => t s.1) blk I, mul_sum]
    exact sum_congr rfl fun a _ => card_filter_stub t a
  simp only [card_filter_stub, hval] at key
  have hP := card_pairings_mul (d := d) N hN
  have hPpos : (0 : ℝ) < (pairings N d).card := by
    rw [card_pairings]; exact_mod_cast pairCount_pos hN
  have hρP : 0 < ∏ a, ρ a ^ (d * cnt t a) := prod_pos fun a _ => by
    by_cases h : cnt t a = 0
    · simp [h]
    · obtain ⟨i, hi⟩ := card_ne_zero.mp h
      have hi' : t i = a := (mem_filter.mp hi).2
      exact pow_pos (hi' ▸ hρpos i) _
  have hfac : (0 : ℝ) < (m.factorial * 2 ^ m : ℝ) := by positivity
  rw [div_le_iff₀ hPpos]
  refine (show ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, φ (t s.1) (t (σ s).1)‖ ≤ _
    from key).trans (le_of_eq ?_)
  rw [← hP, ← hmdef]
  push_cast
  set A := ∏ a, ((d * cnt t a).factorial : ℝ)
  set R := ∏ a, ρ a ^ (d * cnt t a)
  set P := ((pairings N d).card : ℝ)
  set S0 := ∑ β ∈ univ.filter (fun β : Fin m × Bool → Bl => ∀ I,
      (univ.filter fun u => β u = I).card = d * ∑ a ∈ univ.filter (fun a => blk a = I), cnt t a),
      ∏ j, Bm (β (j, false)) (β (j, true))
  have h1 : P ≠ 0 := hPpos.ne'
  have h2 : (m.factorial : ℝ) * 2 ^ m ≠ 0 := hfac.ne'
  have h3 : R ≠ 0 := hρP.ne'
  field_simp

/-- **The pattern sum.** With `Bm I J = w_I w_J f_IJ` and `∑ w ≤ 1`, the sum over any set of
patterns is at most a common bound for the `f`-products. -/
theorem pattern_sum_le {Bl : Type*} [Fintype Bl] {m : ℕ}
    (s : Finset (Fin m × Bool → Bl)) (w : Bl → ℝ) (hw0 : ∀ I, 0 ≤ w I) (hw1 : ∑ I, w I ≤ 1)
    (f : Bl → Bl → ℝ) (F0 : ℝ) (hF0 : 0 ≤ F0)
    (hs : ∀ β ∈ s, ∏ j : Fin m, f (β (j, false)) (β (j, true)) ≤ F0) :
    ∑ β ∈ s, ∏ j : Fin m,
        (w (β (j, false)) * w (β (j, true)) * f (β (j, false)) (β (j, true))) ≤ F0 := by
  classical
  have hsplit : ∀ β : Fin m × Bool → Bl, ∏ j : Fin m,
      (w (β (j, false)) * w (β (j, true)) * f (β (j, false)) (β (j, true))) =
      (∏ u, w (β u)) * ∏ j : Fin m, f (β (j, false)) (β (j, true)) := by
    intro β
    rw [prod_mul_distrib, Fintype.prod_prod_type]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_bool, mul_comm]
  have hW0 : ∀ β : Fin m × Bool → Bl, 0 ≤ ∏ u, w (β u) := fun β => prod_nonneg fun u _ => hw0 _
  have htot : ∑ β : Fin m × Bool → Bl, ∏ u, w (β u) ≤ 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin m × Bool) I => w I)]
    exact prod_le_one₀ (fun _ _ => sum_nonneg fun I _ => hw0 I) (fun _ _ => hw1)
  simp only [hsplit]
  calc ∑ β ∈ s, (∏ u, w (β u)) * ∏ j : Fin m, f (β (j, false)) (β (j, true))
      ≤ ∑ β ∈ s, (∏ u, w (β u)) * F0 :=
        sum_le_sum fun β hβ => mul_le_mul_of_nonneg_left (hs β hβ) (hW0 β)
    _ ≤ ∑ β : Fin m × Bool → Bl, (∏ u, w (β u)) * F0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun β _ _ => mul_nonneg (hW0 β) hF0)
    _ = (∑ β : Fin m × Bool → Bl, ∏ u, w (β u)) * F0 := by rw [sum_mul]
    _ ≤ 1 * F0 := mul_le_mul_of_nonneg_right htot hF0
    _ = F0 := one_mul _

/-- The pattern sum with the block masses `w_I = c_I / (2m)`. -/
theorem pattern_sum_le_counts {Bl : Type*} [Fintype Bl] [DecidableEq Bl] {m : ℕ}
    (c : Bl → ℕ) (hc : ∑ I, c I = 2 * m) (f : Bl → Bl → ℝ) (F0 : ℝ) (hF0 : 0 ≤ F0)
    (hs : ∀ β ∈ univ.filter (fun β : Fin m × Bool → Bl =>
      ∀ I, (univ.filter fun u => β u = I).card = c I),
      ∏ j : Fin m, f (β (j, false)) (β (j, true)) ≤ F0) :
    ∑ β ∈ univ.filter (fun β : Fin m × Bool → Bl =>
        ∀ I, (univ.filter fun u => β u = I).card = c I), ∏ j : Fin m,
        ((c (β (j, false)) : ℝ) / (2 * m) * ((c (β (j, true)) : ℝ) / (2 * m)) *
          f (β (j, false)) (β (j, true))) ≤ F0 := by
  refine pattern_sum_le _ (fun I => (c I : ℝ) / (2 * m)) (fun I => by positivity) ?_ f F0 hF0 hs
  rw [← sum_div]
  have : (∑ I, (c I : ℝ)) = 2 * m := by exact_mod_cast hc
  rw [this]
  exact div_self_le_one _

/-! ### Two blocks -/

/-- Edge counts for two blocks (`true` = `L`): at least `c_L / 2` edges meet `L`, and at least
`(c_L - c_T) / 2` edges lie inside `L`. -/
theorem two_block_counts {m : ℕ} (β : Fin m × Bool → Bool) :
    (univ.filter fun u => β u = true).card ≤
        2 * (univ.filter fun j : Fin m => β (j, false) = true ∨ β (j, true) = true).card ∧
      (univ.filter fun u => β u = true).card ≤
        2 * (univ.filter fun j : Fin m => β (j, false) = true ∧ β (j, true) = true).card +
          (univ.filter fun u => β u = false).card := by
  simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool, mul_sum, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun j _ => ?_
    generalize β (j, true) = x
    generalize β (j, false) = y
    cases x <;> cases y <;> simp
  · refine sum_le_sum fun j _ => ?_
    generalize β (j, true) = x
    generalize β (j, false) = y
    cases x <;> cases y <;> simp

theorem prod_le_pow_filter {m : ℕ} (β : Fin m × Bool → Bool) (f : Bool → Bool → ℝ)
    (hf0 : ∀ I J, 0 ≤ f I J) (hf1 : ∀ I J, f I J ≤ 1) (P : Bool → Bool → Prop)
    [DecidableRel P] (M : ℝ) (hM : ∀ I J, P I J → f I J ≤ M) :
    ∏ j : Fin m, f (β (j, false)) (β (j, true)) ≤
      M ^ (univ.filter fun j : Fin m => P (β (j, false)) (β (j, true))).card := by
  rw [← prod_const, prod_filter]
  refine Finset.prod_le_prod₀ (fun j _ => hf0 _ _) (fun j _ => ?_)
  split_ifs with h
  · exact hM _ _ h
  · exact hf1 _ _

/-- **Two-block pattern products.** -/
theorem two_block_prod_le {m : ℕ} (β : Fin m × Bool → Bool) (f : Bool → Bool → ℝ)
    (hf0 : ∀ I J, 0 ≤ f I J) (hf1 : ∀ I J, f I J ≤ 1) :
    ∏ j : Fin m, f (β (j, false)) (β (j, true)) ≤
        (max (f true true) (max (f true false) (f false true))) ^
          ((univ.filter fun u => β u = true).card / 2) ∧
      ∏ j : Fin m, f (β (j, false)) (β (j, true)) ≤
        (f true true) ^ (((univ.filter fun u => β u = true).card -
          (univ.filter fun u => β u = false).card) / 2) := by
  obtain ⟨h1, h2⟩ := two_block_counts β
  set M := max (f true true) (max (f true false) (f false true))
  have hM0 : 0 ≤ M := le_max_of_le_left (hf0 _ _)
  have hM1 : M ≤ 1 := max_le (hf1 _ _) (max_le (hf1 _ _) (hf1 _ _))
  constructor
  · refine (prod_le_pow_filter β f hf0 hf1 (fun I J => I = true ∨ J = true) M ?_).trans
      (pow_le_pow_of_le_one hM0 hM1 (by omega))
    intro I J h
    cases I <;> cases J <;> simp_all [M]
  · refine (prod_le_pow_filter β f hf0 hf1 (fun I J => I = true ∧ J = true) (f true true)
      ?_).trans (pow_le_pow_of_le_one (hf0 _ _) (hf1 _ _) (by omega))
    rintro I J ⟨rfl, rfl⟩
    exact le_rfl

end SharpSingularity
