/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxySurgeryMeanAux

/-! # Counting and summing surgery costs for `proxy_surgery_mean` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ProxySurgeryMean

/-- A bond origin lies within max-norm distance 65 of the origin or of `z`. -/
abbrev near (u z : ℤ × ℤ) : Prop :=
  (|u.1| ≤ 65 ∧ |u.2| ≤ 65) ∨ (|u.1 - z.1| ≤ 65 ∧ |u.2 - z.2| ≤ 65)

/-- Horizontal and vertical bonds with origins in the integer taxicab ball of radius `K`. -/
abbrev bondBall (K : ℕ) : Finset ((ℤ × ℤ) × Bool) :=
  ((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K).filter
    (fun u : ℤ × ℤ => u.1.natAbs + u.2.natAbs ≤ K)) ×ˢ (Finset.univ : Finset Bool)

/-- The integer square of radius 65 centered at `z`. -/
abbrev box (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (z.1 - 65) (z.1 + 65) ×ˢ Finset.Icc (z.2 - 65) (z.2 + 65)

theorem card_box (z : ℤ × ℤ) : (box z).card = 131 ^ 2 := by
  have h (a : ℤ) : (Finset.Icc (a - 65) (a + 65)).card = 131 := by
    rw [Int.card_Icc]; omega
  simp only [box, Finset.card_product, h]
  norm_num

theorem card_near (K : ℕ) (z : ℤ × ℤ) :
    ((bondBall K).filter (fun x => near x.1 z)).card ≤ 4 * 131 ^ 2 := by
  classical
  have hs : (bondBall K).filter (fun x => near x.1 z) ⊆
      (box 0 ∪ box z) ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true]
    simp only [Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero]
    rcases hn with h | h
    · left
      obtain ⟨h₁, h₂⟩ := abs_le.mp h.1
      obtain ⟨h₃, h₄⟩ := abs_le.mp h.2
      omega
    · right
      obtain ⟨h₁, h₂⟩ := abs_le.mp h.1
      obtain ⟨h₃, h₄⟩ := abs_le.mp h.2
      omega
  calc
    _ ≤ ((box 0 ∪ box z) ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_le_card hs
    _ = (box 0 ∪ box z).card * 2 := by rw [Finset.card_product]; rfl
    _ ≤ ((box 0).card + (box z).card) * 2 := Nat.mul_le_mul_right 2 (Finset.card_union_le _ _)
    _ = _ := by rw [card_box, card_box]; norm_num

theorem card_bondBall (k R : ℕ) (hR : 1 ≤ R) :
    (bondBall (k * R)).card ≤ (2 * (2 * k + 1) ^ 2) * R ^ 2 := by
  have hi : (Finset.Icc (-((k * R : ℕ) : ℤ)) (k * R)).card = 2 * (k * R) + 1 := by
    rw [Int.card_Icc]; omega
  have hc : (bondBall (k * R)).card ≤ 2 * (2 * (k * R) + 1) ^ 2 := by
    calc
      _ ≤ ((Finset.Icc (-((k * R : ℕ) : ℤ)) (k * R) ×ˢ
          Finset.Icc (-((k * R : ℕ) : ℤ)) (k * R)) ×ˢ
          (Finset.univ : Finset Bool)).card := by
        apply Finset.card_le_card
        exact Finset.product_subset_product (Finset.filter_subset _ _) (fun _ h => h)
      _ = _ := by simp only [Finset.card_product, hi]; simp; ring
  have hle : 2 * (k * R) + 1 ≤ (2 * k + 1) * R := by nlinarith only [hR]
  calc
    _ ≤ 2 * (2 * (k * R) + 1) ^ 2 := hc
    _ ≤ 2 * ((2 * k + 1) * R) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)
    _ = _ := by ring

/-- Weight of the vertical or horizontal bond selected by the orientation tag. -/
abbrev bondWeight (ω : Config) (x : (ℤ × ℤ) × Bool) : ℝ≥0 :=
  ω (cond x.2 (vEdge x.1) (hEdge x.1))

/-- Excess surgery cost above the cap `M` at an edge whose weight exceeds the cap. -/
noncomputable abbrev surgeryTerm (ω : Config) (z : ℤ × ℤ) (M : ℝ≥0) (x : (ℤ × ℤ) × Bool) : ℝ≥0 :=
  if M < bondWeight ω x then
    if near x.1 z then detourCost ω x.1 x.2 - M else minPerimeterCost ω x.1 - M
  else 0

/-- Upper bound on the excess surgery cost at a bond origin. -/
noncomputable def upperTerm (ω : Config) (z : ℤ × ℤ) (M : ℝ≥0) (x : (ℤ × ℤ) × Bool) : ℝ≥0 :=
  if near x.1 z then bondWeight ω x - M else minPerimeterCost ω x.1 - M

theorem surgeryTerm_le (ω : Config) (z : ℤ × ℤ) (M : ℝ≥0) (x : (ℤ × ℤ) × Bool) :
    surgeryTerm ω z M x ≤ upperTerm ω z M x := by
  classical
  unfold surgeryTerm upperTerm
  split_ifs with h hn
  · apply tsub_le_tsub_right
    cases hb : x.2
    · simpa only [bondWeight, hb, Bool.cond_false] using detourCost_le_bond ω x.1
    · simpa only [bondWeight, hb, Bool.cond_true] using detourCost_le_vBond ω x.1
  · exact le_rfl
  · exact zero_le
  · exact zero_le

theorem measurable_upperTerm (z : ℤ × ℤ) (M : ℝ≥0) (x : (ℤ × ℤ) × Bool) :
    Measurable fun ω : Config => (upperTerm ω z M x : ℝ≥0∞) := by
  classical
  unfold upperTerm
  split_ifs
  · exact ((measurable_pi_apply (cond x.2 (vEdge x.1) (hEdge x.1))).sub (measurable_const (a :=
    M))).coe_nnreal_ennreal
  · exact ((measurable_minPerimeter _).sub measurable_const).coe_nnreal_ennreal

theorem integral_upperTerm (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) (hPF : IsIIDWeights P F) (z : ℤ × ℤ) (M : ℝ≥0) (hM : M ≠ 0)
    (x : (ℤ × ℤ) × Bool) :
    ∫⁻ ω, (upperTerm ω z M x : ℝ≥0∞) ∂P ≤
      (if near x.1 z then ∫⁻ t, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F else 0) +
        (520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) ^ 64 / (M : ℝ≥0∞) ^ 63 := by
  classical
  unfold upperTerm
  split_ifs with hn
  · rw [(hPF.2 _).lintegral_comp (f := fun t : ℝ≥0 => ((t - M : ℝ≥0) : ℝ≥0∞))
      (measurable_id.sub measurable_const).coe_nnreal_ennreal.aemeasurable]
    exact le_self_add
  · simpa only [zero_add] using integral_excess_perimeter P F hPF x.1 M hM

theorem sum_bound (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) (hPF : IsIIDWeights P F) (z : ℤ × ℤ) (K : ℕ) (M : ℝ≥0) (hM : M ≠ 0) :
    ∫⁻ ω, ((∑ x ∈ bondBall K, surgeryTerm ω z M x : ℝ≥0) : ℝ≥0∞) ∂P ≤
      (4 * 131 ^ 2 : ℕ) * (∫⁻ t, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) +
      (bondBall K).card * ((520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) ^ 64 / (M : ℝ≥0∞) ^ 63) := by
  classical
  calc
    _ ≤ ∫⁻ ω, ∑ x ∈ bondBall K, (upperTerm ω z M x : ℝ≥0∞) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_le_sum fun x _ => ENNReal.coe_le_coe.mpr (surgeryTerm_le ω z M x)
    _ = ∑ x ∈ bondBall K, ∫⁻ ω, (upperTerm ω z M x : ℝ≥0∞) ∂P :=
      lintegral_finsetSum _ (fun x _ => measurable_upperTerm z M x)
    _ ≤ ∑ x ∈ bondBall K,
        ((if near x.1 z then ∫⁻ t, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F else 0) +
          (520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) ^ 64 / (M : ℝ≥0∞) ^ 63) :=
      Finset.sum_le_sum fun x _ => integral_upperTerm P F hPF z M hM x
    _ = ((bondBall K).filter (fun x => near x.1 z)).card *
        (∫⁻ t, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) +
        (bondBall K).card * ((520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) ^ 64 / (M : ℝ≥0∞) ^ 63) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add_left
      exact mul_le_mul_left (by exact_mod_cast card_near K z) _

theorem count_bulk_bound (k R : ℕ) (hR : 1 ≤ R) (C : ℝ≥0∞) :
    (bondBall (k * R)).card * (C / (scale R : ℝ≥0∞) ^ 63) ≤
      ((2 * (2 * k + 1) ^ 2 : ℕ) * C) / (scale R : ℝ≥0∞) ^ 55 := by
  let m : ℝ≥0∞ := scale R
  have hm0 : m ≠ 0 := ENNReal.coe_ne_zero.mpr (scale_pos hR).ne'
  have hmt : m ≠ ⊤ := ENNReal.coe_ne_top
  have hm4 : m ^ 4 = (R : ℝ≥0∞) := by
    simpa only [m, ← ENNReal.coe_pow, ENNReal.coe_natCast] using
      congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) (scale_fourth R)
  have hm8 : m ^ 8 = (R : ℝ≥0∞) ^ 2 := by rw [← hm4, ← pow_mul]
  have hc : ((bondBall (k * R)).card : ℝ≥0∞) ≤
      (2 * (2 * k + 1) ^ 2 : ℕ) * m ^ 8 := by
    rw [hm8]
    exact_mod_cast card_bondBall k R hR
  calc
    _ ≤ ((2 * (2 * k + 1) ^ 2 : ℕ) * m ^ 8) * (C / m ^ 63) := mul_le_mul_left hc _
    _ = ((2 * (2 * k + 1) ^ 2 : ℕ) * C) / m ^ 55 := by
      have hcancel : m ^ 8 * (C / m ^ 63) = C / m ^ 55 := by
        rw [show (63 : ℕ) = 55 + 8 from rfl, pow_add, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top hmt)) (Or.inl (ENNReal.pow_ne_top hmt)),
          div_eq_mul_inv]
        calc
          m ^ 8 * (C * ((m ^ 55)⁻¹ * (m ^ 8)⁻¹)) =
              (C * (m ^ 55)⁻¹) * (m ^ 8 * (m ^ 8)⁻¹) := by ac_rfl
          _ = C * (m ^ 55)⁻¹ := by
            rw [ENNReal.mul_inv_cancel (pow_ne_zero _ hm0) (ENNReal.pow_ne_top hmt), mul_one]
      rw [mul_assoc, hcancel, mul_div_assoc]

theorem uniform_bound (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) (hPF : IsIIDWeights P F) (k R : ℕ) (hR : 1 ≤ R) (z : ℤ × ℤ) :
    ∫⁻ ω, ((∑ x ∈ bondBall (k * R), surgeryTerm ω z (scale R) x : ℝ≥0) : ℝ≥0∞) ∂P ≤
      (4 * 131 ^ 2 : ℕ) * (∫⁻ t, ((t - scale R : ℝ≥0) : ℝ≥0∞) ∂F) +
      ((2 * (2 * k + 1) ^ 2 : ℕ) * (520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) ^ 64) /
        (scale R : ℝ≥0∞) ^ 55 :=
  (sum_bound P F hPF z (k * R) (scale R) (scale_pos hR).ne').trans
    (add_le_add_right (count_bulk_bound k R hR _) _)

theorem uniform_small (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) (hPF : IsIIDWeights P F) (hfin : ∫⁻ t, (t : ℝ≥0∞) ∂F < ∞)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R → ∀ z : ℤ × ℤ,
      ∫⁻ ω, ((∑ x ∈ bondBall (k * R), surgeryTerm ω z (scale R) x : ℝ≥0) : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal ε := by
  let D : ℝ≥0∞ := (2 * (2 * k + 1) ^ 2 : ℕ) * (520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) ^ 64
  have hD : D ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by finiteness)
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) hfin.ne)
  have hnear := ENNReal.Tendsto.const_mul (tail_tendsto F hfin)
    (a := ((4 * 131 ^ 2 : ℕ) : ℝ≥0∞)) (Or.inr (by finiteness))
  have ht : Tendsto (fun R =>
      (4 * 131 ^ 2 : ℕ) * (∫⁻ t, ((t - scale R : ℝ≥0) : ℝ≥0∞) ∂F) +
      D / (scale R : ℝ≥0∞) ^ 55) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hnear.add (bulk_tendsto D hD)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))
  exact ⟨R₀, fun R hR hR1 z => (uniform_bound P F hPF k R hR1 z).trans (hR₀ R hR).le⟩

end AhlbergHoffman.Strict.Improvement.ProxySurgeryMean
