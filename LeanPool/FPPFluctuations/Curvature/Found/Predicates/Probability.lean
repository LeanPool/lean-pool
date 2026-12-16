/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates

/-! Overwhelming probability and stretched exponential tail bounds. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

theorem HoldsWOP.inter {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {len : ι → ℕ}
    {E E' : ι → Set Ω} (h : HoldsWOP P len E) (h' : HoldsWOP P len E') :
    HoldsWOP P len (fun i => E i ∩ E' i) := by
  intro D hD
  obtain ⟨C, hC, h⟩ := h D hD
  obtain ⟨C', hC', h'⟩ := h' D hD
  refine ⟨C + C', add_pos hC hC', fun i => ?_⟩
  rw [compl_inter, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_union_le _ _).trans (add_le_add (h i) (h' i))

theorem HoldsWOP.mono {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {len : ι → ℕ}
    {E E' : ι → Set Ω} (h : HoldsWOP P len E) (hEE' : ∀ i, E i ⊆ E' i) :
    HoldsWOP P len E' := by
  intro D hD
  obtain ⟨C, hC, h⟩ := h D hD
  exact ⟨C, hC, fun i => (measure_mono (compl_subset_compl.mpr (hEE' i))).trans (h i)⟩

/-- A union over polynomially many members: if `card (S i) ≤ C₀ len^{A}` then the
intersection over `S i` still holds w.o.p. -/
theorem HoldsWOP.biInter_finset {ι κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {len : ι → ℕ} {E : κ → Set Ω} {lenκ : κ → ℕ} (h : HoldsWOP P lenκ E)
    (S : ι → Finset κ) (A C₀ : ℝ) (hS : ∀ i, ((S i).card : ℝ) ≤ C₀ * (len i : ℝ) ^ A)
    (hlen : ∀ i, ∀ k ∈ S i, (len i : ℝ) ≤ lenκ k) (hpos : ∀ i, 1 ≤ len i) :
    HoldsWOP P len (fun i => ⋂ k ∈ S i, E k) := by
  intro D hD
  let B := max A 0
  have hDB : 0 < D + B := add_pos_of_pos_of_nonneg hD (le_max_right _ _)
  obtain ⟨C, hC, h⟩ := h (D + B) hDB
  let K := max C₀ 1
  have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
  refine ⟨K * C, mul_pos hK hC, fun i => ?_⟩
  let x : ℝ := len i
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (len i : ℝ)
    exact_mod_cast hpos i
  have hx' : 0 < x := one_pos.trans_le hx
  have hcard : ((S i).card : ℝ) ≤ K * x ^ B :=
    (hS i).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)) (by positivity) hK.le)
  calc
    P (⋂ k ∈ S i, E k)ᶜ = P (⋃ k ∈ S i, (E k)ᶜ) := by rw [compl_iInter₂]
    _ ≤ ∑ k ∈ S i, P (E k)ᶜ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ S i, ENNReal.ofReal (C * x ^ (-(D + B))) := by
      refine Finset.sum_le_sum fun k hk => (h k).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx' (hlen i k hk) (neg_nonpos.mpr hDB.le)) hC.le
    _ = ENNReal.ofReal (((S i).card : ℝ) * (C * x ^ (-(D + B)))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((K * x ^ B) * (C * x ^ (-(D + B)))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = ENNReal.ofReal ((K * C) * x ^ (-D)) := by
      rw [mul_mul_mul_comm K, ← Real.rpow_add hx']
      congr 3
      ring

private theorem found_exp_neg_rpow_le {c κ D : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-c * x ^ κ) ≤ K * x ^ (-D) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (D / κ)
  have hD : D ≤ κ * (m : ℝ) := by
    rw [mul_comm κ]
    exact ((div_lt_iff₀ hκ).mp hm).le
  let K : ℝ := (m.factorial : ℝ) / c ^ m
  have hc' : 0 < c ^ m := pow_pos hc m
  have hm' : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  refine ⟨K, div_pos hm' hc', fun x hx => ?_⟩
  have hx' : 0 < x := one_pos.trans_le hx
  have hterm := Real.pow_div_factorial_le_exp (x := c * x ^ κ) (by positivity) m
  rw [mul_pow, ← Real.rpow_natCast (x ^ κ) m, ← Real.rpow_mul hx'.le] at hterm
  have hbound : x ^ (κ * (m : ℝ)) ≤ K * Real.exp (c * x ^ κ) := by
    dsimp only [K]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc').mpr
    have hterm' := (div_le_iff₀ hm').mp hterm
    simpa only [mul_comm] using hterm'
  rw [neg_mul, Real.exp_neg, Real.rpow_neg hx'.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  exact (Real.rpow_le_rpow_of_exponent_le hx hD).trans hbound

theorem HoldsWOP.of_measure_compl_le_exp {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {len : ι → ℕ} {E : ι → Set Ω} (C c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hpos : ∀ i, 1 ≤ len i)
    (h : ∀ i, P (E i)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-c * (len i : ℝ) ^ κ))) :
    HoldsWOP P len E := by
  intro D _hD
  obtain ⟨K, hK, hbound⟩ := found_exp_neg_rpow_le (D := D) hc hκ
  let C' := max C 1
  have hC' : 0 < C' := one_pos.trans_le (le_max_right _ _)
  refine ⟨C' * K, mul_pos hC' hK, fun i => (h i).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul (le_max_left _ _) (hbound _ (by exact_mod_cast hpos i))
    (Real.exp_pos _).le hC'.le

theorem HasStretchedExpTail.holdsWOP_le_rpow {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (h : HasStretchedExpTail P X) {len : ι → ℕ} (hpos : ∀ i, 1 ≤ len i)
    {β : ℝ} (hβ : 0 < β) :
    HoldsWOP P len (fun i => {ω | X i ω ≤ (len i : ℝ) ^ β}) := by
  obtain ⟨C, c, κ, _hC, hc, hκ, h⟩ := h
  refine HoldsWOP.of_measure_compl_le_exp C c (β * κ) hc (mul_pos hβ hκ) hpos fun i => ?_
  rw [Real.rpow_mul (by positivity)]
  simpa only [compl_ofPred, not_le] using h i ((len i : ℝ) ^ β) (by positivity)

theorem HasStretchedExpTail.mono {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ι → Ω → ℝ} (h : HasStretchedExpTail P Y) (hXY : ∀ i ω, X i ω ≤ Y i ω) :
    HasStretchedExpTail P X := by
  obtain ⟨C, c, κ, hC, hc, hκ, h⟩ := h
  refine ⟨C, c, κ, hC, hc, hκ, fun i s hs => ?_⟩
  have hsubset : {ω | s < X i ω} ⊆ {ω | s < Y i ω} :=
    fun ω (hω : s < X i ω) => hω.trans_le (hXY i ω)
  exact (measure_mono hsubset).trans (h i s hs)

end FPPCurvature
