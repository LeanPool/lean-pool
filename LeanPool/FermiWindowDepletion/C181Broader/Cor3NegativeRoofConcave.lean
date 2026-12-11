/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofMix
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedSup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp

/-! # Concavity of the literal negative-field directional monic roof -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Pointwise Topology
namespace C181Broader

/-- Split each integer grade at the requested real proportion. Both
grades grow for a nondegenerate mixture; their fractions converge to
the original real weights and sum to exactly the original degree. -/
theorem cor3_proportional_grades {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ p q : ℕ → ℕ, (∀ n, p n + q n=n) ∧ Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
      Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 a) ∧
      Tendsto (fun n ↦ (q n : ℝ) / (n : ℝ)) atTop (𝓝 b) := by
  let p (n : ℕ) := ⌊a * (n : ℝ)⌋₊
  let q (n : ℕ) := n-p n
  have hpn (n : ℕ) : p n ≤ n := by
    have ha₁ : a ≤ 1 := by linarith
    have h := Nat.floor_le (mul_nonneg ha.le (Nat.cast_nonneg n))
    change ⌊a * (n : ℝ)⌋₊ ≤ n
    apply (Nat.cast_le (α := ℝ)).mp
    exact h.trans (by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg n)))
  have hap : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have haq : Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) atTop (𝓝 b) := by
    rw [show b=1-a by linarith]
    apply (tendsto_const_nhds.sub hap).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have he := (Nat.cast_pos.mpr hn : (0 : ℝ)<n).ne'
    dsimp [q]
    rw [Nat.cast_sub (hpn n), sub_div, div_self he]
  have hqt : Tendsto q atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply (haq.pos_mul_atTop hb (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
  exact ⟨p, q, fun n ↦ Nat.add_sub_of_le (hpn n), tendsto_nat_floor_mul_atTop _ ha, hqt, hap, haq⟩

/-- The actual Eq. (23) roof is concave on the interior. For different
degrees the physical amplitude exponent adds because the field is the
same, in contrast to the same-degree mixed-field comparison. -/
theorem cor3_negative_directional_roof_concave {d : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) {E : Set (UnitAddTorus (Fin d))} {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    {g : (Fin d → ℝ) → ℝ} (hg : Cor3HasDirectionalRoof F E s u g) :
    ConcaveOn ℝ (interior F) g := by
  refine ⟨cF.interior, ?_⟩
  intro x hx y hy a b ha hb hab
  by_cases ha₀ : a = 0
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  by_cases hb₀ : b = 0
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have hz := cF.interior hx hy ha hb hab
  obtain ⟨p, q, hpq, pt, qt, ap, bq⟩ :=
    cor3_proportional_grades (lt_of_le_of_ne ha (Ne.symm ha₀)) (lt_of_le_of_ne hb (Ne.symm hb₀))
      hab
  obtain ⟨k, hk, lk⟩ := cor3_interior_grade_rounding hx
  obtain ⟨j, hj, lj⟩ := cor3_interior_grade_rounding hy
  have pos : ∀ᶠ n : ℕ in atTop, 0<p n ∧ 0<q n :=
    (pt.eventually (eventually_gt_atTop 0)).and (qt.eventually (eventually_gt_atTop 0))
  let c (n : ℕ) := k (p n) + j (q n)
  have legal : ∀ᶠ n : ℕ in atTop, c n ∈ fixedCellLaurentGrade F n := by
    filter_upwards [pt.eventually hk, qt.eventually hj] with n h₁ h₂
    have hh := add_mem_laurent_grade cF h₁ h₂
    rw [hpq n] at hh
    exact hh
  have slopes : Tendsto (fun n ↦ fun i ↦ ((c n) i : ℝ) / (n : ℝ)) atTop (𝓝 (a • x + b • y)) := by
    apply ((ap.smul (lk.comp pt)).add (bq.smul (lj.comp qt))).congr'
    filter_upwards [pos] with n hn
    have h₁ : (p n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn.1).ne'
    have h₂ : (q n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn.2).ne'
    funext i
    simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Function.comp_apply]
    field_simp
  have g₁ := (ap.mul ((hg x hx k hk lk).comp pt))
  have g₂ := (bq.mul ((hg y hy j hj lj).comp qt))
  apply le_of_tendsto_of_tendsto (g₁.add g₂) (hg _ hz c legal slopes)
  filter_upwards [pos, pt.eventually hk, qt.eventually hj] with n hn h₁ h₂
  have p₀ : (p n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn.1).ne'
  have q₀ : (q n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn.2).ne'
  have h := eq50_fixed_cell_weighted_t_subadditive cF E u s h₁ h₂
  rw [hpq n, ← cor3_negative_monic_log_eq_two_cut F E hs hu,
    ← cor3_negative_monic_log_eq_two_cut F E hs hu,
    ← cor3_negative_monic_log_eq_two_cut F E hs hu] at h
  have w₁ (a : ℝ) : (p n : ℝ) / (n : ℝ) * (a / (p n : ℝ)) = a / (n : ℝ) := by
    by_cases h : (n : ℝ) = 0
    · simp [h]
    · field_simp
  have w₂ (a : ℝ) : (q n : ℝ) / (n : ℝ) * (a / (q n : ℝ)) = a / (n : ℝ) := by
    by_cases h : (n : ℝ) = 0
    · simp [h]
    · field_simp
  simp only [Function.comp_apply, w₁, w₂, c, ← add_div, ← neg_add]
  exact div_le_div_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg n)

end C181Broader
