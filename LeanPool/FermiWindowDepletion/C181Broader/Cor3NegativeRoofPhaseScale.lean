/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofMix
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeWeightedLaurent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact Eq. (41) at fixed torus scale for the native negative-field roofs -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Pointwise Topology
namespace C181Broader

/-- Increasing both the allowed Fourier grades and the full-torus
discount exponent can only decrease the same mode's monic cost. -/
theorem cor3_negative_monic_log_mono_grade_exponent {d n m : ℕ} {F G : Set (Fin d → ℝ)}
    (E : Set (UnitAddTorus (Fin d))) (s u v : ℝ) {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n)
    (hgrade : fixedCellLaurentGrade F n ⊆ fixedCellLaurentGrade G m)
    (hpow : u * s * (n : ℝ) ≤ v * s * (m : ℝ)) :
    cor3NegativeMonicLog G E s v m k ≤ cor3NegativeMonicLog F E s u n k := by
  apply Real.log_le_log (cor3_negative_monic_inf_pos E s v (hgrade hk))
  apply le_csInf (monicValues_nonempty E s u hk)
  rintro _ ⟨p, hp, rfl⟩
  have hp' : fixedCellMonic G m k p := ⟨hp.1, fun j h ↦ ⟨hgrade (hp.2 j h).1, (hp.2 j h).2⟩⟩
  refine (csInf_le (monicValues_bdd E s v k) ⟨p, hp', rfl⟩).trans ?_
  unfold cor3NegativeWeightedSup
  apply max_le_max_left
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (hardSup_nonneg univ p)

/-- Dilates of a convex set containing zero are nested on nonnegative scales. -/
theorem cor3_smul_body_subset_smul {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : Convex ℝ F) (h₀ : 0 ∈ F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    a • F ⊆ b • F := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(a / b) • x, hF.smul_mem_of_zero_mem h₀ hx
    ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩, ?_⟩
  change b • ((a / b) • x) = a • x
  rw [smul_smul, mul_comm b (a / b), div_mul_cancel₀ _ hb.ne']

private theorem cor3_directional_scale_compare {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : Convex ℝ F) (h₀ : 0 ∈ F)
    {E : Set (UnitAddTorus (Fin d))} {s u b : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hb : 0 < b)
    {f g : (Fin d → ℝ) → ℝ}
    (hf : Cor3HasDirectionalRoof F E s (u / b) f) (hg : Cor3HasDirectionalRoof (b • F) E s u g)
    {x : Fin d → ℝ} (hx : x ∈ interior F)
    (m : ℕ → ℕ) (ht : Tendsto m atTop atTop)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 b)) :
    ((∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ b * (n : ℝ)) → b * f x ≤ g (b • x)) ∧
    ((∀ᶠ n : ℕ in atTop, b * (n : ℝ) ≤ (m n : ℝ)) → g (b • x) ≤ b * f x) := by
  have hx' : b • x ∈ interior (b • F) := by
    rw [interior_smul₀ hb.ne']
    exact ⟨x, hx, rfl⟩
  obtain ⟨k, hk, lk⟩ := cor3_interior_grade_rounding hx
  have pos : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < m n :=
    (eventually_gt_atTop 0).and (ht.eventually (eventually_gt_atTop 0))
  have slope : Tendsto (fun n ↦ fun i ↦ ((k (m n)) i : ℝ) / (n : ℝ)) atTop (𝓝 (b • x)) := by
    apply (hm.smul (lk.comp ht)).congr'
    filter_upwards [pos] with n hn
    have hp : (m n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn.2).ne'
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    field_simp
  have kg : ∀ᶠ n : ℕ in atTop, k (m n) ∈ fixedCellLaurentGrade (b • F) n := by
    filter_upwards [pos, slope.eventually (isOpen_interior.mem_nhds hx')] with n hn h
    exact (eq50_fixed_cell_weighted_ray_slope_mem_iff hn.1 _).mp (interior_subset h)
  have Lg := hg _ hx' (fun n ↦ k (m n)) kg slope
  have Lf : Tendsto (fun n ↦ -cor3NegativeMonicLog F E s (u / b) (m n) (k (m n)) / (n : ℝ))
      atTop (𝓝 (b * f x)) := by
    apply (hm.mul ((hf x hx k hk lk).comp ht)).congr'
    filter_upwards [pos] with n hn
    have hp : (m n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn.2).ne'
    simp only [Function.comp_apply]
    field_simp
  constructor
  · intro low
    apply le_of_tendsto_of_tendsto Lf Lg
    filter_upwards [pos, low, ht.eventually hk] with n hn le hk'
    have hsub : fixedCellLaurentGrade F (m n) ⊆ fixedCellLaurentGrade (b • F) n := by
      intro z hz
      change (fun i ↦ (z i : ℝ)) ∈ (n : ℝ) • (b • F)
      rw [smul_smul, mul_comm (n : ℝ) b]
      exact cor3_smul_body_subset_smul hF h₀ (Nat.cast_nonneg _) (mul_pos hb (Nat.cast_pos.mpr
        hn.1)) le hz
    have he : u / b * s * (m n : ℝ) ≤ u * s * (n : ℝ) := by
      calc
        _ ≤ (u / b * s) * (b * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left le (mul_nonneg (div_nonneg hu hb.le) hs)
        _ = _ := by field_simp
    exact div_le_div_of_nonneg_right (neg_le_neg
      (cor3_negative_monic_log_mono_grade_exponent E s (u / b) u hk' hsub he)) (Nat.cast_nonneg _)
  · intro high
    apply le_of_tendsto_of_tendsto Lg Lf
    filter_upwards [pos, high, kg] with n hn le hk'
    have hsub : fixedCellLaurentGrade (b • F) n ⊆ fixedCellLaurentGrade F (m n) := by
      intro z hz
      change (fun i ↦ (z i : ℝ)) ∈ (n : ℝ) • (b • F) at hz
      rw [smul_smul, mul_comm (n : ℝ) b] at hz
      exact cor3_smul_body_subset_smul hF h₀ (mul_nonneg hb.le (Nat.cast_nonneg _))
        (Nat.cast_pos.mpr hn.2) le hz
    have he : u * s * (n : ℝ) ≤ u / b * s * (m n : ℝ) := by
      calc
        _ = (u / b * s) * (b * (n : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left le (mul_nonneg (div_nonneg hu hb.le) hs)
    exact div_le_div_of_nonneg_right (neg_le_neg
      (cor3_negative_monic_log_mono_grade_exponent E s u (u / b) hk' hsub he)) (Nat.cast_nonneg _)

/-- Real grade dilation at fixed s, bracketed by the adjacent physical
integer grades, gives the pointwise Eq. (41) law. Input field u becomes
u/b on the undilated body; the direction is scaled by b. -/
theorem cor3_negative_directional_roof_phase_scale {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : Convex ℝ F) (h₀ : 0 ∈ F)
    {E : Set (UnitAddTorus (Fin d))} {s u b : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hb : 0 < b)
    {f g : (Fin d → ℝ) → ℝ}
    (hf : Cor3HasDirectionalRoof F E s (u / b) f) (hg : Cor3HasDirectionalRoof (b • F) E s u g)
    {x : Fin d → ℝ} (hx : x ∈ interior F) :
    g (b • x) = b * f x := by
  have low := cor3_directional_scale_compare hF h₀ hs hu hb hf hg hx
    (fun n : ℕ ↦ ⌊b * (n : ℝ)⌋₊) (tendsto_nat_floor_mul_atTop b hb)
    ((tendsto_nat_floor_mul_div_atTop hb.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have high := cor3_directional_scale_compare hF h₀ hs hu hb hf hg hx
    (fun n : ℕ ↦ ⌈b * (n : ℝ)⌉₊)
    (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb))
    ((tendsto_nat_ceil_mul_div_atTop hb.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  exact le_antisymm (high.2 (Eventually.of_forall (fun n ↦ Nat.le_ceil (b * (n : ℝ)))))
    (low.1 (Eventually.of_forall (fun n ↦ Nat.floor_le (mul_nonneg hb.le (Nat.cast_nonneg n)))))

/-- The original fixed-cell integrated pressure satisfies Eq. (41), with
exact power d+1. The extra b is the roof height while Haar scaling
provides b^d for the base. Boundary values are not assigned arbitrarily. -/
theorem cor3_negative_integrated_roof_phase_scale {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : Convex ℝ F) (h₀ : 0 ∈ F)
    {E : Set (UnitAddTorus (Fin d))} {s u b : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hb : 0 < b)
    {f g : (Fin d → ℝ) → ℝ}
    (hf : Cor3HasDirectionalRoof F E s (u / b) f) (hg : Cor3HasDirectionalRoof (b • F) E s u g)
    (hf₀ : ∀ x ∉ interior F, f x = 0) (hg₀ : ∀ x ∉ interior (b • F), g x = 0) :
    (∫ x, g x ∂volume) = b^(d + 1) * (∫ x, f x ∂volume) := by
  have hfib (x : Fin d → ℝ) : g (b • x) = b * f x := by
    by_cases hx : x ∈ interior F
    · exact cor3_negative_directional_roof_phase_scale hF h₀ hs hu hb hf hg hx
    · have hh : b • x ∉ interior (b • F) := by
        rw [interior_smul₀ hb.ne', mem_smul_set_iff_inv_smul_mem₀ hb.ne',
          ← mul_smul, inv_mul_cancel₀ hb.ne', one_smul]
        exact hx
      rw [hg₀ _ hh, hf₀ _ hx, mul_zero]
  have he := Measure.integral_comp_smul_of_nonneg volume g b (hR:=hb.le)
  simp only [hfib, integral_const_mul, smul_eq_mul, Module.finrank_fin_fun] at he
  have hc : b^d ≠ 0 := pow_ne_zero _ hb.ne'
  calc
    (∫ x, g x ∂volume) = b^d * ((b^d)⁻¹ * (∫ x, g x ∂volume)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    _ = _ := by rw [← he, pow_succ]; ring

end C181Broader
