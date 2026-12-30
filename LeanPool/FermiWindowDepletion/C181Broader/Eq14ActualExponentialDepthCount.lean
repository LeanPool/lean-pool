/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualProfileInitialHeightUpper
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PhysicalHardAperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq14 Actual Exponential Depth Count -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise InnerProductSpace

namespace C181Broader

/-- A small original same-space deficiency is strictly positive and has
the expected true log-defect depth. Strictness uses the archived physical
escape floor, not a convention for log zero. -/
theorem eq14_actual_gram_small_defect_log_depth {d : ℕ} {I : Type*}
    (hd : 0 < d) {F H : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet H)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict H)]
    {M L R c : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ H, ‖x‖ ≤ L * R)
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict H))) (ell : I → ℝ)
    (he : let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
            (volume.restrict H)
          ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i)
    (i : I) (hSmall : Real.exp (-c * R) ≤ 1 / 2) (hDef : 1 - ell i ≤ Real.exp (-c * R)) :
    (1 : ℝ) / 2 ≤ ell i ∧ c ≤ -Real.log (1-ell i) / R := by
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict H)
  let w := G.adjoint (u i)
  have hHalf : (1 : ℝ) / 2 ≤ ell i := by linarith only [hSmall, hDef]
  have hPos : 0 < ell i := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hHalf
  have hEnergy : ‖w‖^2 = ell i := by
    have h := G.adjoint.apply_norm_sq_eq_inner_adjoint_right (u i)
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    change ‖w‖^2 = (inner ℂ (u i) (G w)).re at h
    rw [he i, inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.norm_eq_one] at h
    simpa using h
  have hLeft : ‖G w‖^2 = (ell i)^2 := by
    change ‖G (G.adjoint (u i))‖^2 = _
    rw [he i, norm_smul, u.orthonormal.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hPos.le]
  have hFloor := eq10Synthesis_exponential_defect hd hM hL hR hF hH hP hA w
  change Real.exp (-(eq10EscapeRate M L) * R)*‖w‖^2 ≤ ‖w‖^2 - ‖G w‖^2 at hFloor
  rw [hEnergy, hLeft] at hFloor
  have hGap : 0 < 1-ell i := by
    have hMul : 0 < ell i - (ell i)^2 := (mul_pos (Real.exp_pos _) hPos).trans_le hFloor
    have hMul' : 0 < (1-ell i) * ell i := by nlinarith only [hMul]
    exact pos_of_mul_pos_left hMul' hPos.le
  have hLog := Real.strictMonoOn_log.monotoneOn (show 1-ell i ∈ Ioi (0 : ℝ) from hGap)
    (show Real.exp (-c * R) ∈ Ioi (0 : ℝ) from Real.exp_pos _) hDef
  rw [Real.log_exp] at hLog
  refine ⟨hHalf, (le_div_iff₀ (zero_lt_one.trans_le hR)).2 ?_⟩
  linarith only [hLog]

/-- Inclusive original spectral deficiency packing contributes to the
strict printed finite profile at any smaller positive depth t<c. -/
theorem eq14_actual_exponential_defects_to_profile {d : ℕ} {I : Type*}
    (hd : 0 < d) {F H : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet H)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict H)]
    {M L R c t : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R)
    (hP : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) (hA : ∀ x ∈ H, ‖x‖ ≤ L * R)
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict H))) (ell : I → ℝ)
    (he : let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
            (volume.restrict H)
          ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i)
    (Hhalf B : Finset I) (hHalf : ∀ i, i ∈ Hhalf ↔ (1 : ℝ) / 2 ≤ ell i)
    (hSmall : Real.exp (-c * R) ≤ 1 / 2) (hDef : ∀ i ∈ B, 1 - ell i ≤ Real.exp (-c * R))
    (ht : t < c) :
    (B.card : ℝ) / R^d ≤ eq14NativeFiniteProfile ell Hhalf d R t := by
  classical
  have hAll (i : I) (hi : i ∈ B) :=
    eq14_actual_gram_small_defect_log_depth hd hF hH hM hL hR hP hA u ell he i hSmall (hDef i hi)
  let f : B ↪ Hhalf := ⟨fun i => ⟨i.val, (hHalf i.val).2 (hAll i.val i.property).1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun p : Hhalf => (p : I)) h)⟩
  have hFilt : B.attach.map f ⊆
      Finset.univ.filter (fun i : Hhalf => t < -Real.log (1-ell i.val) / R) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.trans_le (hAll j.val j.property).2⟩
  unfold eq14NativeFiniteProfile eq14NativeStrictLevelCount
  apply (div_le_div_iff_of_pos_right (pow_pos (zero_lt_one.trans_le hR) _)).2
  have hCard := Finset.card_le_card hFilt
  rw [Finset.card_map, Finset.card_attach] at hCard
  exact_mod_cast hCard

end C181Broader
