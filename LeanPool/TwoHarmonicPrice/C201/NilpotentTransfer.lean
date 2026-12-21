/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Convert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite-width estimate for a nilpotent density pulse

This is a local ODE statement. A genuine differentiable solution of
`U' = A U + rho J U` is an input; transfer convergence is a conclusion.
The hypotheses expose the primitive `q' = rho`, its zero initial value,
and its uniform mass bound. No global boundary-value existence is asserted.
-/

@[expose] public section

open Set

namespace C201.SpikeTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact nilpotent exponential when `J² = 0`. -/
def shear (J : E →L[ℝ] E) (q : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + q • J

@[simp]
theorem shear_apply (J : E →L[ℝ] E) (q : ℝ) (v : E) : shear J q v = v + q • J v :=
  rfl

theorem shear_zero (J : E →L[ℝ] E) (v : E) : shear J 0 v = v := by simp

theorem shear_inverse (J : E →L[ℝ] E) (hJJ : ∀ v, J (J v) = 0) (q : ℝ) (v : E) :
    shear J q (shear J (-q) v) = v := by
  simp only [shear_apply, map_add, map_smul, hJJ, smul_zero, add_zero]
  module

/-- The density-free conjugated coefficient. -/
def conjugated (A J : E →L[ℝ] E) (q : ℝ) : E →L[ℝ] E :=
  (shear J (-q)).comp (A.comp (shear J q))

@[simp]
theorem conjugated_apply (A J : E →L[ℝ] E) (q : ℝ) (v : E) :
    conjugated A J q v = shear J (-q) (A (shear J q v)) :=
  rfl

/-- The exact gauge derivative; the large density cancels rather than being bounded. -/
theorem hasDerivAt_gauge (A J : E →L[ℝ] E) (hJJ : ∀ v, J (J v) = 0) {q ρ : ℝ → ℝ} {U : ℝ → E}
    {t : ℝ} (hq : HasDerivAt q (ρ t) t) (hU : HasDerivAt U (A (U t) + ρ t • J (U t)) t) :
    HasDerivAt (fun s => shear J (-q s) (U s)) (conjugated A J (q t) (shear J (-q t) (U t)))
      t := by
  have hJU := J.hasFDerivAt.comp_hasDerivAt t hU
  have hd := hU.add (hq.neg.smul hJU)
  convert hd using 1
  · rfl
  · simp only [conjugated_apply, shear_apply, Pi.neg_apply, Function.comp_apply, map_add,
      map_smul, hJJ, smul_add, smul_zero, add_zero]
    module

/-- A shear bound that depends on total mass, not peak density. -/
theorem norm_shear_le (J : E →L[ℝ] E) {L q : ℝ} (hq : |q| ≤ L) (v : E) :
    ‖shear J q v‖ ≤ (1 + L * ‖J‖) * ‖v‖ := by
  have hL : 0 ≤ L := (abs_nonneg q).trans hq
  calc
    ‖shear J q v‖ ≤ ‖v‖ + ‖q • J v‖ := norm_add_le _ _
    _ = ‖v‖ + |q| * ‖J v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖v‖ + L * (‖J‖ * ‖v‖) :=
      add_le_add le_rfl (mul_le_mul hq (J.le_opNorm v) (norm_nonneg _) hL)
    _ = (1 + L * ‖J‖) * ‖v‖ := by ring

/-- A uniform bound on the gauged ODE coefficient. -/
theorem norm_conjugated_le (A J : E →L[ℝ] E) {L q : ℝ}
    (hL : 0 ≤ L) (hq : |q| ≤ L) (v : E) :
    ‖conjugated A J q v‖ ≤ ((1 + L * ‖J‖) ^ 2 * ‖A‖) * ‖v‖ := by
  have hS : 0 ≤ 1 + L * ‖J‖ := by positivity
  calc
    ‖conjugated A J q v‖
        ≤ (1 + L * ‖J‖) * ‖A (shear J q v)‖ :=
      norm_shear_le J (by simpa only [abs_neg] using hq) _
    _ ≤ (1 + L * ‖J‖) * (‖A‖ * ‖shear J q v‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) hS
    _ ≤ (1 + L * ‖J‖) * (‖A‖ * ((1 + L * ‖J‖) * ‖v‖)) := by
      gcongr
      exact norm_shear_le J hq v
    _ = ((1 + L * ‖J‖) ^ 2 * ‖A‖) * ‖v‖ := by ring

/--
Actual finite-width transfer and partial-pulse bounds. Put `S = 1+L‖J‖`
and `C = S²‖A‖`. The state is bounded by `S ‖U(a)‖ exp(C(b-a))`,
and its error from the nilpotent pulse is at most
`S C ‖U(a)‖ exp(C(b-a)) (t-a)`.

The estimate is uniform for all `t` in the pulse, not merely its endpoint.
-/
theorem pulse_bounds (A J : E →L[ℝ] E) (hJJ : ∀ v, J (J v) = 0)
    {q ρ : ℝ → ℝ} {U : ℝ → E} {a b L : ℝ}
    (_hab : a ≤ b) (hL : 0 ≤ L) (hqa : q a = 0)
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (ρ t) t)
    (hU : ∀ t ∈ Icc a b, HasDerivAt U (A (U t) + ρ t • J (U t)) t)
    (hmass : ∀ t ∈ Icc a b, |q t| ≤ L) :
    let S := 1 + L * ‖J‖
    let C := S ^ 2 * ‖A‖
    ∀ t ∈ Icc a b,
      ‖U t‖ ≤ S * ‖U a‖ * Real.exp (C * (b - a)) ∧
      ‖U t - shear J (q t) (U a)‖ ≤
        S * C * ‖U a‖ * Real.exp (C * (b - a)) * (t - a) := by
  dsimp only
  let S := 1 + L * ‖J‖
  let C := S ^ 2 * ‖A‖
  let V : ℝ → E := fun t => shear J (-q t) (U t)
  let V' : ℝ → E := fun t => conjugated A J (q t) (V t)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hVa : V a = U a := by simp [V, hqa]
  have hV : ∀ t ∈ Icc a b, HasDerivAt V (V' t) t := by
    intro t ht
    exact hasDerivAt_gauge A J hJJ (hq t ht) (hU t ht)
  have hVc : ContinuousOn V (Icc a b) :=
    fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hVr : ∀ t ∈ Ico a b, HasDerivWithinAt V (V' t) (Ici t) t :=
    fun t ht => (hV t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hVB : ∀ t ∈ Icc a b, ‖V' t‖ ≤ C * ‖V t‖ := by
    intro t ht
    exact norm_conjugated_le A J hL (hmass t ht) (V t)
  have hVG : ∀ t ∈ Icc a b,
      ‖V t‖ ≤ ‖U a‖ * Real.exp (C * (t - a)) := by
    intro t ht
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := ‖U a‖) (K := C) (ε := 0) hVc hVr
      (show ‖V a‖ ≤ ‖U a‖ by rw [hVa])
      (fun s hs => by simpa using hVB s (Ico_subset_Icc_self hs)) t ht
    simpa only [gronwallBound_ε0] using hg
  have hVM : ∀ t ∈ Icc a b,
      ‖V t‖ ≤ ‖U a‖ * Real.exp (C * (b - a)) := by
    intro t ht
    refine (hVG t ht).trans ?_
    gcongr
    exact ht.2
  have hVD : ∀ t ∈ Ico a b,
      ‖V' t‖ ≤ C * (‖U a‖ * Real.exp (C * (b - a))) := by
    intro t ht
    exact (hVB t (Ico_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left (hVM t (Ico_subset_Icc_self ht)) hC)
  have hdiff := norm_image_sub_le_of_norm_deriv_right_le_segment hVc hVr hVD
  intro t ht
  have hrec : shear J (q t) (V t) = U t := shear_inverse J hJJ _ _
  constructor
  · calc
      ‖U t‖ = ‖shear J (q t) (V t)‖ := by rw [hrec]
      _ ≤ S * ‖V t‖ := norm_shear_le J (hmass t ht) _
      _ ≤ S * (‖U a‖ * Real.exp (C * (b - a))) :=
        mul_le_mul_of_nonneg_left (hVM t ht) hS
      _ = S * ‖U a‖ * Real.exp (C * (b - a)) := by ring
  · have heq : U t - shear J (q t) (U a) = shear J (q t) (V t - V a) := by
      rw [map_sub, hrec, hVa]
    rw [heq]
    calc
      ‖shear J (q t) (V t - V a)‖ ≤ S * ‖V t - V a‖ :=
        norm_shear_le J (hmass t ht) _
      _ ≤ S * ((C * (‖U a‖ * Real.exp (C * (b - a)))) * (t - a)) :=
        mul_le_mul_of_nonneg_left (hdiff t ht) hS
      _ = S * C * ‖U a‖ * Real.exp (C * (b - a)) * (t - a) := by ring

/-- Full-pulse specialization: its mass is exactly `L`, so the limiting jump is `I+LJ`. -/
theorem endpoint_transfer_bound (A J : E →L[ℝ] E) (hJJ : ∀ v, J (J v) = 0) {q ρ : ℝ → ℝ}
    {U : ℝ → E} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hqa : q a = 0) (hqb : q b = L)
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (ρ t) t)
    (hU : ∀ t ∈ Icc a b, HasDerivAt U (A (U t) + ρ t • J (U t)) t)
    (hmass : ∀ t ∈ Icc a b, |q t| ≤ L) :
    ‖U b - (U a + L • J (U a))‖ ≤
      (1 + L * ‖J‖) * ((1 + L * ‖J‖) ^ 2 * ‖A‖) * ‖U a‖ *
          Real.exp (((1 + L * ‖J‖) ^ 2 * ‖A‖) * (b - a)) *
        (b - a) := by
  simpa only [hqb, shear_apply] using
    (pulse_bounds A J hJJ hab hL hqa hq hU hmass b ⟨hab, le_rfl⟩).2

end C201.SpikeTransfer
