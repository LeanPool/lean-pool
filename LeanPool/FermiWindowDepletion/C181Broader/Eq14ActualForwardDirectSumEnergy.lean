/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualForwardDirectSum
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualNativeWindowMaskBounds
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCrossCubeTrial
import Mathlib.Tactic.Positivity

/-! # Eq14 Actual Forward Direct Sum Energy -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace C181Broader

/-- Euclidean coefficient-square total for the literal finite spatial ×
physical frequency coefficients; this is not a replacement physical norm. -/
@[expose] def eq14NativeCoefficientEnergy {d : ℕ} (J K : Finset (Fin d → ℤ))
    (a : J → K → ℂ) : ℝ :=
  ∑ i : J, ∑ j ∈ K, ‖eq14FiniteForwardCoefficients K (a i) j‖^2

theorem eq14_native_coefficient_energy_nonneg {d : ℕ} (J K : Finset (Fin d → ℤ))
    (a : J → K → ℂ) : 0 ≤ eq14NativeCoefficientEnergy J K a :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem eq14_native_coefficient_energy_pos {d : ℕ} (J K : Finset (Fin d → ℤ))
    {a : J → K → ℂ} (ha : a ≠ 0) : 0 < eq14NativeCoefficientEnergy J K a := by
  classical
  by_contra! hz
  apply ha
  funext i j
  let f (i : J) := ∑ l ∈ K, ‖eq14FiniteForwardCoefficients K (a i) l‖^2
  let g (j' : Fin d → ℤ) := ‖eq14FiniteForwardCoefficients K (a i) j'‖^2
  have h₁ : g j ≤ f i :=
    Finset.single_le_sum (f := g) (fun _ _ => sq_nonneg _) j.property
  have h₂ : f i ≤ eq14NativeCoefficientEnergy J K a :=
    Finset.single_le_sum (f := f) (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.mem_univ i)
  have h0 : ‖a i j‖^2 ≤ 0 := by
    have hh := h₁.trans (h₂.trans hz)
    unfold g at hh
    rw [eq14_finite_forward_coefficients_read K (a i) j] at hh
    exact hh
  change a i j = (0 : ℂ)
  by_contra hn
  exact (not_lt_of_ge h0) (sq_pos_of_pos (norm_pos_iff.mpr hn))

/-- Whole actual forward wave: coefficient Gram lower bound and
simultaneous native outside-aperture leakage in the original measures. -/
theorem eq14_actual_forward_direct_sum_energy {d : ℕ} {b R h qi qm qo : ℝ}
    (hb : 0 < b) (hR : 1 ≤ R) (hh : 0 < h) (hi : 0 < qi)
    (him : qi < qm) (hmo : qm < qo) (hw : qm * h < 2 * (qi * h))
    (A : Set (PhysicalSpace d)) (hA : MeasurableSet A)
    (J K : Finset (Fin d → ℤ)) (a : J → K → ℂ)
    (hDA : ∀ i : J, eq14ConcentricPhysicalSubcube h i.val qo ⊆ A)
    (hDD : ∀ i j : J, i ≠ j → Disjoint (eq14ConcentricPhysicalSubcube h i.val qo)
      (eq14ConcentricPhysicalSubcube h j.val qo))
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hIn : ENNReal.ofReal α ≤ ∫⁻ y in Metric.closedBall (0 : PhysicalSpace d) ((qm-qi) * h / 4),
      ENNReal.ofReal (eq14RealRadiusSincTensor b R y))
    (hOut : (2 : ℝ≥0∞)^d * (∫⁻ y in (Metric.closedBall (0 : PhysicalSpace d) ((qo-qm) * h / 4))ᶜ,
      ENNReal.ofReal (eq14RealRadiusSincTensor b R y)) ≤ ENNReal.ofReal ε) :
    let u := eq14ActualForwardDirectSum b R h qm (qi * h) J K a
    let S := eq14NativeCoefficientEnergy J K a
    (α - Real.sqrt ((J.card : ℝ) * ε)) * Real.sqrt S ≤ ‖u‖ ∧
      ‖eq14PhysicalCut Aᶜ hA.compl u‖^2 ≤ ((J.card : ℝ) * ε) * S := by
  dsimp only
  rw [eq14_actual_forward_direct_sum_apply]
  let D (i : J) := eq14ConcentricPhysicalSubcube h i.val qo
  let u (i : J) := eq14ActualCenteredForwardWave b R h qm (qi * h) i K
    (eq14FiniteForwardCoefficients K (a i))
  let s (i : J) := ∑ j ∈ K, ‖eq14FiniteForwardCoefficients K (a i) j‖^2
  have H (i : J) := eq14_actual_native_window_mask_bounds hb hR hh hi him hmo hw
    i.val K (eq14FiniteForwardCoefficients K (a i)) hα hε hIn hOut
  have h := eq14_native_cross_cube_trial A hA (Finset.univ : Finset J)
    D (fun i => eq14ConcentricPhysicalSubcube_measurable h qo i.val) u s
    (fun i _ => hDA i) (fun i _ j _ hne => hDD i j hne)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hα hε
    (fun i _ => (H i).1) (fun i _ => (H i).2)
  simpa only [Finset.card_univ, Fintype.card_coe, eq14NativeCoefficientEnergy] using h

end C181Broader
