/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LawLimit
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The derivative balance identities imply simultaneous invariance along diagonals. -/

public section

namespace FPPLattice

open MeasureTheory Filter
open scoped NNReal

theorem sc_bal_ae_diag_invariant
    (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ)) (K : ℝ≥0)
    (hLip : ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
      LipschitzWith K (f : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hbal : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      let p : Fin 2 → C(EuclideanSpace ℝ (Fin 2), ℝ) → ℝ :=
        fun i f => - fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℝ) z (EuclideanSpace.single i 1)
      ∀ i : Fin 2, (∫ f, (p 0 f + p 1 f) * p i f ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ))) =
        0) :
    ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
      ∀ (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      f (z + s • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) = f z := by
  let v (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
  let vD := v 0 + v 1
  have hm (u : EuclideanSpace ℝ (Fin 2)) :
      Measurable (fun p : C(EuclideanSpace ℝ (Fin 2), ℝ) × EuclideanSpace ℝ (Fin 2) =>
        fderiv ℝ (p.1 : EuclideanSpace ℝ (Fin 2) → ℝ) p.2 u) :=
    measurable_fderiv_apply_const_with_param ℝ continuous_eval u
  have hzero : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ∀ᵐ (f : C(EuclideanSpace ℝ (Fin
    2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
      fderiv ℝ (f : _ → ℝ) z vD = 0 := by
    filter_upwards [hbal] with z hz
    let p (i : Fin 2) (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) :=
      -fderiv ℝ (f : _ → ℝ) z (v i)
    let g (i : Fin 2) (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) := (p 0 f + p 1 f) * p i f
    have hp (i : Fin 2) : Measurable (p i) :=
      ((hm (v i)).comp (measurable_id.prodMk measurable_const)).neg
    have hg (i : Fin 2) : Integrable (g i) (Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)) := by
      refine (integrable_const (((K : ℝ) + K) * K)).mono'
        (((hp 0).add (hp 1)).mul (hp i)).aestronglyMeasurable ?_
      filter_upwards [hLip] with f hf
      have hb (l : Fin 2) : ‖p l f‖ ≤ (K : ℝ) := by
        dsimp only [p]
        rw [norm_neg]
        calc
          _ ≤ ‖fderiv ℝ (f : _ → ℝ) z‖ * ‖v l‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K : ℝ) := by
            simpa [v] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hf
      dsimp only [g]
      rw [norm_mul]
      exact mul_le_mul ((norm_add_le _ _).trans (add_le_add (hb 0) (hb 1))) (hb i)
        (norm_nonneg _) (by positivity)
    have hsq (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) :
        (p 0 f + p 1 f) ^ 2 = g 0 f + g 1 f := by dsimp [g]; ring
    have hsqInt : Integrable (fun f => (p 0 f + p 1 f) ^ 2) (Λ : Measure C(EuclideanSpace ℝ (Fin
      2), ℝ)) := by
      simp_rw [hsq]
      exact (hg 0).add (hg 1)
    have hsum : ∫ f, (p 0 f + p 1 f) ^ 2 ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)) = 0 := by
      simp_rw [hsq]
      rw [integral_add (hg 0) (hg 1), show (∫ f, g 0 f ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2),
        ℝ))) = 0 from hz 0,
        show (∫ f, g 1 f ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ))) = 0 from hz 1, add_zero]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun f => sq_nonneg (p 0 f + p 1 f)) hsqInt).mp hsum] with f hf
    have he := eq_zero_of_pow_eq_zero hf
    dsimp only [vD, p] at *
    rw [map_add]
    linarith only [he]
  have hmeas : MeasurableSet {p : C(EuclideanSpace ℝ (Fin 2), ℝ) × EuclideanSpace ℝ (Fin 2) |
      fderiv ℝ (p.1 : _ → ℝ) p.2 vD = 0} :=
    measurableSet_eq_fun (hm vD) measurable_const
  have hzero' := (Measure.ae_ae_comm hmeas).mpr hzero
  filter_upwards [hLip, hzero'] with f hf hd
  exact eq_of_fderiv_diag_eq_zero hf hd

end FPPLattice
