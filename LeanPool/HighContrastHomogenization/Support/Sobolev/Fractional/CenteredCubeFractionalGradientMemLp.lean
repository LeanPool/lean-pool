/-
Copyright (c) 2026 Scott Armstrong, Tuomo Kuusi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Tuomo Kuusi
-/

module

public import LeanPool.HighContrastHomogenization.Support.Sobolev.Foundations.CubeCalderonZygmund.FiniteLpBelowTwo

/-!
# Coarse-graining support: Support.Sobolev.Fractional.CenteredCubeFractionalGradientMemLp

Imported from the Apache-2.0 CoarseGraining development at commit
`c7ddd76c08ade64fed1b8d2ca51be14dfee8deb4`.
-/

public section

/-!
# Finite-exponent gradient membership for fractional divergence data

This file packages the supplied-solution Calderón--Zygmund estimate as a
literal normalized-cube `L^q` membership witness for the given `H¹₀`
gradient.
-/

namespace HCPolySupport

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A supplied zero-trace centered-cube divergence solution driven by
fractional `L² ∩ L^q` data has a literal normalized-cube `L^q` gradient. -/
theorem centeredCubeH10ScalarDivergence_grad_memLp
    (d : ℕ) [NeZero d] (q : FiniteLpExponent) (m : ℤ) (sigma0 : ℝ)
    (s : FractionalOrder)
    (h : CubeEuclideanWspL2Field (originCube d m) s q)
    (w : H10Function (openCubeSet (originCube d m)))
    (hsigma0 : 0 < sigma0)
    (hsolution : IsCenteredCubeH10ScalarDivergenceSolution m sigma0 w h.toLpTwo) :
    MemLp (fun x => HilbertVec.ofVec (w.toH1Function.grad x)) q.exponent
      (normalizedCubeMeasure (originCube d m)) := by
  obtain ⟨C, hCtop, hC⟩ := CubeCalderonZygmund.centeredCubeH10ScalarDivergence_cz d q
  let hField : CubeEuclideanL2LpField (originCube d m) q :=
    { toField := h.toField
      euclideanMemLp := h.euclideanMemLp
      euclideanMemL2 := h.euclideanMemL2 }
  have hgrad_l2 : MemLp (fun x => HilbertVec.ofVec (w.toH1Function.grad x)) 2
      (normalizedCubeMeasure (originCube d m)) := by
    rw [MeasureTheory.memLp_piLp_iff]
    intro i
    simpa only [HilbertVec.ofVec, PiLp.toLp_apply] using
      w.toH1Function.grad_memL2_normalizedCubeMeasure i
  have hbound :
      eLpNorm (fun x => HilbertVec.ofVec (w.toH1Function.grad x)) q.exponent
          (normalizedCubeMeasure (originCube d m)) ≤
        C * (ENNReal.ofReal sigma0)⁻¹ *
          eLpNorm (fun x => HilbertVec.ofVec (h.toField x)) q.exponent
            (normalizedCubeMeasure (originCube d m)) := by
    simpa only [BoundedMeasurableDomain.normalizedEuclideanLpENorm,
      BoundedMeasurableDomain.normalizedLpENorm, centeredCubeDomain,
      cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure,
      euclideanNorm_eq_norm_ofVec,
      MeasureTheory.eLpNorm_norm _ hgrad_l2.aestronglyMeasurable,
      MeasureTheory.eLpNorm_norm _ h.euclideanMemLp.aestronglyMeasurable, hField] using
      hC m sigma0 hField w hsigma0 (by simpa only [hField] using! hsolution)
  refine (memLp_iff_eLpNorm_of_isFiniteMeasure).mpr <| hbound.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hCtop (ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr hsigma0))).lt_top)
    h.euclideanMemLp.eLpNorm_lt_top)

end

end HCPolySupport
