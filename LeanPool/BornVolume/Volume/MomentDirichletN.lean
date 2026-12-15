/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.GaussianCPN
public import LeanPool.BornVolume.Volume.MomentMeasurable
public import LeanPool.BornVolume.Volume.MomentRatioUniformN
public import LeanPool.BornVolume.Volume.MomentBridgeN

/-!
# The moment map pushes the Fubini–Study measure to the uniform measure on the simplex

```
(ratioN ∘ momentMap)∗ μ_FS = M! · vol|_{openSimplexFree}      (map_ratioN_momentMap_fsMeasure)
```

on `ℂℙ^M`: the uniform probability measure on the simplex, or the Dirichlet(1, …, 1) law, in
the free coordinates. For `M = 1` this is Archimedes' hat-box theorem, and in general it is the
Duistermaat–Heckman pushforward for the torus action on `ℂℙ^M`. The proof does not use the
Duistermaat–Heckman theorem. It goes through Gaussians:

1. `gaussianCPN_eq_fubiniStudy`: the Fubini–Study measure is the projectivised standard
   Gaussian on `ℂ^(M+1)`.
2. `map_pi_eq_stdGaussian` and `blockSqNormCurry_map_pi`: the squared moduli of the coordinates
   of a standard Gaussian are independent `Exp(1/2)` variables.
3. `ratioSqNorm_map_expHalf_pi`: normalising independent exponentials by their sum gives the
   uniform law on the simplex by specializing Tau Ceti's normalized Gamma law and chart density.
4. Away from `0`, the free Born vector of the ray of `coordsN y` is the normalised vector of the
   squared moduli of `y`, which joins the two descriptions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix Matrix.UnitaryGroup
open scoped ENNReal LinearAlgebra.Projectivization

namespace BornVolume

variable {M : ℕ}

/-- The standard Gaussian on `ℝ^{(M+1)×2}` has no atom at the origin. -/
theorem pi_gaussianReal_prod_singleton_zero :
    Measure.pi (fun _ : Fin (M + 1) × Fin 2 => gaussianReal 0 1)
        {(0 : (Fin (M + 1) × Fin 2) → ℝ)} = 0 := by
  rw [show ({(0 : (Fin (M + 1) × Fin 2) → ℝ)} : Set ((Fin (M + 1) × Fin 2) → ℝ))
        = Set.univ.pi (fun _ => {(0 : ℝ)}) by
      ext f; simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]; rfl,
    Measure.pi_pi]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Finset.prod_eq_zero (Finset.mem_univ ((0 : Fin (M + 1)), (0 : Fin 2)))
    (measure_singleton _)

/-- **The moment map pushes the Fubini–Study measure to the uniform measure on the
simplex.** The free-coordinate moment map `ratioN ∘ momentMap` pushes the Fubini–Study measure
on `ℂℙ^M` to `M!` times Lebesgue measure on the open simplex (the Dirichlet(1,…,1) law). For
`M = 1` this is Archimedes' hat-box theorem. -/
theorem map_ratioN_momentMap_fsMeasure (p₀ : CPN (M + 1)) :
    Measure.map (fun p : CPN (M + 1) => ratioN (fun i => momentMap p i)) (fsMeasure p₀)
      = (Nat.factorial M : ℝ≥0∞) • volume.restrict openSimplexFree := by
  have : NeZero (M + 1) := ⟨Nat.succ_ne_zero M⟩
  have hratio_meas : Measurable (ratioN (M := M)) := by
    unfold ratioN
    apply measurable_pi_iff.mpr; intro k
    exact (measurable_pi_apply _).div
      (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))
  have hmoment_meas : Measurable (fun p : CPN (M + 1) => fun i => momentMap p i) := by
    apply measurable_pi_iff.mpr; intro i; exact momentMap_measurable i
  have hblock_meas : Measurable (fun y : (Fin (M + 1) × Fin 2) → ℝ =>
      fun i => (y (i, 0)) ^ 2 + (y (i, 1)) ^ 2) := by
    apply measurable_pi_iff.mpr; intro i; fun_prop
  rw [← ratioSqNorm_map_expHalf_pi, ← blockSqNormCurry_map_pi,
    Measure.map_map hratio_meas hblock_meas,
    ← gaussianCPN_eq_fubiniStudy p₀, gaussianCPN, gaussianHN,
    show (fun p : CPN (M + 1) => ratioN (fun i => momentMap p i))
        = ratioN ∘ (fun p => fun i => momentMap p i) from rfl,
    Measure.map_map (hratio_meas.comp hmoment_meas) (measurable_gaussianProjN p₀),
    Measure.map_map ((hratio_meas.comp hmoment_meas).comp (measurable_gaussianProjN p₀))
      coordsN.continuous.measurable,
    ← map_pi_eq_stdGaussian,
    Measure.map_map (((hratio_meas.comp hmoment_meas).comp (measurable_gaussianProjN p₀)).comp
      coordsN.continuous.measurable) (by fun_prop)]
  refine Measure.map_congr ?_
  have hae : ∀ᵐ y ∂(Measure.pi (fun _ : Fin (M + 1) × Fin 2 => gaussianReal 0 1)),
      y ≠ (0 : (Fin (M + 1) × Fin 2) → ℝ) := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [show {a : (Fin (M + 1) × Fin 2) → ℝ | a = 0} = {(0 : (Fin (M + 1) × Fin 2) → ℝ)} from by
        ext a; simp]
    exact pi_gaussianReal_prod_singleton_zero
  filter_upwards [hae] with y hy
  simp only [Function.comp_apply]
  set v : EuclideanSpace ℂ (Fin (M + 1)) := coordsN (WithLp.toLp 2 y) with hvdef
  have hv0 : v ≠ 0 := by
    rw [hvdef]; intro h; apply hy
    have hz : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (M + 1) × Fin 2)) = 0 :=
      coordsN.injective (by rw [h, map_zero])
    simpa using congrArg (WithLp.equiv 2 ((Fin (M + 1) × Fin 2) → ℝ)) hz
  rw [gaussianProjN, dite_eq_right hv0]
  -- Per-coordinate: `‖v i‖² = y(i,0)² + y(i,1)²`, and `∑ᵢ ‖v i‖² = ‖v‖²`.
  have hvival : ∀ i, ‖v i‖ ^ 2 = (y (i, 0)) ^ 2 + (y (i, 1)) ^ 2 := by
    intro i
    have hvieq : v i = ((y (i, 0) : ℂ) + (y (i, 1) : ℂ) * Complex.I) := rfl
    rw [hvieq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hsum : ∑ i, ((y (i, 0)) ^ 2 + (y (i, 1)) ^ 2) = ‖v‖ ^ 2 := by
    rw [euclidean_norm_sq_eq_sum]
    exact (Finset.sum_congr rfl (fun i _ => (hvival i).symm))
  -- The two ratio maps agree coordinatewise (both normalise to `‖v(castSucc k)‖²/‖v‖²`).
  funext k
  simp only [ratioN]
  rw [momentMap_mk v hv0 (Fin.castSucc k), momentMap_sum_eq_one (Projectivization.mk ℂ v hv0),
    div_one, ← hvival (Fin.castSucc k), ← hsum]

end BornVolume
