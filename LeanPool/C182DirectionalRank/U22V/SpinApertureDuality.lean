/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.FourierCoefficientDuality
public import LeanPool.C182DirectionalRank.U22V.BandCoefficientBound
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Retained fixed-tag Fourier-spin amplitude and its mode Gram. This module
now carries only older preparation support; not another hole or count-law claim. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace U22V

/-- A spin index paired with a Euclidean position in the aperture model. -/
abbrev ApertureSite (d : ℕ) := Fin 3 × EuclideanSpace ℝ (Fin d)

/-- All three spin components are observed inside the physical aperture A. -/
def spinApertureMeasure {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : Measure (ApertureSite d) :=
  (Measure.count : Measure (Fin 3)).prod (volume.restrict A)

/-- Fourier synthesis from the scaled pockets to the spin components of the aperture,
written in the unscaled pocket coordinate p. Its squared normalization is (R/2π)^d. -/
def spinApertureAmplitude {d : ℕ} {S : Finset (Fin 3)} (R θ : ℝ) (p : ProbePoint d S)
    (y : ApertureSite d) : ℂ :=
  (Real.sqrt ((R / (2 * Real.pi)) ^ d) : ℂ) *
    unitPhaseTag (Complex.exp ((θ : ℂ) * Complex.I)) p.1.val y.1 *
    Complex.exp (((R * ⟪y.2, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I)

/-- Contracting the three observed spin components and integrating over the aperture
recovers exactly the DUALITY kernel on modes, with the q−p displacement and its sign. -/
theorem spinAmplitude_modeGram {d : ℕ} {S : Finset (Fin 3)}
    (A : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) (hR : 0 ≤ R) (θ : ℝ)
    (p q : ProbePoint d S) :
    modeGram (spinApertureMeasure A) (spinApertureAmplitude R θ) p q =
      phaseGram (Complex.exp ((θ : ℂ) * Complex.I)) p.1.val q.1.val * apertureBandKernel A R p.2
          q.2 := by
  let c := (R / (2 * Real.pi)) ^ d
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let up := unitPhaseTag z p.1.val
  let uq := unitPhaseTag z q.1.val
  let wp (x : EuclideanSpace ℝ (Fin d)) (p' : EuclideanSpace ℝ (Fin d)) :=
    Complex.exp (((R * ⟪x, p'⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hc : 0 ≤ c := pow_nonneg (div_nonneg hR (by positivity)) _
  have hs : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hc
  have prodwave (x : EuclideanSpace ℝ (Fin d)) : conj (wp x p.2) * wp x q.2 = wp x (q.2-p.2) := by
    unfold wp
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [inner_sub_right, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have tags : (∑ j, uq j * conj (up j)) = phaseGram z p.1.val q.1.val := by
    rw [← unitPhaseTag_inner (Complex.norm_exp_ofReal_mul_I θ) p.1.val q.1.val,
      EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  unfold modeGram
  calc
    _ = ∫ y : ApertureSite d, (uq y.1 * conj (up y.1)) * ((c : ℂ) * wp y.2 (q.2-p.2))
          ∂(Measure.count.prod (volume.restrict A)) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      change conj ((Real.sqrt c : ℂ) * up y.1 * wp y.2 p.2) *
        ((Real.sqrt c : ℂ) * uq y.1 * wp y.2 q.2) = _
      simp only [map_mul, Complex.conj_ofReal]
      rw [← prodwave, ← hs]
      ring
    _ = (∫ j : Fin 3, uq j * conj (up j) ∂Measure.count) *
        ∫ x, (c : ℂ) * wp x (q.2-p.2) ∂volume.restrict A :=
          integral_prod_mul (L := ℂ) (μ := (Measure.count : Measure (Fin 3))) (ν :=
              volume.restrict A)
            (fun j => uq j * conj (up j)) (fun x => (c : ℂ) * wp x (q.2-p.2))
    _ = _ := by rw [integral_count, tags, integral_const_mul]; rfl

end U22V
