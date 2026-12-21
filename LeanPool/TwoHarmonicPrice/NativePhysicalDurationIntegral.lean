/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalReverseWindow
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Native Physical Duration Integral -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

instance opProb (ι : Type) [Fintype ι] : IsProbabilityMeasure (μ₀ ι) := by
  unfold μ₀ selectorOperationalLaw selectorLaw
  infer_instance

/-- Restricts Lebesgue measure to the nonnegative duration axis. -/
abbrev durLaw : Measure ℝ :=
  volume.restrict (Ici 0)
theorem Dcont : Continuous (fun z : ℝ × World ι => D R z.2 z.1) := by
  simp_rw [Dapp]
  exact
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f :=
      fun z : ℝ × World ι => fun u => speed R (op R u.toNNReal z.2))
      ((speed R).continuous.comp
        ((op R).continuous (continuous_real_toNNReal.comp continuous_snd)
          (continuous_snd.comp continuous_fst)))
      continuous_fst

/-- Multiplies the clock speeds at the initial and terminal operational states. -/
def weight (r : ℝ) (x : World ι) :=
  ENNReal.ofReal (speed R x) * ENNReal.ofReal (speed R (op R r.toNNReal x))

open scoped C201.AppendixB.Selector
/-- The time and sample variables carry their product Borel structure. -/
theorem clockOpens (ι : Type) [Finite ι] : OpensMeasurableSpace (ℝ × World ι) := by
  let := Fintype.ofFinite ι
  let : OpensMeasurableSpace (World ι) := inferInstance
  let : SecondCountableTopology (World ι) := inferInstance
  infer_instance

attribute [local instance] clockOpens

theorem weight_m : Measurable (Function.uncurry (weight R)) :=
  ((speed R).continuous.measurable.comp measurable_snd).ennreal_ofReal.mul
    (((speed R).continuous.comp
        ((op R).continuous (continuous_real_toNNReal.comp continuous_fst)
          continuous_snd)).measurable.ennreal_ofReal)

theorem subst (x : World ι) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t, f t ∂durLaw) =
      ∫⁻ u, ENNReal.ofReal (speed R (op R u.toNNReal x)) * f (D R x u) ∂durLaw := by
  have hd : ∀ u, HasDerivAt (D R x) (speed R (op R u.toNNReal x)) u := by
    have c : Continuous (fun r : ℝ => speed R (op R r.toNNReal x)) :=
      (speed R).continuous.comp ((op R).continuous continuous_real_toNNReal continuous_const)
    intro u
    rw [funext (Dapp R x)]
    exact (c.integral_hasStrictDerivAt 0 u).hasDerivAt
  have h :=
    lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ici (a := (0 : ℝ)))
      (fun u _ => (hd u).hasDerivWithinAt) (D R x).injective.injOn f
  have b : ∀ u : ℝ, 0 < speed R (op R u.toNNReal x) := fun u =>
    (mul_pos R.B.hp R.B.hl).trans_le (R.B.density_lower ((R.γ, R.p), op R u.toNNReal x))
  simp_rw [OrderIso.image_Ici, Dzero, abs_of_pos (b _)] at h
  exact h

theorem exchange (a : IsProbabilityMeasure R.ν) (F : ℝ → World ι → ℝ≥0∞)
    (h : Measurable (Function.uncurry F)) :
    (∫⁻ t, ∫⁻ x, F t x ∂R.ν ∂durLaw) =
      ∫⁻ u, ∫⁻ x, weight R u x * F (D R x u) x ∂μ₀ ι ∂durLaw := by
  have g : Measurable (Function.uncurry (fun u x => weight R u x * F (D R x u) x)) :=
    (weight_m R).mul (h.comp ((Dcont R).measurable.prodMk measurable_snd))
  rw [lintegral_lintegral_swap h.aemeasurable, lintegral_lintegral_swap g.aemeasurable]
  change
    (∫⁻ x, ∫⁻ t, F t x ∂durLaw ∂(μ₀ ι).withDensity (fun x => ENNReal.ofReal (speed R x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul (μ₀ ι) (g := fun x => ∫⁻ t, F t x ∂durLaw)
      (speed R).continuous.measurable.ennreal_ofReal (h.lintegral_prod_left' (μ := durLaw))]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply, subst R x (fun t => F t x), ←
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [weight, mul_assoc]

end Actual
end C201.AppendixB.Selector.Common.Restart
