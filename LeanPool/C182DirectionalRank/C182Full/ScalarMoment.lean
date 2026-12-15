/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.DirectedFeatureLimit
public import LeanPool.C182DirectionalRank.Fredholm.HilbertCompression
public import LeanPool.C182DirectionalRank.U22V.CountVoidInversion
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Arbitrary scalar feature, without spin or tags. Factorial moments are the
probabilistic premise; no tail majorant, hole identity, or cylinder limit is a premise. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter ContinuousLinearMap C182Fredholm C182Rank U22V
open scoped Topology InnerProductSpace ComplexConjugate
namespace C182Full
variable {X H I : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- All binomial count moments exist and agree with the corresponding kernel coefficients. -/
def FactorialLaw (μ : Measure X) (K : X → X → ℂ) (ρ : Measure ℕ) : Prop :=
  (∀ k, Integrable (fun n : ℕ => (n.choose k : ℝ)) ρ) ∧
  ∀ k, countMoment ρ k = coefficient μ K k
/-- Gram kernel obtained by taking inner products of the two feature vectors. -/
def featureKernel (e : X → H) (x y : X) := inner ℂ (e x) (e y)
theorem gram_coefficient_bound (μ : Measure X) [IsFiniteMeasure μ] (e : X → H)
    {C : ℝ} (bound : ∀ x, ‖e x‖ ^ 2 ≤ C) (n : ℕ) :
    ‖coefficient μ (featureKernel e) n‖ ≤ (C*μ.real Set.univ)^n/n.factorial := by
  let μn := Measure.pi fun _ : Fin n => μ
  have h := norm_integral_le_of_norm_le_const (μ:=μn)
    (f:=fun p : Fin n → X => (corr (featureKernel e) p).re) (C:=C^n) <|
    Eventually.of_forall fun p => (Complex.abs_re_le_norm _).trans <|
      norm_det_le_diag_bound (Matrix.posSemidef_gram ℂ (e ∘ p)) C
        (fun i => by change (inner ℂ (e (p i)) (e (p i))).re ≤ C
                     exact (inner_self_eq_norm_sq (𝕜:=ℂ) (e (p i))).le.trans (bound _))
  have mass : μn.real Set.univ = μ.real Set.univ ^ n := by
    simp [μn,Measure.real,Measure.pi_univ, ENNReal.toReal_pow]
  rw [mass,←mul_pow] at h
  simpa only [coefficient,norm_div,Real.norm_natCast] using div_le_div_of_nonneg_right h
      (Nat.cast_nonneg n.factorial)
theorem scalar_feature_hole [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] [BorelSpace X]
    [DecidableEq I] (μ : Measure X) [IsFiniteMeasure μ] (e : X → H) (hc : Continuous e)
    {C : ℝ} (hn : ∀ x, ‖e x‖ ^ 2 ≤ C) (T : H →L[ℂ] H)
    (entry : ∀ v w, (∫ x, ⟪v, e x⟫_ℂ * conj ⟪w, e x⟫_ℂ ∂μ) = ⟪v, T w⟫_ℂ)
    (b : HilbertBasis I ℂ H) (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (law : FactorialLaw μ (featureKernel e) ρ) :
    Tendsto (fun s : Finset I => (compression (ContinuousLinearMap.id ℂ H-T) b s).det.re) atTop (𝓝
        (ρ.real {0})) := by
  let φ := frameCoefficient b e
  have hbc (i : I) : Continuous (φ i) := continuous_const.inner hc
  have hbs (s : Finset I) (y : X) : ∑ j ∈ s, ‖φ j y‖^2 ≤ C := (frameCoefficient_bessel b e s
      y).trans (hn y)
  have h1 (i : I) (y : X) : ‖φ i y‖^2 ≤ C := by simpa only [Finset.sum_singleton] using hbs {i} y
  have hi (i j : I) : Integrable (fun x => φ i x*conj (φ j x)) μ := by
    refine Integrable.of_bound (((hbc i).mul (Complex.continuous_conj.comp (hbc
        j))).aestronglyMeasurable) C (Eventually.of_forall fun x => ?_)
    rw [norm_mul,Complex.norm_conj];nlinarith [h1 i x,h1 j x,sq_nonneg (‖φ i x‖-‖φ j x‖)]
  have h := directed_feature_det μ b e hbc hi C hbs
  have he (s : Finset I) : 1-sectionGram μ (frameCoefficient b
      e) s = compression (ContinuousLinearMap.id ℂ H-T) b s := by
    ext i j
    change (1 : Matrix s s ℂ) i j - (∫ x, ⟪b i.val,e x⟫_ℂ * conj ⟪b j.val,
        e x⟫_ℂ ∂μ) = ⟪b i.val,b j.val-T (b j.val)⟫_ℂ
    rw [entry,inner_sub_right,orthonormal_iff_ite.mp b.orthonormal]
    simp only [Matrix.one_apply,Subtype.ext_iff]
  have sm : Summable (countMoment ρ) := (Real.summable_pow_div_factorial (C*μ.real
      Set.univ)).of_norm_bounded
    (fun n => by rw [law.2]; exact gram_coefficient_bound μ e hn n)
  have hs := (countVoid_hasSum ρ law.1 sm).tsum_eq
  simp_rw [law.2] at hs
  change (∑' k, (-1 : ℝ)^k * coefficient μ (fun y z => ⟪e y,e z⟫_ℂ) k) = _ at hs
  simpa only [he,hs] using h
end C182Full
