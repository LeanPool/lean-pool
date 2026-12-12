/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonChangeOfIntensity
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Girsanov theorem for Poisson random measures of finite intensity

Let `Λ` be a finite intensity measure and `φ` a measurable function with `0 < φ < ∞`. The
Poisson random measure with intensity `φ • Λ` (`Λ.withDensity φ`) has the density
`exp (Λ(X) - (φΛ)(X)) · ∏_{x ∈ ξ} φ x = exp (∫ (1 - φ) dΛ) · ∏_{x ∈ ξ} φ x`
against the Poisson random measure with intensity `Λ`, and the two laws are mutually absolutely
continuous. The product over the atoms of `ξ` (with multiplicity) is `Measure.atomProd φ ξ`.

The Poisson process on a finite horizon `[0, T]` is the case `Λ = volume.restrict (Icc 0 T)`.
On `[0, ∞)` the two laws are mutually singular for any constant `φ ≠ 1`, so a finite intensity
is needed.

The proof uses Tau Ceti's sampling representation (`Measure.finitePoissonLawOf`): a Poisson
number of independent points with law `Λ / Λ(X)`. Conditionally on `n` points, the change of
intensity is a product density on `Xⁿ` (Tau Ceti's `pi_withDensity`), and the Poisson weights
match: `(a/b)ⁿ · e^{-b} bⁿ/n! = e^{a-b} · e^{-a} aⁿ/n!`.

## Main results

* `MeasureTheory.Measure.lintegral_finitePoissonLawOf_withDensity`,
  `MeasureTheory.Measure.finitePoissonLawOf_withDensity_eq`: the change of intensity for the
  sampling law, for integrals and as measures.
* `MeasureTheory.Measure.poissonLaw_eq_finitePoissonLawOf`: for a finite intensity, Tau Ceti's
  two constructions of the Poisson law agree.
* `MeasureTheory.Measure.poissonLaw_withDensity_eq`: the Girsanov density.
* `MeasureTheory.Measure.poissonLaw_withDensity_equiv`: mutual absolute continuity.
* `MeasureTheory.Measure.poissonLaw_withDensity_Icc_eq`: the Poisson process on `[0, T]`.

## References

* A. F. Karr, *Point Processes and Their Statistical Inference*, 2nd ed., Marcel Dekker (1991),
  doi:10.1201/9780203743027.
* R.-D. Reiss, *A Course on Point Processes*, Springer (1993),
  doi:10.1007/978-1-4613-9308-5.
* L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
  patterns*, IEEE Trans. Inform. Theory (2024), doi:10.1109/TIT.2024.3472448.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The product `∏_{x ∈ ξ} φ x` over the atoms of a counting measure `ξ`, with multiplicity,
written as `exp (∫ log φ dξ)` with the positive and negative parts of `log φ` separated. -/
noncomputable def atomProd (φ : X → ℝ≥0∞) (ξ : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((∫⁻ x, ENNReal.ofReal (Real.log (φ x).toReal) ∂ξ).toReal -
    (∫⁻ x, ENNReal.ofReal (-Real.log (φ x).toReal) ∂ξ).toReal))

theorem measurable_atomProd {φ : X → ℝ≥0∞} (hφ : Measurable φ) : Measurable (atomProd φ) := by
  have h1 : Measurable fun x => ENNReal.ofReal (Real.log (φ x).toReal) := by fun_prop
  have h2 : Measurable fun x => ENNReal.ofReal (-Real.log (φ x).toReal) := by fun_prop
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_lintegral h1).ennreal_toReal.sub (measurable_lintegral h2).ennreal_toReal))

/-- On a finite sum of Dirac masses, `atomProd` is the product of `φ` over the points. -/
theorem atomProd_sum_dirac {φ : X → ℝ≥0∞} (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) {n : ℕ} (x : Fin n → X) :
    atomProd φ (∑ i, Measure.dirac (x i)) = ∏ i, φ (x i) := by
  have h1 : Measurable fun x => ENNReal.ofReal (Real.log (φ x).toReal) := by fun_prop
  have h2 : Measurable fun x => ENNReal.ofReal (-Real.log (φ x).toReal) := by fun_prop
  simp only [atomProd, lintegral_finsetSum_measure, lintegral_dirac' _ h1, lintegral_dirac' _ h2]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
  have hmax (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  simp only [ENNReal.toReal_ofReal', hmax, Real.exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_log (ENNReal.toReal_pos (hφ0 _) (hφt _)), ENNReal.ofReal_toReal (hφt _)]

/-- Integrating a function of the first `n` coordinates against independent copies of
`Q.withDensity ψ` is integrating it against independent copies of `Q`, times `∏ ψ`. -/
theorem lintegral_infinitePi_withDensity (Q : Measure X) [IsProbabilityMeasure Q]
    {ψ : X → ℝ≥0∞} (hψ : Measurable ψ) [IsProbabilityMeasure (Q.withDensity ψ)] (n : ℕ)
    {g : Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (∑ i ∈ Finset.range n, Measure.dirac (x i))
        ∂Measure.infinitePi (fun _ : ℕ => Q.withDensity ψ) =
      ∫⁻ x, g (∑ i ∈ Finset.range n, Measure.dirac (x i)) * ∏ i ∈ Finset.range n, ψ (x i)
        ∂Measure.infinitePi (fun _ : ℕ => Q) := by
  set I := Finset.range n
  let K : (I → X) → ℝ≥0∞ := fun y => g (∑ i : I, Measure.dirac (y i))
  have hK : Measurable K :=
    hg.comp (Finset.measurable_sum _ fun i _ =>
      Measure.measurable_dirac.comp (measurable_pi_apply i))
  have hP : Measurable fun y : I → X => ∏ i : I, ψ (y i) :=
    Finset.measurable_prod _ fun i _ => hψ.comp (measurable_pi_apply i)
  have hL (x : ℕ → X) : g (∑ i ∈ I, Measure.dirac (x i)) = K (I.restrict x) := by
    simp only [K, Finset.restrict, Finset.sum_coe_sort I (fun i => Measure.dirac (x i))]
  have hR (x : ℕ → X) : ∏ i ∈ I, ψ (x i) = ∏ i : I, ψ (I.restrict x i) := by
    simp only [Finset.restrict, Finset.prod_coe_sort I (fun i => ψ (x i))]
  have hKP : Measurable fun y : I → X => K y * ∏ i : I, ψ (y i) := hK.mul hP
  have e1 : ∫⁻ x, K (I.restrict x) ∂Measure.infinitePi (fun _ : ℕ => Q.withDensity ψ) =
      ∫⁻ y, K y ∂Measure.pi (fun _ : I => Q.withDensity ψ) := by
    rw [← lintegral_map hK (Finset.measurable_restrict I), infinitePi_map_restrict]
  have e2 : ∫⁻ x, K (I.restrict x) * ∏ i : I, ψ (I.restrict x i)
        ∂Measure.infinitePi (fun _ : ℕ => Q) =
      ∫⁻ y, K y * ∏ i : I, ψ (y i) ∂Measure.pi (fun _ : I => Q) := by
    rw [← lintegral_map hKP (Finset.measurable_restrict I), infinitePi_map_restrict]
  simp_rw [hL, hR]
  rw [e1, e2, TauCeti.pi_withDensity _ (fun _ => hψ),
    lintegral_withDensity_eq_lintegral_mul _ hP hK]
  simp only [Pi.mul_apply, mul_comm]

/-- The Poisson weights at total mass `b` rescaled to those at mass `a`, allowing `a = 0`. -/
theorem pow_mul_poissonMeasure_singleton {a b : ℝ≥0∞} (hat : a ≠ ∞) (hb : b ≠ 0)
    (hbt : b ≠ ∞) (n : ℕ) :
    (a * b⁻¹) ^ n * poissonMeasure b.toNNReal {n} =
      ENNReal.ofReal (Real.exp (a.toReal - b.toReal)) * poissonMeasure a.toNNReal {n} := by
  have hB : 0 < b.toReal := ENNReal.toReal_pos hb hbt
  have hab : a * b⁻¹ = ENNReal.ofReal (a.toReal / b.toReal) := by
    rw [ENNReal.ofReal_div_of_pos hB, ENNReal.ofReal_toReal hat, ENNReal.ofReal_toReal hbt,
      div_eq_mul_inv]
  rw [poissonMeasure_singleton, poissonMeasure_singleton, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.coe_toNNReal_eq_toReal, hab, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hb' : b.toNNReal ≠ 0 := by simp [ENNReal.toNNReal_eq_zero_iff, hb, hbt]
  have hweight := poissonWeight_mul_poissonLR hb' a.toNNReal n
  simp only [poissonLR, ENNReal.coe_toNNReal_eq_toReal] at hweight
  have hexp : Real.exp (a.toReal - b.toReal) * Real.exp (b.toReal - a.toReal) = 1 := by
    rw [← Real.exp_add, show a.toReal - b.toReal + (b.toReal - a.toReal) = 0 by ring,
      Real.exp_zero]
  rw [← hweight]
  calc
    _ = (Real.exp (a.toReal - b.toReal) * Real.exp (b.toReal - a.toReal)) *
        ((a.toReal / b.toReal) ^ n * (Real.exp (-b.toReal) * b.toReal ^ n / n.factorial)) := by
      rw [hexp, one_mul]
    _ = _ := by ring

/-- **Change of intensity for finite Poisson sampling, integral form.** `G` is any measurable
functional equal to `∏ φ` on finite sums of Dirac masses. -/
theorem lintegral_finitePoissonLawOf_withDensity (Λ : Measure X) [IsFiniteMeasure Λ]
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
    (hφ0 : ∀ x, φ x ≠ 0) {G : Measure X → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ (n : ℕ) (x : Fin n → X), G (∑ i, Measure.dirac (x i)) = ∏ i, φ (x i))
    {g : Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ, g ξ ∂(Λ.withDensity φ).finitePoissonLawOf =
      ∫⁻ ξ, g ξ * (ENNReal.ofReal (Real.exp ((Λ univ).toReal -
        (Λ.withDensity φ univ).toReal)) * G ξ) ∂Λ.finitePoissonLawOf := by
  have hG' (n : ℕ) (x : ℕ → X) :
      G (∑ i ∈ Finset.range n, Measure.dirac (x i)) = ∏ i ∈ Finset.range n, φ (x i) := by
    have := hG n (fun i => x i)
    rwa [Fin.sum_univ_eq_sum_range (fun i => Measure.dirac (x i)),
      Fin.prod_univ_eq_prod_range (fun i => φ (x i))] at this
  have hm (c : ℝ≥0∞) : Measurable fun ξ : Measure X => g ξ * (c * G ξ) :=
    hg.mul (measurable_const.mul hGm)
  by_cases hΛ : Λ = 0
  · subst hΛ
    have h0 : G 0 = 1 := by simpa using hG 0 Fin.elim0
    simp only [withDensity_zero_left, finitePoissonLawOf_zero]
    rw [lintegral_dirac' _ hg, lintegral_dirac' _ (hm _)]
    simp [h0]
  set a := Λ univ with ha_def
  set b := Λ.withDensity φ univ with hb_def
  have ha : a ≠ 0 := Measure.measure_univ_ne_zero.2 hΛ
  have hat : a ≠ ∞ := measure_ne_top _ _
  have hbt : b ≠ ∞ := measure_ne_top _ _
  have hac : Λ ≪ Λ.withDensity φ :=
    withDensity_absolutelyContinuous' hφ.aemeasurable (.of_forall hφ0)
  have hb : b ≠ 0 := fun h => ha (hac h)
  have : NeZero Λ := ⟨hΛ⟩
  have : NeZero (Λ.withDensity φ) := ⟨fun h => hb (by rw [hb_def, h]; rfl)⟩
  set Q := a⁻¹ • Λ
  set ψ : X → ℝ≥0∞ := fun x => a * b⁻¹ * φ x
  have hψ : Measurable ψ := measurable_const.mul hφ
  have hQ' : b⁻¹ • Λ.withDensity φ = Q.withDensity ψ := by
    have : ψ = (a * b⁻¹) • φ := rfl
    rw [this, withDensity_smul _ hφ, withDensity_smul_measure, smul_smul, mul_comm a,
      mul_assoc, ENNReal.mul_inv_cancel ha hat, mul_one]
  have : IsProbabilityMeasure (Q.withDensity ψ) := by rw [← hQ']; infer_instance
  rw [finitePoissonLawOf_def, finitePoissonLawOf_def, ← ha_def, ← hb_def, hQ',
    lintegral_finitePoissonLaw _ _ hg,
    lintegral_finitePoissonLaw _ _ (hm _),
    lintegral_countable', lintegral_countable']
  refine tsum_congr fun n => ?_
  rw [lintegral_infinitePi_withDensity Q hψ n hg]
  have hint : ∀ x : ℕ → X, g (∑ i ∈ Finset.range n, Measure.dirac (x i)) *
      ∏ i ∈ Finset.range n, ψ (x i) =
      (a * b⁻¹) ^ n * (g (∑ i ∈ Finset.range n, Measure.dirac (x i)) *
        ∏ i ∈ Finset.range n, φ (x i)) := fun x => by
    simp only [ψ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    ring
  have hint' : ∀ x : ℕ → X, g (∑ i ∈ Finset.range n, Measure.dirac (x i)) *
      (ENNReal.ofReal (Real.exp (a.toReal - b.toReal)) *
        G (∑ i ∈ Finset.range n, Measure.dirac (x i))) =
      ENNReal.ofReal (Real.exp (a.toReal - b.toReal)) *
        (g (∑ i ∈ Finset.range n, Measure.dirac (x i)) * ∏ i ∈ Finset.range n, φ (x i)) :=
    fun x => by rw [hG']; ring
  have hm : Measurable fun x : ℕ → X => g (∑ i ∈ Finset.range n, Measure.dirac (x i)) *
      ∏ i ∈ Finset.range n, φ (x i) :=
    (hg.comp (Finset.measurable_sum _ fun i _ =>
      Measure.measurable_dirac.comp (measurable_pi_apply i))).mul
      (Finset.measurable_prod _ fun i _ => hφ.comp (measurable_pi_apply i))
  simp_rw [hint, hint']
  rw [lintegral_const_mul _ hm, lintegral_const_mul _ hm, mul_comm _ (∫⁻ _, _ ∂_),
    mul_comm (ENNReal.ofReal _) (∫⁻ _, _ ∂_), mul_assoc, mul_assoc,
    pow_mul_poissonMeasure_singleton hat hb hbt]

/-- **Change of intensity for finite Poisson sampling.** -/
theorem finitePoissonLawOf_withDensity_eq (Λ : Measure X) [IsFiniteMeasure Λ]
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
    (hφ0 : ∀ x, φ x ≠ 0) {G : Measure X → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ (n : ℕ) (x : Fin n → X), G (∑ i, Measure.dirac (x i)) = ∏ i, φ (x i)) :
    (Λ.withDensity φ).finitePoissonLawOf = Λ.finitePoissonLawOf.withDensity fun ξ =>
      ENNReal.ofReal (Real.exp ((Λ univ).toReal - (Λ.withDensity φ univ).toReal)) * G ξ := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator_one hs,
    lintegral_finitePoissonLawOf_withDensity Λ hφ hφ0 hGm hG (measurable_one.indicator hs),
    ← lintegral_indicator hs]
  refine lintegral_congr fun ξ => ?_
  by_cases h : ξ ∈ s <;> simp [h]

/-- For a finite intensity, the countable sampling construction `poissonLaw` is the single-piece
sampling law `finitePoissonLawOf`: both are the law of a Poisson random measure. -/
theorem poissonLaw_eq_finitePoissonLawOf (Λ : Measure X) [IsFiniteMeasure Λ] :
    Λ.poissonLaw = Λ.finitePoissonLawOf := by
  have h : IsPoissonRandomMeasure Λ.finitePoissonLawOf id Λ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun _ hf => laplaceFunctional_finitePoissonLawOf Λ hf
  have := h.hasLaw_poissonLaw.map_eq
  rwa [Measure.map_id, eq_comm] at this

/-- The Girsanov density of the Poisson random measure with intensity `φ • Λ` against the one
with intensity `Λ`: `exp (Λ(X) - (φΛ)(X)) · ∏_{x ∈ ξ} φ x`. -/
noncomputable def poissonLawDensity (Λ : Measure X) (φ : X → ℝ≥0∞) (ξ : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((Λ univ).toReal - (Λ.withDensity φ univ).toReal)) * atomProd φ ξ

theorem measurable_poissonLawDensity (Λ : Measure X) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (poissonLawDensity Λ φ) :=
  measurable_const.mul (measurable_atomProd hφ)

/-- **Girsanov theorem for Poisson random measures.** For a finite intensity `Λ` and a
measurable `φ` with `0 < φ < ∞` and `∫ φ dΛ < ∞`, the Poisson law with intensity `φ • Λ` has
density `poissonLawDensity Λ φ` against the Poisson law with intensity `Λ`. -/
theorem poissonLaw_withDensity_eq (Λ : Measure X) [IsFiniteMeasure Λ]
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) :
    (Λ.withDensity φ).poissonLaw = Λ.poissonLaw.withDensity (poissonLawDensity Λ φ) := by
  rw [poissonLaw_eq_finitePoissonLawOf, poissonLaw_eq_finitePoissonLawOf]
  exact finitePoissonLawOf_withDensity_eq Λ hφ hφ0 (measurable_atomProd hφ)
    fun n x => atomProd_sum_dirac hφ hφ0 hφt x

/-- **Equivalence of the Poisson laws.** Under the hypotheses of `poissonLaw_withDensity_eq`,
the Poisson laws with intensities `φ • Λ` and `Λ` are mutually absolutely continuous. -/
theorem poissonLaw_withDensity_equiv (Λ : Measure X) [IsFiniteMeasure Λ]
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) :
    (Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw ∧
      Λ.poissonLaw ≪ (Λ.withDensity φ).poissonLaw := by
  rw [poissonLaw_withDensity_eq Λ hφ hφ0 hφt]
  refine ⟨withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' (measurable_poissonLawDensity Λ hφ).aemeasurable ?_⟩
  exact .of_forall fun ξ => by
    unfold poissonLawDensity atomProd
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- **Girsanov theorem for the Poisson process on `[0, T]`.** For a
measurable `φ : ℝ → ℝ≥0∞` with `0 < φ < ∞` and `∫_0^T φ < ∞`, the Poisson process on `[0, T]`
with intensity `φ` has density `exp (∫_0^T (1 - φ)) · ∏_{x ∈ N} φ x` against the standard Poisson
process on `[0, T]`, and the two laws are equivalent. -/
theorem poissonLaw_withDensity_Icc_eq (T : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) (hint : ∫⁻ x in Icc 0 T, φ x ≠ ∞) :
    haveI : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) T)).withDensity φ) :=
      isFiniteMeasure_withDensity hint
    ((volume.restrict (Icc (0 : ℝ) T)).withDensity φ).poissonLaw =
        (volume.restrict (Icc (0 : ℝ) T)).poissonLaw.withDensity
          (poissonLawDensity (volume.restrict (Icc 0 T)) φ) ∧
      ((volume.restrict (Icc (0 : ℝ) T)).withDensity φ).poissonLaw ≪
        (volume.restrict (Icc (0 : ℝ) T)).poissonLaw ∧
      (volume.restrict (Icc (0 : ℝ) T)).poissonLaw ≪
        ((volume.restrict (Icc (0 : ℝ) T)).withDensity φ).poissonLaw :=
  haveI : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) T)).withDensity φ) :=
    isFiniteMeasure_withDensity hint
  ⟨poissonLaw_withDensity_eq _ hφ hφ0 hφt, poissonLaw_withDensity_equiv _ hφ hφ0 hφt⟩

end MeasureTheory.Measure
