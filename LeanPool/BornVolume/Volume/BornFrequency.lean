/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.BornWeight
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Invariant sampling reproduces the Born weights as long-run frequencies

Draw pure states independently from a unitarily invariant probability measure `μ` on `ℂℙᴹ`. For a
unit vector `ψ`, the fraction of draws whose Born vector lies in the `i`-th cell at `ψ` converges
almost surely to the Born weight `‖ψᵢ‖²`. This is the strong law of large numbers applied to the
cell volumes of `LeanPool.BornVolume.Volume.BornWeight`.

* `bornCell ψ i`: the set of states whose Born vector lies in the cell opposite vertex `i` of the
  simplex coned from the Born vector of `ψ`. For `i < M` it is the cell of
  `born_weight_eq_measure_cell`; for `i = M` it is the cell of `born_weight_eq_measure_apexCell`.
* `measure_bornCell`: `μ (bornCell ψ i) = ‖ψᵢ‖²`.
* `freq_tendsto_of_iid`: for identically distributed trials with pairwise independent indicators,
  the empirical frequency of a measurable set converges almost surely to its probability.
* `born_frequencies_tendsto_born_weights`: the main theorem.

The trials are only assumed pairwise independent, which is what Etemadi's strong law
(`ProbabilityTheory.strong_law_ae_real`) needs.

This says that sampling from the invariant measure reproduces the Born weights as frequencies. It
does not derive the Born rule.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Matrix Matrix.UnitaryGroup Projectivization
open scoped ENNReal

namespace BornVolume

/-- **Frequencies of identically distributed trials.** Trials `X n` with common law `μp`, whose
indicators of a measurable set `O` are pairwise independent, have empirical frequency of `O`
converging almost surely to `(μp O).toReal`. The strong law of large numbers for the indicators. -/
theorem freq_tendsto_of_iid
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n))
    {μp : Measure S} (hlaw : ∀ n, Measure.map (X n) P = μp)
    {O : Set S} (hO : MeasurableSet O)
    (hindep :
      Pairwise
        (Function.onFun (fun f g : Ω → ℝ => IndepFun f g P)
          (fun n => Set.indicator (X n ⁻¹' O) (fun _ => (1 : ℝ))))) :
    ∀ᵐ ω ∂ P,
      Tendsto
        (fun N : ℕ =>
          (∑ i ∈ Finset.range N,
              Set.indicator (X i ⁻¹' O) (fun _ => (1 : ℝ)) ω) / (N : ℝ))
        atTop
        (nhds (μp O).toReal) := by
  -- The indicator of trial 0 is bounded, hence integrable.
  have hint : Integrable (Set.indicator (X 0 ⁻¹' O) (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).mono
      ((measurable_const.indicator (hO.preimage (hX 0))).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        by_cases hω : ω ∈ X 0 ⁻¹' O
        · simp [Set.indicator_of_mem hω]
        · simp [Set.indicator_of_notMem hω])
  -- Each indicator is `(indicator O 1) ∘ X n`, and all `X n` have law `μp`.
  have hident : ∀ n,
      IdentDistrib (Set.indicator (X n ⁻¹' O) (fun _ => (1 : ℝ)))
        (Set.indicator (X 0 ⁻¹' O) (fun _ => (1 : ℝ))) P P := fun n => by
    have hfact : ∀ m,
        Set.indicator (X m ⁻¹' O) (fun _ => (1 : ℝ))
          = (Set.indicator O (fun _ => (1 : ℝ))) ∘ X m := fun m => by
      funext ω
      simp only [Function.comp]
      by_cases hω : X m ω ∈ O
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hω), Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem (fun h => hω (Set.mem_preimage.mp h)),
            Set.indicator_of_notMem hω]
    have hXident : IdentDistrib (X n) (X 0) P P :=
      ⟨(hX n).aemeasurable, (hX 0).aemeasurable, by rw [hlaw n, hlaw 0]⟩
    rw [hfact n, hfact 0]
    exact hXident.comp (measurable_const.indicator hO)
  -- The strong law: the empirical mean converges to the mean of trial 0.
  have hSLLN :=
    strong_law_ae_real
      (fun n => Set.indicator (X n ⁻¹' O) (fun _ => (1 : ℝ)))
      hint hindep hident
  -- That mean is `(μp O).toReal`.
  have hmean :
      ∫ ω, Set.indicator (X 0 ⁻¹' O) (fun _ => (1 : ℝ)) ω ∂ P = (μp O).toReal := by
    have h1 :
        ∫ ω, Set.indicator (X 0 ⁻¹' O) (fun _ => (1 : ℝ)) ω ∂ P
          = (P (X 0 ⁻¹' O)).toReal := by
      rw [integral_indicator (hO.preimage (hX 0)), setIntegral_const, smul_eq_mul, mul_one]
      simp [Measure.real]
    rw [h1, ← Measure.map_apply (hX 0) hO, hlaw 0]
  filter_upwards [hSLLN] with ω hω
  rwa [hmean] at hω

variable {M : ℕ}

/-- **The Born cells of a state.** For a unit vector `ψ` of `ℂᴹ⁺¹`, with Born vector
`b = (‖ψ₀‖², …, ‖ψ_{M-1}‖²)` in free coordinates, `bornCell ψ i` is the set of states whose Born
vector lies in the cell opposite vertex `i` of the simplex coned from `b`: the image of the open
simplex under `replaceMap b i` for `i < M`, and under `x ↦ apexLin b x + b` for `i = M`. The
formula defines a set for any `ψ`, but it is the Born cell only when `‖ψ‖ = 1`. -/
noncomputable def bornCell (ψ : EuclideanSpace ℂ (Fin (M + 1))) :
    Fin (M + 1) → Set (CPN (M + 1)) :=
  Fin.lastCases
    ((fun (p : CPN (M + 1)) (k : Fin M) => momentMap p (Fin.castSucc k)) ⁻¹'
      ((fun x => apexLin (fun k => ‖ψ (Fin.castSucc k)‖ ^ 2) x
        + fun k => ‖ψ (Fin.castSucc k)‖ ^ 2) '' openSimplexFree))
    (fun i => (fun (p : CPN (M + 1)) (k : Fin M) => momentMap p (Fin.castSucc k)) ⁻¹'
      (replaceMap (fun k => ‖ψ (Fin.castSucc k)‖ ^ 2) i '' openSimplexFree))

/-- The free-coordinate Born vector `p ↦ (k ↦ momentMap p (Fin.castSucc k))` is measurable. -/
theorem measurable_freeMoment :
    Measurable (fun (p : CPN (M + 1)) (k : Fin M) => momentMap p (Fin.castSucc k)) :=
  measurable_pi_iff.mpr fun k => momentMap_measurable (Fin.castSucc k)

/-- Each Born cell is measurable. -/
theorem measurableSet_bornCell (ψ : EuclideanSpace ℂ (Fin (M + 1))) (i : Fin (M + 1)) :
    MeasurableSet (bornCell ψ i) := by
  induction i using Fin.lastCases with
  | last =>
    rw [bornCell, Fin.lastCases_last]
    exact measurable_freeMoment (apexMap_image_measurableSet _)
  | cast k =>
    rw [bornCell, Fin.lastCases_castSucc]
    exact measurable_freeMoment (replaceMap_image_measurableSet _ k)

/-- **The Born cells have the Born weights as measures.** For a unitarily invariant probability
measure `μ` and a unit vector `ψ`, `μ (bornCell ψ i) = ‖ψᵢ‖²` for every `i`. -/
theorem measure_bornCell (μ : Measure (CPN (M + 1))) [IsProbabilityMeasure μ]
    (hμ : ∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p => U • p) μ = μ)
    (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ : ‖ψ‖ = 1) (i : Fin (M + 1)) :
    μ (bornCell ψ i) = ENNReal.ofReal (‖ψ i‖ ^ 2) := by
  induction i using Fin.lastCases with
  | last =>
    rw [bornCell, Fin.lastCases_last]
    exact born_weight_eq_measure_apexCell μ hμ ψ hψ
  | cast k =>
    rw [bornCell, Fin.lastCases_castSucc]
    exact born_weight_eq_measure_cell μ hμ ψ hψ k

/-- **Invariant sampling reproduces the Born weights as long-run frequencies.** Let `μ` be a
unitarily invariant probability measure on `ℂℙᴹ`, `ψ` a unit vector of `ℂᴹ⁺¹`, and `X n`
pairwise independent random states, each with law `μ`. Almost surely, for every outcome `i`, the
fraction of the first `m` states lying in the Born cell `bornCell ψ i` tends to the Born weight
`‖ψᵢ‖²` as `m → ∞`. The cells depend on `ψ`. -/
theorem born_frequencies_tendsto_born_weights (μ : Measure (CPN (M + 1)))
    [IsProbabilityMeasure μ]
    (hμ : ∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p => U • p) μ = μ)
    (ψ : EuclideanSpace ℂ (Fin (M + 1))) (hψ : ‖ψ‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    (X : ℕ → Ω → CPN (M + 1)) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) Pr = μ)
    (hindep : Pairwise fun m n => IndepFun (X m) (X n) Pr) :
    ∀ᵐ ω ∂Pr, ∀ i : Fin (M + 1),
      Tendsto
        (fun m : ℕ =>
          (∑ k ∈ Finset.range m, Set.indicator (bornCell ψ i) (fun _ => (1 : ℝ)) (X k ω))
            / (m : ℝ))
        atTop (nhds (‖ψ i‖ ^ 2)) := by
  rw [ae_all_iff]
  intro i
  have hO := measurableSet_bornCell ψ i
  have hfact : ∀ n, Set.indicator (X n ⁻¹' bornCell ψ i) (fun _ => (1 : ℝ))
      = Set.indicator (bornCell ψ i) (fun _ => (1 : ℝ)) ∘ X n := fun n => by
    funext ω
    by_cases hω : X n ω ∈ bornCell ψ i
    · rw [Function.comp_apply, Set.indicator_of_mem (Set.mem_preimage.mpr hω),
        Set.indicator_of_mem hω]
    · rw [Function.comp_apply, Set.indicator_of_notMem (fun h => hω (Set.mem_preimage.mp h)),
        Set.indicator_of_notMem hω]
  have hmeas : Measurable (Set.indicator (bornCell ψ i) (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hO
  have hind : Pairwise
      (Function.onFun (fun f g : Ω → ℝ => IndepFun f g Pr)
        (fun n => Set.indicator (X n ⁻¹' bornCell ψ i) (fun _ => (1 : ℝ)))) := by
    intro m n hmn
    simp only [Function.onFun, hfact]
    exact (hindep hmn).comp hmeas hmeas
  have hfreq := freq_tendsto_of_iid hX hlaw hO hind
  rw [measure_bornCell μ hμ ψ hψ i, ENNReal.toReal_ofReal (sq_nonneg _)] at hfreq
  filter_upwards [hfreq] with ω hω
  simpa only [hfact, Function.comp_apply] using hω

end BornVolume
