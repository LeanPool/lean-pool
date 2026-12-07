/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRelativeProduct
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality

/-!
# Expected window averages for relative Bernoulli products

For a fixed finite quantization word, the conditional laws on its cells
define a product law on each finite window. Averaging these conditional
expectations along a weighted-normal label sequence converges to the
unconditional product integral. The proof expands the product measure using
the finite mixture of conditional cell laws, and then applies the
finite-alphabet window-average theorem. Kamae (1973), Section 1,
pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction ENNReal

/-- The product law on a finite window is the mixture of the conditional
product laws, with weights given by the probabilities of the label words.
Kamae (1973), Section 1, pp. 123–124. -/
private theorem relativeConditionalProduct_measure_decomposition
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) (r : ℕ) :
    Measure.pi (fun _ : Fin r => P) =
      ∑ u : Fin r → Fin q.size,
        (∏ j : Fin r, P (quantizationCell q (u j))) •
          Measure.pi (fun j : Fin r => conditionalCellMeasure P q (u j)) := by
  classical
  let : ∀ (u : Fin r → Fin q.size) (j : Fin r),
      IsProbabilityMeasure (conditionalCellMeasure P q (u j)) :=
    fun u j => conditionalCellMeasure_probability P q (u j)
  apply Measure.pi_eq
  intro s hs
  have hcoord (j : Fin r) :
      P (s j) =
        ∑ a : Fin q.size,
          P (quantizationCell q a) *
            conditionalCellMeasure P q a (s j) := by
    calc
      P (s j) =
          (∑ a : Fin q.size,
            P (quantizationCell q a) • conditionalCellMeasure P q a) (s j) := by
              rw [← conditionalCellMeasure_mixture P q]
      _ = ∑ a : Fin q.size,
          P (quantizationCell q a) *
            conditionalCellMeasure P q a (s j) := by
              simp [smul_apply]
  have hprod :
      (∏ j : Fin r, P (s j)) =
        ∑ u : Fin r → Fin q.size,
          (∏ j : Fin r, P (quantizationCell q (u j))) *
            (∏ j : Fin r, conditionalCellMeasure P q (u j) (s j)) := by
    calc
      (∏ j : Fin r, P (s j)) =
          ∏ j : Fin r, ∑ a : Fin q.size,
            P (quantizationCell q a) *
              conditionalCellMeasure P q a (s j) := by
                apply Finset.prod_congr rfl
                intro j hj
                exact hcoord j
      _ = ∑ u : Fin r → Fin q.size,
          ∏ j : Fin r,
            (P (quantizationCell q (u j)) *
              conditionalCellMeasure P q (u j) (s j)) := by
                simpa using
                  (Finset.prod_univ_sum
                    (fun _ : Fin r => (Finset.univ : Finset (Fin q.size)))
                    (fun j a =>
                      P (quantizationCell q a) *
                        conditionalCellMeasure P q a (s j)))
      _ = ∑ u : Fin r → Fin q.size,
          (∏ j : Fin r, P (quantizationCell q (u j))) *
            (∏ j : Fin r, conditionalCellMeasure P q (u j) (s j)) := by
                apply Finset.sum_congr rfl
                intro u hu
                rw [Finset.prod_mul_distrib]
  simp only [sum_apply, smul_apply, Measure.pi_pi]
  exact hprod.symm

/-- The finite weighted sum of conditional window expectations is the
unconditional product integral. Kamae (1973), Section 1, pp. 123–124. -/
private theorem relativeExpectedWordSum_eq_integral
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (r : ℕ) (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    (∑ u : Fin r → Fin q.size,
      (quantizationLetterLaw P q).wordMass (List.ofFn u) *
        relativeWindowExpectation P q r F u) =
      ∫ w : Fin r → X, F w ∂(Measure.pi (fun _ : Fin r => P)) := by
  classical
  let c : (Fin r → Fin q.size) → ℝ≥0∞ :=
    fun u => ∏ j : Fin r, P (quantizationCell q (u j))
  let ν : (Fin r → Fin q.size) → Measure (Fin r → X) :=
    fun u => Measure.pi (fun j : Fin r => conditionalCellMeasure P q (u j))
  let : ∀ (u : Fin r → Fin q.size) (j : Fin r),
      IsProbabilityMeasure (conditionalCellMeasure P q (u j)) :=
    fun u j => conditionalCellMeasure_probability P q (u j)
  have hc_le_one (u : Fin r → Fin q.size) : c u ≤ 1 := by
    dsimp [c]
    apply Finset.prod_le_one
    intro j _
    calc
      P (quantizationCell q (u j)) ≤ P Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hc_ne_top (u : Fin r → Fin q.size) : c u ≠ ∞ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (hc_le_one u) (by simp)
  have hFint (u : Fin r → Fin q.size) : Integrable F (ν u) := by
    let f : BoundedContinuousFunction (Fin r → X) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
    exact BoundedContinuousFunction.integrable (ν u) f
  have hFintScaled (u : Fin r → Fin q.size) :
      Integrable F (c u • ν u) :=
    (hFint u).smul_measure (hc_ne_top u)
  have hdecomp :
      Measure.pi (fun _ : Fin r => P) =
        ∑ u : Fin r → Fin q.size, c u • ν u := by
    simpa [c, ν] using
      (relativeConditionalProduct_measure_decomposition P q r)
  have hword (u : Fin r → Fin q.size) :
      (quantizationLetterLaw P q).wordMass (List.ofFn u) = (c u).toReal := by
    simp [LetterDistribution.wordMass_ofFn, quantizationLetterLaw,
      quantizationMass, c, ENNReal.toReal_prod]
  calc
    (∑ u : Fin r → Fin q.size,
      (quantizationLetterLaw P q).wordMass (List.ofFn u) *
        relativeWindowExpectation P q r F u) =
      ∑ u : Fin r → Fin q.size,
        (c u).toReal * ∫ w : Fin r → X, F w ∂ν u := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [hword u]
          simp [relativeWindowExpectation, ν]
    _ = ∫ w : Fin r → X, F w ∂(Measure.pi (fun _ : Fin r => P)) := by
          rw [hdecomp]
          symm
          rw [integral_finsetSum_measure
            (s := Finset.univ)
            (μ := fun u : Fin r → Fin q.size => c u • ν u)
            (f := F)
            (fun u hu => hFintScaled u)]
          simp_rw [integral_smul_measure, smul_eq_mul]

/-- Weighted normality of the quantized sequence forces convergence of the
mean conditional window expectations to the product integral. Kamae (1973),
Section 1, pp. 123–124. -/
theorem relativeExpectedMeans_tendsto
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size)
    (hy : IsWeightedNormal (quantizationLetterLaw P q) y)
    (r : ℕ) (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    Tendsto
      (fun N : ℕ =>
        (∑ i ∈ Finset.range N,
          relativeWindowExpectation P q r F
            (fun j : Fin r => y (i + j.val))) / (N : ℝ))
      atTop
      (𝓝 (∫ w : Fin r → X, F w ∂
        (Measure.pi (fun _ : Fin r => P)))) := by
  classical
  let H : List (Fin q.size) → ℝ := fun w =>
    if hw : w.length = r then
      relativeWindowExpectation P q r F
        (fun j : Fin r => w.get (Fin.cast hw.symm j))
    else 0
  have hH_word (u : Fin r → Fin q.size) :
      H (List.ofFn u) = relativeWindowExpectation P q r F u := by
    simp [H]
  have hH_window (i : ℕ) :
      H (prefixList (fun j => y (i + j)) r) =
        relativeWindowExpectation P q r F
          (fun j : Fin r => y (i + j.val)) := by
    simp [H, prefixList]
  have hseq :
      (fun N : ℕ =>
        (∑ i ∈ Finset.range N,
          H (prefixList (fun j => y (i + j)) r)) / (N : ℝ)) =
      (fun N : ℕ =>
        (∑ i ∈ Finset.range N,
          relativeWindowExpectation P q r F
            (fun j : Fin r => y (i + j.val))) / (N : ℝ)) := by
    funext N
    simp [hH_window]
  have hlim :
      (∑ u : Fin r → Fin q.size,
        (quantizationLetterLaw P q).wordMass (List.ofFn u) *
          H (List.ofFn u)) =
      ∑ u : Fin r → Fin q.size,
        (quantizationLetterLaw P q).wordMass (List.ofFn u) *
          relativeWindowExpectation P q r F u := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [hH_word]
  have haverage :
      Tendsto
        (fun N : ℕ =>
          (∑ i ∈ Finset.range N,
            relativeWindowExpectation P q r F
              (fun j : Fin r => y (i + j.val))) / (N : ℝ))
        atTop
        (𝓝 (∑ u : Fin r → Fin q.size,
          (quantizationLetterLaw P q).wordMass (List.ofFn u) *
            relativeWindowExpectation P q r F u)) := by
    simpa only [hseq, hlim] using hy.windowAverage_tendsto r H
  rw [relativeExpectedWordSum_eq_integral P q r F hF] at haverage
  exact haverage

end Agafonov.Kamae1973
