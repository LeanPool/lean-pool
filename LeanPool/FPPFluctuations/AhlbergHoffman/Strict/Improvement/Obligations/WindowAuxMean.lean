/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowAuxMeanAux

/-!
# The auxiliary sum of has mean `O(β)`

Source: Part V, Section 4.3 ("Its expectation is `O(β)`, regardless of how many microscopic
occurrences lie in the windows") and Part V, Section 4.3
("All covering periods and anchor pairs here belong to a finite list fixed before the occurrences
are selected"). With `A` the auxiliary sum
of `windowQuantities_le_aux`: for at most `m` copies with windows of nominal length at most `L`
whose nominal points are within `ρ` of
a point `o` (`(A,B)` sup norm; each window nonempty, `lo c ≤ hi c`, otherwise the index range `[⌊lo
c⌋, ⌊hi c⌋]` of `A` can contain
levels far from `o`), `∫⁻ A ≤ ofReal (C β)` with `C` depending on `m, L, ρ` only, uniform over the
initial neighborhoods and `s`.
Each of the at most `m (L + 2)` terms `|C_{c,i}|` has mean at most `C₁ β` (`periodSlope_mean`), each
defect `D_{c,i}` has mean at most `β - 1`
(`coveringDefect_mean`, with the covering window `[i, i + 1]`), and each discrepancy has mean at
most `C₂ β` with
separation at most `2ρ + 2` between the marked cuts (`markedGauge_increment`).
Used by `costBounds`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The auxiliary sum bounding the corrected costs and switch gauges has mean `O(β)` (Part V,
Section 4.3). Uniform over the initial
direction neighborhoods (Part V, Section 3.2 and Lemma 4.2). -/
theorem windowAux_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m : ℕ) (L ρ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (S : Finset (RoadCopy Λ)) (o :
    Plane)
      (lo hi : RoadCopy Λ → ℝ),
      S.card ≤ m →
      (∀ c ∈ S, lo c ≤ hi c ∧ hi c - lo c ≤ L ∧
        ∀ t ∈ Icc (lo c) (hi c), ‖abCoord g (copyNominal g n c t - o)‖ ≤ ρ) →
      letI := worldMeasurableSpace π.U Λ
      let A : World π.U Λ → ℝ≥0∞ := fun x =>
        2 * ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
            (ENNReal.ofReal |periodSlope π c x i| +
              ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i)
                (copyCut π c x (i + 1)))) +
          ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, ∑ c' ∈ S, ∑ i' ∈ Finset.Icc ⌊lo c'⌋ ⌊hi c'⌋,
            ENNReal.ofReal |markedGauge π c' x i' - markedGauge π c x i -
              ((occurrencePotential f.h n x.1 (copyWalk π c' x) (copyCut π c' x i')).toReal -
                (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal)|
      ∫⁻ x, A x ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (C * π.value) := by
  classical
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hslope⟩ := periodSlope_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, hincrement⟩ := markedGauge_increment P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun m L ρ => ?_⟩
  obtain ⟨C₂, hC₂, hincrement⟩ := hincrement (2 * ρ + 2)
  let K : ℝ := (m : ℝ) * (|L| + 2)
  have hK : 0 ≤ K := by positivity
  let C : ℝ := 2 * (K * (C₁ + 1)) + K * (K * C₂) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun g hg => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hslope g (hg.mono (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hincrement g (hg.mono (min_le_right _ _))
  refine ⟨max N₁ N₂, fun n hn π Λ S o lo hi hS hw => ?_⟩
  let := worldMeasurableSpace π.U Λ
  have hβ : 0 ≤ π.value := by
    have ha := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    have hm := ha.trans (le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB))
    change 0 ≤ 1 + max (periodMean f.h π.roadA) (periodMean f.h π.roadB)
    linarith only [hm]
  have hlen : ∀ c ∈ S, lo c ≤ hi c ∧ hi c - lo c ≤ L :=
    fun c hc => ⟨(hw c hc).1, (hw c hc).2.1⟩
  have hnear (c : RoadCopy Λ) (hc : c ∈ S) (i : ℤ)
      (hi' : i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋) :
      ‖abCoord g (copyNominal g n c i - o)‖ ≤ ρ + 1 :=
    WindowAuxMeanAux.nominal_near c o (lo c) (hi c) ρ (hw c hc).1 (hw c hc).2.2 i hi'
  have hsep (c : RoadCopy Λ) (hc : c ∈ S) (i : ℤ)
      (hi' : i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋) (d : RoadCopy Λ) (hd : d ∈ S) (j : ℤ)
      (hj : j ∈ Finset.Icc ⌊lo d⌋ ⌊hi d⌋) :
      ‖abCoord g (copyNominal g n d j - copyNominal g n c i)‖ ≤ 2 * ρ + 2 := by
    have he : copyNominal g n d j - copyNominal g n c i =
        (copyNominal g n d j - o) - (copyNominal g n c i - o) := by abel
    rw [he, WallStripAux.abCoord_sub]
    exact (norm_sub_le _ _).trans (by linarith only [hnear c hc i hi', hnear d hd j hj])
  have ht (c : RoadCopy Λ) (i : ℤ) :
      ∫⁻ x, WindowAuxMeanAux.term π c i x ∂(worldLaw P π.U Λ) ≤
        ENNReal.ofReal ((C₁ + 1) * π.value) := by
    have hs := hN₁ n ((le_max_left _ _).trans hn) π c i
    have hd := PeriodSlopeMeanAux.defect_bound F hPF p hp hMoment hAtom hμ π c i
    have hd' : ∫⁻ x, ENNReal.ofReal (PeriodSlopeMeanAux.defect π c i x)
        ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (π.value - 1) :=
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hd
    unfold WindowAuxMeanAux.term
    rw [lintegral_add_left (by
      have hf := MarkedGaugeIncrementTransverseAux.measurable_copyForward (Λ := Λ) π
      have hg (k : ℤ) : Measurable (fun x : World π.U Λ => markedGauge π c x k) :=
        measurable_const.sub (copyMeasurable_centered π _ (hf c k 100))
      exact (continuous_abs.measurable.comp (((hf c i 1).sub (hg (i + 1))).add (hg
      i))).ennreal_ofReal)]
    calc _ ≤ ENNReal.ofReal (C₁ * π.value) + ENNReal.ofReal π.value :=
        add_le_add hs (hd'.trans (ENNReal.ofReal_le_ofReal (by linarith only)))
      _ = ENNReal.ofReal ((C₁ + 1) * π.value) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC₁.le hβ) hβ]
        congr 1
        ring
  have htsum := WindowAuxMeanAux.sum_bound π S lo hi m L (C₁ + 1) π.value
    (by linarith only [hC₁]) hβ hS hlen (WindowAuxMeanAux.term π)
    (WindowAuxMeanAux.measurable_term π) (fun c _ i _ => ht c i)
  have hdsum : ∫⁻ x, ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
      ∑ d ∈ S, ∑ j ∈ Finset.Icc ⌊lo d⌋ ⌊hi d⌋, WindowAuxMeanAux.discrepancy π c d i j x
      ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal ((K * (K * C₂)) * π.value) := by
    apply WindowAuxMeanAux.sum_bound π S lo hi m L (K * C₂) π.value
      (mul_nonneg hK hC₂.le) hβ hS hlen
    · intro c i
      exact Finset.measurable_sum _ fun d _ => Finset.measurable_sum _ fun j _ =>
        WindowAuxMeanAux.measurable_discrepancy π c d i j
    · intro c hc i hi'
      apply WindowAuxMeanAux.sum_bound π S lo hi m L C₂ π.value hC₂.le hβ hS hlen
      · intro d j
        exact WindowAuxMeanAux.measurable_discrepancy π c d i j
      · intro d hd j hj
        simp_rw [WindowAuxMeanAux.discrepancy_eq]
        exact hN₂ n ((le_max_right _ _).trans hn) π c d i j (hsep c hc i hi' d hd j hj)
  have htm : Measurable (fun x : World π.U Λ =>
      ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, WindowAuxMeanAux.term π c i x) :=
    Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun i _ =>
      WindowAuxMeanAux.measurable_term π c i
  have htm2 : Measurable (fun x : World π.U Λ =>
      2 * (∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, WindowAuxMeanAux.term π c i x)) :=
    measurable_const.mul htm
  dsimp only
  simp_rw [← WindowAuxMeanAux.discrepancy_eq, ← WindowAuxMeanAux.term_eq]
  change (∫⁻ x, 2 * (∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, WindowAuxMeanAux.term π c i x) +
      ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
        ∑ d ∈ S, ∑ j ∈ Finset.Icc ⌊lo d⌋ ⌊hi d⌋, WindowAuxMeanAux.discrepancy π c d i j x
      ∂(worldLaw P π.U Λ)) ≤ _
  rw [lintegral_add_left htm2,
    lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  calc _ ≤ 2 * ENNReal.ofReal ((K * (C₁ + 1)) * π.value) +
        ENNReal.ofReal ((K * (K * C₂)) * π.value) :=
      add_le_add (mul_le_mul_of_nonneg_left htsum (by norm_num)) hdsum
    _ = ENNReal.ofReal ((2 * (K * (C₁ + 1)) + K * (K * C₂)) * π.value) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (C * π.value) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only) hβ)

end AhlbergHoffman.Strict.Improvement
