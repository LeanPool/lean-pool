/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.AveragedLaw

/-! # Tightness of the finite-potential laws

Each increment is dominated by a passage time with the unchanged environment law; no edge mean
is required.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

theorem averagedLaw_eq_one_of_forall (h : Plane →L[ℝ] ℝ)
    (P : Measure Config) [IsProbabilityMeasure P] (n : ℕ)
    {A : Set State} (hA : MeasurableSet A)
    (ha : ∀ z ∈ vertexBox n, ∀ ω, finiteState h n z ω ∈ A) :
    averagedLaw h P n A = 1 := by
  rw [averagedLaw_apply h P n hA]
  have heq : ∀ z ∈ vertexBox n, P ((finiteState h n z) ⁻¹' A) = 1 := by
    intro z hz
    have he : (finiteState h n z) ⁻¹' A = univ := by
      ext ω
      simp only [mem_preimage, mem_univ, iff_true]
      exact ha z hz ω
    rw [he, measure_univ]
  simp_rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast card_vertexBox_ne_zero n)
    (ENNReal.natCast_ne_top _)

/-- The edge weight or passage time bounding the corresponding state coordinate. -/
def coordinateBound : Index → Config → ℝ
  | .inl e => fun ω => ω e
  | .inr (x, y) => fun ω => passageTime ω x y

theorem measurable_coordinateBound (i : Index) : Measurable (coordinateBound i) := by
  rcases i with e | ⟨x, y⟩
  · exact (measurable_pi_apply e).coe_nnreal_real
  · exact Shape.measurable_passageTime_real x y

theorem abs_finiteState_le (h : Plane →L[ℝ] ℝ) (n : ℕ)
    (z : ℤ × ℤ) (ω : Config) (i : Index) :
    |finiteState h n z ω i| ≤ coordinateBound i (Shape.shift z ω) := by
  rcases i with e | ⟨x, y⟩
  · exact (abs_of_nonneg (NNReal.coe_nonneg _)).le
  · change |boxPotential h _ ω (y + z) - boxPotential h _ ω (x + z)| ≤ _
    change _ ≤ (passageTime (Shape.shift z ω) x y : ℝ)
    rw [Shape.passageTime_shift]
    exact abs_finitePotential_sub_le h _ _ ω _ _

theorem averagedLaw_coordinate_tail_le {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (h : Plane →L[ℝ] ℝ) (n : ℕ) (i : Index) (M : ℝ) :
    averagedLaw h P n ((fun ξ : State => ξ i) ⁻¹' (Icc (-M) M)ᶜ) ≤
      P {ω | M < coordinateBound i ω} := by
  rw [averagedLaw_apply h P n ((measurable_pi_apply i) measurableSet_Icc.compl)]
  have hle : ∀ z ∈ vertexBox n,
      P ((finiteState h n z) ⁻¹' ((fun ξ : State => ξ i) ⁻¹' (Icc (-M) M)ᶜ)) ≤
        P {ω | M < coordinateBound i ω} := by
    intro z _
    calc
      _ ≤ P ((Shape.shift z) ⁻¹' {ω | M < coordinateBound i ω}) := by
        apply measure_mono
        intro ω hω
        have hb := abs_finiteState_le h n z ω i
        simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hω
        change M < coordinateBound i (Shape.shift z ω)
        rw [abs_le] at hb
        rcases hω with hω | hω <;> linarith only [hω, hb.1, hb.2]
      _ = _ := (Shape.measurePreserving_shift hPF z).measure_preimage
        (measurableSet_lt measurable_const (measurable_coordinateBound i)).nullMeasurableSet
  calc
    _ ≤ ((vertexBox n).card : ℝ≥0∞)⁻¹ *
        ∑ _z ∈ vertexBox n, P {ω | M < coordinateBound i ω} :=
      mul_le_mul' le_rfl (Finset.sum_le_sum hle)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast card_vertexBox_ne_zero n)
          (ENNReal.natCast_ne_top _), one_mul]

theorem exists_coordinate_tail_le {P : Measure Config} [IsProbabilityMeasure P]
    (i : Index) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, P {ω | M < coordinateBound i ω} ≤ ε := by
  have hanti : Antitone fun n : ℕ => {ω | (n : ℝ) < coordinateBound i ω} :=
    fun a b hab ω hω => show (a : ℝ) < coordinateBound i ω from
      lt_of_le_of_lt (by exact_mod_cast hab) hω
  have hinter : (⋂ n : ℕ, {ω | (n : ℝ) < coordinateBound i ω}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge (coordinateBound i ω)
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (measurableSet_lt measurable_const (measurable_coordinateBound i)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, hn⟩

theorem exists_tendsto_averagedProbability {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (h : Plane →L[ℝ] ℝ) :
    ∃ (ν : ProbabilityMeasure State) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => averagedProbability h P (φ k)) atTop (𝓝 ν) := by
  apply WeakLimit.exists_subseq_tendsto_pi
  intro i ε hε
  obtain ⟨M, hM⟩ := exists_coordinate_tail_le (P := P) i hε
  exact ⟨Icc (-M) M, isCompact_Icc,
    fun n => (averagedLaw_coordinate_tail_le hPF h n i M).trans hM⟩

end AhlbergHoffman.Strict.Calibration
