/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Bypass

/-!
# Edge costs, segment sums and integrability of passage times

`hCost ω y` and `vCost ω y` are the cheapest of the four walks of `Shape/Bypass` from `y` to
`y + (1, 0)` and to `y + (0, 1)`. They bound the passage times between neighbours, depend only on
the weights in the strip `rowStrip y.2`, and under A1 have finite second moments.

Summing them along horizontal and vertical segments bounds passage times along the segments
(`passageTime_le_hSum` and its variants). Hence `E T(0, z) ≤ |z₁| E hCost + |z₂| E vCost`, and every
passage time is integrable (`integrable_passageTime`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

/-! ### Edge costs -/

/-- The cheapest of four edge-disjoint walks from `y` to `y + (1, 0)`. -/
def hCost (ω : Config) (y : ℤ × ℤ) : ℝ≥0 := minCost4 hBypass (shift y ω)

/-- The cheapest of four edge-disjoint walks from `y` to `y + (0, 1)`. -/
def vCost (ω : Config) (y : ℤ × ℤ) : ℝ≥0 := minCost4 vBypass (shift y ω)

theorem hCost_shift (a : ℤ × ℤ) (ω : Config) (y : ℤ × ℤ) :
    hCost (shift a ω) y = hCost ω (a + y) := by
  rw [hCost, hCost, shift_shift]

theorem vCost_shift (a : ℤ × ℤ) (ω : Config) (y : ℤ × ℤ) :
    vCost (shift a ω) y = vCost ω (a + y) := by
  rw [vCost, vCost, shift_shift]

theorem passageTime_le_hCost (ω : Config) (y : ℤ × ℤ) :
    passageTime ω y (y + (1, 0)) ≤ hCost ω y := by
  have h := passageTime_le_minCost4 hBypass (shift y ω)
  rwa [passageTime_shift, zero_add, add_comm] at h

theorem passageTime_le_vCost (ω : Config) (y : ℤ × ℤ) :
    passageTime ω y (y + (0, 1)) ≤ vCost ω y := by
  have h := passageTime_le_minCost4 vBypass (shift y ω)
  rwa [passageTime_shift, zero_add, add_comm] at h

theorem measurable_hCost (y : ℤ × ℤ) : Measurable fun ω ↦ hCost ω y :=
  (measurable_minCost4 _).comp (shift y).measurable

theorem measurable_vCost (y : ℤ × ℤ) : Measurable fun ω ↦ vCost ω y :=
  (measurable_minCost4 _).comp (shift y).measurable

theorem dependsOn_hCost (y : ℤ × ℤ) : DependsOn (fun ω ↦ hCost ω y) (rowStrip y.2) := by
  refine (DependsOn.comp_shift (dependsOn_minCost4 hBypass) y).mono ?_
  refine (Set.image_mono (Set.iUnion_subset walkEdgeSet_hBypass_subset)).trans ?_
  simpa using image_edgeShift_rowStrip_subset 0 y

theorem dependsOn_vCost (y : ℤ × ℤ) : DependsOn (fun ω ↦ vCost ω y) (rowStrip y.2) := by
  refine (DependsOn.comp_shift (dependsOn_minCost4 vBypass) y).mono ?_
  refine (Set.image_mono (Set.iUnion_subset walkEdgeSet_vBypass_subset)).trans ?_
  simpa using image_edgeShift_rowStrip_subset 0 y

/-! ### Segment sums -/

/-- The costs along the horizontal segment from `y` to `y + (n, 0)`. -/
def hSum (ω : Config) (y : ℤ × ℤ) (n : ℕ) : ℝ≥0 :=
  ∑ k ∈ Finset.range n, hCost ω (y + ((k : ℤ), 0))

/-- The costs along the horizontal segment from `y - (n, 0)` to `y`. -/
def hSum' (ω : Config) (y : ℤ × ℤ) (n : ℕ) : ℝ≥0 :=
  ∑ k ∈ Finset.range n, hCost ω (y - ((k : ℤ) + 1, 0))

/-- The costs along the vertical segment from `y` to `y + (0, n)`. -/
def vSum (ω : Config) (y : ℤ × ℤ) (n : ℕ) : ℝ≥0 :=
  ∑ k ∈ Finset.range n, vCost ω (y + (0, (k : ℤ)))

/-- The costs along the vertical segment from `y - (0, n)` to `y`. -/
def vSum' (ω : Config) (y : ℤ × ℤ) (n : ℕ) : ℝ≥0 :=
  ∑ k ∈ Finset.range n, vCost ω (y - (0, (k : ℤ) + 1))

theorem hSum_shift (a : ℤ × ℤ) (ω : Config) (y : ℤ × ℤ) (n : ℕ) :
    hSum (shift a ω) y n = hSum ω (a + y) n := by
  simp only [hSum, hCost_shift, add_assoc]

theorem hSum'_shift (a : ℤ × ℤ) (ω : Config) (y : ℤ × ℤ) (n : ℕ) :
    hSum' (shift a ω) y n = hSum' ω (a + y) n := by
  simp only [hSum', hCost_shift, add_sub_assoc]

theorem vSum_shift (a : ℤ × ℤ) (ω : Config) (y : ℤ × ℤ) (n : ℕ) :
    vSum (shift a ω) y n = vSum ω (a + y) n := by
  simp only [vSum, vCost_shift, add_assoc]

theorem vSum'_shift (a : ℤ × ℤ) (ω : Config) (y : ℤ × ℤ) (n : ℕ) :
    vSum' (shift a ω) y n = vSum' ω (a + y) n := by
  simp only [vSum', vCost_shift, add_sub_assoc]

theorem passageTime_le_hSum (ω : Config) (y : ℤ × ℤ) (n : ℕ) :
    passageTime ω y (y + ((n : ℤ), 0)) ≤ hSum ω y n := by
  induction n with
  | zero =>
    rw [show y + (((0:ℕ):ℤ), (0:ℤ)) = y by ext <;> simp]
    simp [hSum, passageTime_self]
  | succ n ih =>
    have h1 := passageTime_triangle ω y (y + ((n : ℤ), 0)) (y + (((n + 1 : ℕ) : ℤ), 0))
    have h2 := passageTime_le_hCost ω (y + ((n : ℤ), 0))
    have he : y + ((n : ℤ), 0) + (1, 0) = y + (((n + 1 : ℕ) : ℤ), 0) := by
      ext <;> simp [add_assoc]
    rw [he] at h2
    rw [hSum, Finset.sum_range_succ]
    exact h1.trans (add_le_add ih h2)

theorem passageTime_le_hSum' (ω : Config) (y : ℤ × ℤ) (n : ℕ) :
    passageTime ω y (y - ((n : ℤ), 0)) ≤ hSum' ω y n := by
  induction n with
  | zero =>
    rw [show y - (((0:ℕ):ℤ), (0:ℤ)) = y by ext <;> simp]
    simp [hSum', passageTime_self]
  | succ n ih =>
    have h1 := passageTime_triangle ω y (y - ((n : ℤ), 0)) (y - (((n + 1 : ℕ) : ℤ), 0))
    have h2 := passageTime_le_hCost ω (y - ((n : ℤ) + 1, 0))
    have he : y - ((n : ℤ) + 1, 0) + (1, 0) = y - ((n : ℤ), 0) := by
      ext <;> simp; ring
    have he' : y - ((n : ℤ) + 1, 0) = y - (((n + 1 : ℕ) : ℤ), 0) := by
      ext <;> simp
    rw [he, passageTime_symm, he'] at h2
    rw [hSum', Finset.sum_range_succ]
    exact h1.trans (add_le_add ih h2)

theorem passageTime_le_vSum (ω : Config) (y : ℤ × ℤ) (n : ℕ) :
    passageTime ω y (y + (0, (n : ℤ))) ≤ vSum ω y n := by
  induction n with
  | zero =>
    rw [show y + ((0:ℤ), ((0:ℕ):ℤ)) = y by ext <;> simp]
    simp [vSum, passageTime_self]
  | succ n ih =>
    have h1 := passageTime_triangle ω y (y + (0, (n : ℤ))) (y + (0, ((n + 1 : ℕ) : ℤ)))
    have h2 := passageTime_le_vCost ω (y + (0, (n : ℤ)))
    have he : y + (0, (n : ℤ)) + (0, 1) = y + (0, ((n + 1 : ℕ) : ℤ)) := by
      ext <;> simp [add_assoc]
    rw [he] at h2
    rw [vSum, Finset.sum_range_succ]
    exact h1.trans (add_le_add ih h2)

theorem passageTime_le_vSum' (ω : Config) (y : ℤ × ℤ) (n : ℕ) :
    passageTime ω y (y - (0, (n : ℤ))) ≤ vSum' ω y n := by
  induction n with
  | zero =>
    rw [show y - ((0:ℤ), ((0:ℕ):ℤ)) = y by ext <;> simp]
    simp [vSum', passageTime_self]
  | succ n ih =>
    have h1 := passageTime_triangle ω y (y - (0, (n : ℤ))) (y - (0, ((n + 1 : ℕ) : ℤ)))
    have h2 := passageTime_le_vCost ω (y - (0, (n : ℤ) + 1))
    have he : y - (0, (n : ℤ) + 1) + (0, 1) = y - (0, (n : ℤ)) := by
      ext <;> simp; ring
    have he' : y - (0, (n : ℤ) + 1) = y - (0, ((n + 1 : ℕ) : ℤ)) := by
      ext <;> simp
    rw [he, passageTime_symm, he'] at h2
    rw [vSum', Finset.sum_range_succ]
    exact h1.trans (add_le_add ih h2)

/-- Horizontal displacement by an integer. -/
theorem passageTime_le_hSum_int (ω : Config) (y : ℤ × ℤ) (a : ℤ) :
    passageTime ω y (y + (a, 0)) ≤ if 0 ≤ a then hSum ω y a.toNat else hSum' ω y (-a).toNat := by
  split_ifs with ha
  · have := passageTime_le_hSum ω y a.toNat
    rwa [Int.toNat_of_nonneg ha] at this
  · have := passageTime_le_hSum' ω y (-a).toNat
    rwa [Int.toNat_of_nonneg (by omega), sub_eq_add_neg, Prod.neg_mk, neg_neg, neg_zero] at this

/-- Vertical displacement by an integer. -/
theorem passageTime_le_vSum_int (ω : Config) (y : ℤ × ℤ) (b : ℤ) :
    passageTime ω y (y + (0, b)) ≤ if 0 ≤ b then vSum ω y b.toNat else vSum' ω y (-b).toNat := by
  split_ifs with hb
  · have := passageTime_le_vSum ω y b.toNat
    rwa [Int.toNat_of_nonneg hb] at this
  · have := passageTime_le_vSum' ω y (-b).toNat
    rwa [Int.toNat_of_nonneg (by omega), sub_eq_add_neg, Prod.neg_mk, neg_neg, neg_zero] at this

/-! ### Moments -/

variable {P : Measure Config} {F : Measure ℝ≥0}

section Moments

variable [IsProbabilityMeasure P] [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
include hP

omit [IsProbabilityMeasure P] in
theorem lintegral_hCost (y : ℤ × ℤ) :
    ∫⁻ ω, (hCost ω y : ℝ≥0∞) ∂P = ∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P :=
  (measurePreserving_shift hP y).lintegral_comp
    (measurable_minCost4 hBypass).coe_nnreal_ennreal

omit [IsProbabilityMeasure P] in
theorem lintegral_vCost (y : ℤ × ℤ) :
    ∫⁻ ω, (vCost ω y : ℝ≥0∞) ∂P = ∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P :=
  (measurePreserving_shift hP y).lintegral_comp
    (measurable_minCost4 vBypass).coe_nnreal_ennreal

theorem lintegral_sq_hCost (y : ℤ × ℤ) :
    ∫⁻ ω, (hCost ω y : ℝ≥0∞) ^ 2 ∂P ≤ 9 ^ 6 * ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P := by
  exact ((measurePreserving_shift hP y).lintegral_comp
    ((measurable_minCost4 hBypass).coe_nnreal_ennreal.pow_const 2)).trans_le
    (lintegral_sq_minCost4_le hP hBypass (fun _ _ ↦ disjoint_hBypass) length_hBypass_le)

theorem lintegral_sq_vCost (y : ℤ × ℤ) :
    ∫⁻ ω, (vCost ω y : ℝ≥0∞) ^ 2 ∂P ≤ 9 ^ 6 * ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P := by
  exact ((measurePreserving_shift hP y).lintegral_comp
    ((measurable_minCost4 vBypass).coe_nnreal_ennreal.pow_const 2)).trans_le
    (lintegral_sq_minCost4_le hP vBypass (fun _ _ ↦ disjoint_vBypass) length_vBypass_le)

omit hP in
/-- On a probability space, a finite second moment gives a finite first moment. -/
theorem lintegral_lt_top_of_sq {f : Config → ℝ≥0∞}
    (h : ∫⁻ ω, f ω ^ 2 ∂P < ∞) : ∫⁻ ω, f ω ∂P < ∞ := by
  have hle : ∀ ω, f ω ≤ 1 + f ω ^ 2 := by
    intro ω
    rcases le_total (f ω) 1 with h1 | h1
    · exact h1.trans le_self_add
    · calc f ω = f ω * 1 := (mul_one _).symm
        _ ≤ f ω * f ω := by gcongr
        _ = f ω ^ 2 := (sq _).symm
        _ ≤ 1 + f ω ^ 2 := le_add_self
  calc ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, 1 + f ω ^ 2 ∂P := lintegral_mono hle
    _ = 1 + ∫⁻ ω, f ω ^ 2 ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h⟩

omit [IsProbabilityMeasure P] in
theorem lintegral_hSum (y : ℤ × ℤ) (n : ℕ) :
    ∫⁻ ω, (hSum ω y n : ℝ≥0∞) ∂P = n * ∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P := by
  simp only [hSum, ENNReal.ofNNReal_finsetSum]
  rw [lintegral_finsetSum _ fun k _ ↦ (measurable_hCost _).coe_nnreal_ennreal]
  simp [lintegral_hCost hP]

omit [IsProbabilityMeasure P] in
theorem lintegral_hSum' (y : ℤ × ℤ) (n : ℕ) :
    ∫⁻ ω, (hSum' ω y n : ℝ≥0∞) ∂P = n * ∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P := by
  simp only [hSum', ENNReal.ofNNReal_finsetSum]
  rw [lintegral_finsetSum _ fun k _ ↦ (measurable_hCost _).coe_nnreal_ennreal]
  simp [lintegral_hCost hP]

omit [IsProbabilityMeasure P] in
theorem lintegral_vSum (y : ℤ × ℤ) (n : ℕ) :
    ∫⁻ ω, (vSum ω y n : ℝ≥0∞) ∂P = n * ∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P := by
  simp only [vSum, ENNReal.ofNNReal_finsetSum]
  rw [lintegral_finsetSum _ fun k _ ↦ (measurable_vCost _).coe_nnreal_ennreal]
  simp [lintegral_vCost hP]

omit [IsProbabilityMeasure P] in
theorem lintegral_vSum' (y : ℤ × ℤ) (n : ℕ) :
    ∫⁻ ω, (vSum' ω y n : ℝ≥0∞) ∂P = n * ∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P := by
  simp only [vSum', ENNReal.ofNNReal_finsetSum]
  rw [lintegral_finsetSum _ fun k _ ↦ (measurable_vCost _).coe_nnreal_ennreal]
  simp [lintegral_vCost hP]

omit [IsProbabilityMeasure P] in
/-- `E T(0, z) ≤ |z₁| E hCost + |z₂| E vCost`. -/
theorem lintegral_passageTime_le (z : ℤ × ℤ) :
    ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ∂P ≤
      z.1.natAbs * ∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P +
        z.2.natAbs * ∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P := by
  set H : Config → ℝ≥0 := fun ω ↦
    if 0 ≤ z.1 then hSum ω 0 z.1.toNat else hSum' ω 0 (-z.1).toNat with hH
  set V : Config → ℝ≥0 := fun ω ↦
    if 0 ≤ z.2 then vSum ω (z.1, 0) z.2.toNat else vSum' ω (z.1, 0) (-z.2).toNat with hV
  have hpt : ∀ ω, passageTime ω 0 z ≤ H ω + V ω := by
    intro ω
    have h1 := passageTime_le_hSum_int ω 0 z.1
    have h2 := passageTime_le_vSum_int ω (z.1, 0) z.2
    rw [zero_add] at h1
    have hz : ((z.1, 0) : ℤ × ℤ) + (0, z.2) = z := by ext <;> simp
    rw [hz] at h2
    exact (passageTime_triangle ω 0 (z.1, 0) z).trans (add_le_add h1 h2)
  have hHm : Measurable fun ω ↦ (H ω : ℝ≥0∞) := by
    refine Measurable.coe_nnreal_ennreal ?_
    simp only [hH, hSum, hSum']
    split_ifs <;> exact Finset.measurable_sum _ fun k _ ↦ measurable_hCost _
  have hHi : ∫⁻ ω, (H ω : ℝ≥0∞) ∂P = z.1.natAbs * ∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P := by
    simp only [hH]
    split_ifs with h
    · rw [lintegral_hSum hP]
      congr 2
      omega
    · rw [lintegral_hSum' hP]
      congr 2
      omega
  have hVi : ∫⁻ ω, (V ω : ℝ≥0∞) ∂P = z.2.natAbs * ∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P := by
    simp only [hV]
    split_ifs with h
    · rw [lintegral_vSum hP]
      congr 2
      omega
    · rw [lintegral_vSum' hP]
      congr 2
      omega
  calc ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ∂P ≤ ∫⁻ ω, (H ω : ℝ≥0∞) + V ω ∂P :=
        lintegral_mono fun ω ↦ by
          rw [← ENNReal.coe_add]
          exact ENNReal.coe_le_coe.2 (hpt ω)
    _ = _ := by rw [lintegral_add_left hHm, hHi, hVi]

omit [IsProbabilityMeasure F] in
theorem lintegral_minCost4_hBypass_lt_top (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P < ∞ := by
  refine lintegral_lt_top_of_sq
    ((lintegral_sq_minCost4_le hP hBypass (fun _ _ ↦ disjoint_hBypass)
      length_hBypass_le).trans_lt ?_)
  exact ENNReal.mul_lt_top (by norm_num) hA

omit [IsProbabilityMeasure F] in
theorem lintegral_minCost4_vBypass_lt_top (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P < ∞ := by
  refine lintegral_lt_top_of_sq
    ((lintegral_sq_minCost4_le hP vBypass (fun _ _ ↦ disjoint_vBypass)
      length_vBypass_le).trans_lt ?_)
  exact ENNReal.mul_lt_top (by norm_num) hA

/-- **Integrability of passage times** under the second moment condition of A1. -/
theorem integrable_passageTime (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (u v : ℤ × ℤ) :
    Integrable (fun ω ↦ (passageTime ω u v : ℝ)) P := by
  have h0 : Integrable (fun ω ↦ (passageTime ω 0 (v - u) : ℝ)) P := by
    refine ⟨(measurable_passageTime_real _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofNNReal]
    refine (lintegral_passageTime_le hP (v - u)).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top (by simp) (lintegral_minCost4_hBypass_lt_top hP hA)
    · exact ENNReal.mul_lt_top (by simp) (lintegral_minCost4_vBypass_lt_top hP hA)
  have h := (measurePreserving_shift hP u).integrable_comp_of_integrable h0
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_apply, passageTime_shift, zero_add, sub_add_cancel]

end Moments

end AhlbergHoffman.Shape
