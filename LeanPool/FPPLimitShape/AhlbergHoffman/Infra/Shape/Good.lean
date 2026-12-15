/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Norm

/-!
# Good rows and columns

A configuration is *row-good* at rate `κ` (`RowGood κ`) if the edge costs along the horizontal
line through the origin sum to at most `κ n` over every segment of `n` edges starting at the origin,
in both directions; *column-good* (`ColGood κ`) is the vertical analogue. By Birkhoff's ergodic
theorem along the lattice shifts, `P(RowGood κ) → 1` and `P(ColGood κ) → 1` as `κ → ∞`.

From a row-good vertex `w`, `T(w, w + (a, 0)) ≤ κ |a|`; from a column-good vertex `y`,
`T(y, y + (0, b)) ≤ κ |b|`.

The *local cost* `localCost κ ω` sums the vertical edge costs (plus `κ`) from the origin up to the
first row-good vertex above it. Row-goodness on rows four apart is independent, so the height of
that vertex has a geometric tail; together with the second moment of the edge costs this gives
`E (localCost κ)² < ∞` as soon as `P(RowGood κ)ᶜ ≤ 2⁻¹²` (`lintegral_sq_localCost_lt_top`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

/-! ### Row-good and column-good configurations -/

/-- The horizontal edge costs from the origin grow at most at rate `κ`, in both directions. -/
def RowGood (κ : ℝ≥0) : Set Config :=
  {ω | ∀ n : ℕ, hSum ω 0 n ≤ κ * n ∧ hSum' ω 0 n ≤ κ * n}

/-- The vertical edge costs from the origin grow at most at rate `κ`, in both directions. -/
def ColGood (κ : ℝ≥0) : Set Config :=
  {ω | ∀ n : ℕ, vSum ω 0 n ≤ κ * n ∧ vSum' ω 0 n ≤ κ * n}

theorem measurable_hSum (y : ℤ × ℤ) (n : ℕ) : Measurable fun ω ↦ hSum ω y n :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_hCost _

theorem measurable_hSum' (y : ℤ × ℤ) (n : ℕ) : Measurable fun ω ↦ hSum' ω y n :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_hCost _

theorem measurable_vSum (y : ℤ × ℤ) (n : ℕ) : Measurable fun ω ↦ vSum ω y n :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_vCost _

theorem measurable_vSum' (y : ℤ × ℤ) (n : ℕ) : Measurable fun ω ↦ vSum' ω y n :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_vCost _

theorem measurableSet_rowGood (κ : ℝ≥0) : MeasurableSet (RowGood κ) := by
  have : RowGood κ = ⋂ n : ℕ, ({ω | hSum ω 0 n ≤ κ * n} ∩ {ω | hSum' ω 0 n ≤ κ * n}) := by
    ext ω
    simp only [RowGood, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [this]
  exact MeasurableSet.iInter fun n ↦ (measurableSet_le (measurable_hSum 0 n) measurable_const).inter
    (measurableSet_le (measurable_hSum' 0 n) measurable_const)

theorem measurableSet_colGood (κ : ℝ≥0) : MeasurableSet (ColGood κ) := by
  have : ColGood κ = ⋂ n : ℕ, ({ω | vSum ω 0 n ≤ κ * n} ∩ {ω | vSum' ω 0 n ≤ κ * n}) := by
    ext ω
    simp only [ColGood, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [this]
  exact MeasurableSet.iInter fun n ↦ (measurableSet_le (measurable_vSum 0 n) measurable_const).inter
    (measurableSet_le (measurable_vSum' 0 n) measurable_const)

theorem rowGood_mono {κ κ' : ℝ≥0} (h : κ ≤ κ') : RowGood κ ⊆ RowGood κ' := fun _ hω n ↦
  ⟨(hω n).1.trans (by gcongr), (hω n).2.trans (by gcongr)⟩

theorem colGood_mono {κ κ' : ℝ≥0} (h : κ ≤ κ') : ColGood κ ⊆ ColGood κ' := fun _ hω n ↦
  ⟨(hω n).1.trans (by gcongr), (hω n).2.trans (by gcongr)⟩

/-- Row-goodness only depends on the weights in the strip of rows `-1, …, 2`. -/
theorem dependsOn_rowGood (κ : ℝ≥0) : DependsOn (· ∈ RowGood κ) (rowStrip 0) := by
  intro ω ω' h
  have hc : ∀ y : ℤ × ℤ, y.2 = 0 → hCost ω y = hCost ω' y := fun y hy ↦
    dependsOn_hCost y fun e he ↦ h e (by rwa [hy] at he)
  have h1 : ∀ n, hSum ω 0 n = hSum ω' 0 n := fun n ↦
    Finset.sum_congr rfl fun k _ ↦ hc _ (by simp)
  have h2 : ∀ n, hSum' ω 0 n = hSum' ω' 0 n := fun n ↦
    Finset.sum_congr rfl fun k _ ↦ hc _ (by simp)
  simp only [RowGood, Set.mem_ofPred_eq, h1, h2]

theorem shift_mem_rowGood_iff (κ : ℝ≥0) (y : ℤ × ℤ) (ω : Config) :
    shift y ω ∈ RowGood κ ↔ ∀ n : ℕ, hSum ω y n ≤ κ * n ∧ hSum' ω y n ≤ κ * n := by
  simp only [RowGood, Set.mem_ofPred_eq, hSum_shift, hSum'_shift, add_zero]

theorem shift_mem_colGood_iff (κ : ℝ≥0) (y : ℤ × ℤ) (ω : Config) :
    shift y ω ∈ ColGood κ ↔ ∀ n : ℕ, vSum ω y n ≤ κ * n ∧ vSum' ω y n ≤ κ * n := by
  simp only [ColGood, Set.mem_ofPred_eq, vSum_shift, vSum'_shift, add_zero]

/-- From a row-good vertex, horizontal passage times grow at most at rate `κ`. -/
theorem passageTime_le_of_rowGood {κ : ℝ≥0} {w : ℤ × ℤ} {ω : Config}
    (hw : shift w ω ∈ RowGood κ) (a : ℤ) :
    (passageTime ω w (w + (a, 0)) : ℝ) ≤ κ * |(a : ℝ)| := by
  rw [shift_mem_rowGood_iff] at hw
  have h := passageTime_le_hSum_int ω w a
  split_ifs at h with ha
  · have := (hw a.toNat).1
    have h' : (passageTime ω w (w + (a, 0)) : ℝ) ≤ κ * a.toNat := by exact_mod_cast h.trans this
    have he : ((a.toNat : ℕ) : ℝ) = |(a : ℝ)| := by
      rw [abs_of_nonneg (by exact_mod_cast ha)]
      exact_mod_cast Int.toNat_of_nonneg ha
    rwa [he] at h'
  · have := (hw (-a).toNat).2
    have h' : (passageTime ω w (w + (a, 0)) : ℝ) ≤ κ * (-a).toNat := by
      exact_mod_cast h.trans this
    have he : (((-a).toNat : ℕ) : ℝ) = |(a : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast (not_le.1 ha))]
      have := Int.toNat_of_nonneg (show 0 ≤ -a by omega)
      have : (((-a).toNat : ℤ) : ℝ) = ((-a : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this
      exact_mod_cast this
    rwa [he] at h'

/-- From a column-good vertex, vertical passage times grow at most at rate `κ`. -/
theorem passageTime_le_of_colGood {κ : ℝ≥0} {y : ℤ × ℤ} {ω : Config}
    (hy : shift y ω ∈ ColGood κ) (b : ℤ) :
    (passageTime ω y (y + (0, b)) : ℝ) ≤ κ * |(b : ℝ)| := by
  rw [shift_mem_colGood_iff] at hy
  have h := passageTime_le_vSum_int ω y b
  split_ifs at h with hb
  · have := (hy b.toNat).1
    have h' : (passageTime ω y (y + (0, b)) : ℝ) ≤ κ * b.toNat := by exact_mod_cast h.trans this
    have he : ((b.toNat : ℕ) : ℝ) = |(b : ℝ)| := by
      rw [abs_of_nonneg (by exact_mod_cast hb)]
      exact_mod_cast Int.toNat_of_nonneg hb
    rwa [he] at h'
  · have := (hy (-b).toNat).2
    have h' : (passageTime ω y (y + (0, b)) : ℝ) ≤ κ * (-b).toNat := by
      exact_mod_cast h.trans this
    have he : (((-b).toNat : ℕ) : ℝ) = |(b : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast (not_le.1 hb))]
      have := Int.toNat_of_nonneg (show 0 ≤ -b by omega)
      have : (((-b).toNat : ℤ) : ℝ) = ((-b : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this
      exact_mod_cast this
    rwa [he] at h'

/-! ### Good configurations are likely -/

/-- A sequence whose averages converge grows at most linearly. -/
theorem exists_le_mul_of_tendsto {u : ℕ → ℝ} (hu0 : u 0 = 0) {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * u n) atTop (𝓝 L)) : ∃ C : ℝ, ∀ n : ℕ, u n ≤ C * n := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨C, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hu0]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := hC ⟨n, rfl⟩
    rw [inv_mul_le_iff₀ hn', mul_comm] at this
    exact this

theorem iterate_shift_eq (v : ℤ × ℤ) (k : ℕ) (ω : Config) :
    (⇑(shift v))^[k] ω = shift (k • v) ω := by
  rw [iterate_shift_apply, shift_apply]

variable {P : Measure Config} {F : Measure ℝ≥0}

section Likely

variable [IsProbabilityMeasure P] [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
  (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
include hP hA

theorem integrable_hCost (y : ℤ × ℤ) : Integrable (fun ω ↦ (hCost ω y : ℝ)) P := by
  refine ⟨(measurable_hCost y).coe_nnreal_real.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofNNReal, lintegral_hCost hP]
  exact lintegral_minCost4_hBypass_lt_top hP hA

theorem integrable_vCost (y : ℤ × ℤ) : Integrable (fun ω ↦ (vCost ω y : ℝ)) P := by
  refine ⟨(measurable_vCost y).coe_nnreal_real.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofNNReal, lintegral_vCost hP]
  exact lintegral_minCost4_vBypass_lt_top hP hA

omit hA in
/-- Birkhoff's theorem along a lattice direction: the sums of the shifted values of an integrable
function grow at most linearly, almost surely. -/
theorem ae_exists_sum_shift_le {v : ℤ × ℤ} (hv : v ≠ 0) {f : Config → ℝ}
    (hf : Integrable f P) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, f (shift (k • v) ω) ≤ C * n := by
  have herg : Ergodic (⇑(shift v)) P := Bridge.ergodic_edgeShift hv hP
  filter_upwards [ae_tendsto_birkhoffAverage_integral_of_ergodic herg hf] with ω hω
  obtain ⟨C, hC⟩ := exists_le_mul_of_tendsto (u := fun n ↦ birkhoffSum (⇑(shift v)) f n ω)
    (birkhoffSum_zero_apply _ _ _) hω
  refine ⟨C, fun n ↦ ?_⟩
  have := hC n
  simpa only [birkhoffSum, iterate_shift_eq] using this

theorem ae_mem_iUnion_rowGood : ∀ᵐ ω ∂P, ω ∈ ⋃ κ : ℕ, RowGood κ := by
  have h1 := ae_exists_sum_shift_le hP (v := (1, 0)) (by decide) (integrable_hCost hP hA 0)
  have h2 := ae_exists_sum_shift_le hP (v := (-1, 0)) (by decide)
    (integrable_hCost hP hA (-1, 0))
  filter_upwards [h1, h2] with ω ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  refine Set.mem_iUnion.2 ⟨⌈max C₁ C₂⌉₊, fun n ↦ ⟨?_, ?_⟩⟩
  · have h := hC₁ n
    simp only [hCost_shift] at h
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
    have he : hSum ω 0 n = ∑ k ∈ Finset.range n, hCost ω (k • ((1 : ℤ), (0 : ℤ)) + 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
      ext <;> simp
    rw [he, NNReal.coe_sum]
    refine h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (Nat.le_ceil _))
      (Nat.cast_nonneg _))
  · have h := hC₂ n
    simp only [hCost_shift] at h
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
    have he : hSum' ω 0 n =
        ∑ k ∈ Finset.range n, hCost ω (k • ((-1 : ℤ), (0 : ℤ)) + (-1, 0)) := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
      ext <;> simp; ring
    rw [he, NNReal.coe_sum]
    refine h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (Nat.le_ceil _))
      (Nat.cast_nonneg _))

theorem ae_mem_iUnion_colGood : ∀ᵐ ω ∂P, ω ∈ ⋃ κ : ℕ, ColGood κ := by
  have h1 := ae_exists_sum_shift_le hP (v := (0, 1)) (by decide) (integrable_vCost hP hA 0)
  have h2 := ae_exists_sum_shift_le hP (v := (0, -1)) (by decide)
    (integrable_vCost hP hA (0, -1))
  filter_upwards [h1, h2] with ω ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  refine Set.mem_iUnion.2 ⟨⌈max C₁ C₂⌉₊, fun n ↦ ⟨?_, ?_⟩⟩
  · have h := hC₁ n
    simp only [vCost_shift] at h
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
    have he : vSum ω 0 n = ∑ k ∈ Finset.range n, vCost ω (k • ((0 : ℤ), (1 : ℤ)) + 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
      ext <;> simp
    rw [he, NNReal.coe_sum]
    refine h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (Nat.le_ceil _))
      (Nat.cast_nonneg _))
  · have h := hC₂ n
    simp only [vCost_shift] at h
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
    have he : vSum' ω 0 n =
        ∑ k ∈ Finset.range n, vCost ω (k • ((0 : ℤ), (-1 : ℤ)) + (0, -1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
      ext <;> simp; ring
    rw [he, NNReal.coe_sum]
    refine h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (Nat.le_ceil _))
      (Nat.cast_nonneg _))

theorem tendsto_measure_rowGood : Tendsto (fun κ : ℕ ↦ P (RowGood κ)) atTop (𝓝 1) := by
  have hmono : Monotone fun κ : ℕ ↦ RowGood (κ : ℝ≥0) := fun _ _ h ↦
    rowGood_mono (by exact_mod_cast h)
  have h := tendsto_measure_iUnion_atTop (μ := P) hmono
  have hU : P (⋃ κ : ℕ, RowGood (κ : ℝ≥0)) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun κ ↦ measurableSet_rowGood _)]
    exact ae_iff.1 (ae_mem_iUnion_rowGood hP hA)
  rwa [hU] at h

theorem tendsto_measure_colGood : Tendsto (fun κ : ℕ ↦ P (ColGood κ)) atTop (𝓝 1) := by
  have hmono : Monotone fun κ : ℕ ↦ ColGood (κ : ℝ≥0) := fun _ _ h ↦
    colGood_mono (by exact_mod_cast h)
  have h := tendsto_measure_iUnion_atTop (μ := P) hmono
  have hU : P (⋃ κ : ℕ, ColGood (κ : ℝ≥0)) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun κ ↦ measurableSet_colGood _)]
    exact ae_iff.1 (ae_mem_iUnion_colGood hP hA)
  rwa [hU] at h

/-- A rate `κ ≥ 1` at which row-goodness fails with probability at most `2⁻¹²` and
column-goodness has positive probability. -/
theorem exists_rate :
    ∃ κ : ℕ, 1 ≤ κ ∧ 2 ^ 12 * P (RowGood κ)ᶜ ≤ 1 ∧ 0 < P (ColGood κ) := by
  have hr := tendsto_measure_rowGood hP hA
  have hc := tendsto_measure_colGood hP hA
  have hr' : ∀ᶠ κ : ℕ in atTop, 1 - 2⁻¹ ^ 12 < P (RowGood κ) :=
    hr.eventually (lt_mem_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)))
  have hc' : ∀ᶠ κ : ℕ in atTop, 0 < P (ColGood κ) := hc.eventually (lt_mem_nhds one_pos)
  obtain ⟨κ, hκ⟩ := (hr'.and (hc'.and (eventually_ge_atTop 1))).exists
  refine ⟨κ, hκ.2.2, ?_, hκ.2.1⟩
  rw [prob_compl_eq_one_sub (measurableSet_rowGood _)]
  have h1 : 1 - P (RowGood κ) ≤ 2⁻¹ ^ 12 := by
    rw [tsub_le_iff_right, add_comm, ← tsub_le_iff_right]
    exact hκ.1.le
  calc (2 : ℝ≥0∞) ^ 12 * (1 - P (RowGood κ)) ≤ 2 ^ 12 * 2⁻¹ ^ 12 := by gcongr
    _ = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

end Likely

end AhlbergHoffman.Shape
