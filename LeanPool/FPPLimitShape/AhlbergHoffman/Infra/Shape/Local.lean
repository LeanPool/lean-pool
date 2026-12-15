/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Good

/-!
# The local cost of reaching a good row

`localCost κ ω = ∑ᵢ (vCost ω (0, i) + κ) 1{no row-good vertex among (0, 0), …, (0, i)}` sums the
vertical edge costs, plus `κ` per edge, from the origin up to the first row-good vertex above it.
If it is finite there is such a vertex `(0, h)`, and `T(0, (0, h)) + κ h ≤ localCost κ ω`
(`exists_rowGood_of_localCost_lt_top`).

Row-goodness of the rows `0, 4, 8, …` is independent of the edge cost at height `i > 4 l`, so the
`i`-th term has second moment at most `C θ^{⌊i/4⌋}` with `θ = P(RowGood κ)ᶜ`. With
`(∑ aᵢ)² ≤ ∑ 4^{i+1} aᵢ²` this gives `E (localCost κ)² < ∞` when `2¹² θ ≤ 1`
(`lintegral_sq_localCost_lt_top`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

/-- None of the vertices `(0, 0), …, (0, i)` is row-good. -/
def NotRowGoodUpTo (κ : ℝ≥0) (i : ℕ) : Set Config :=
  {ω | ∀ j ≤ i, shift (0, (j : ℤ)) ω ∉ RowGood κ}

/-- The vertical edge costs, plus `κ` per edge, from the origin to the first row-good vertex
above it. -/
def localCost (κ : ℝ≥0) (ω : Config) : ℝ≥0∞ :=
  ∑' i : ℕ, ((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) * (NotRowGoodUpTo κ i).indicator 1 ω

theorem measurableSet_notRowGoodUpTo (κ : ℝ≥0) (i : ℕ) :
    MeasurableSet (NotRowGoodUpTo κ i) := by
  have : NotRowGoodUpTo κ i = ⋂ j : ℕ, ⋂ (_ : j ≤ i), shift (0, (j : ℤ)) ⁻¹' (RowGood κ)ᶜ := by
    ext ω
    simp [NotRowGoodUpTo]
  rw [this]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (shift _).measurable (measurableSet_rowGood κ).compl

theorem measurable_localCost (κ : ℝ≥0) : Measurable (localCost κ) :=
  Measurable.tsum fun i ↦ ((measurable_vCost _).coe_nnreal_ennreal.add_const _).mul
    (measurable_const.indicator (measurableSet_notRowGoodUpTo κ i))

/-- **The first row-good vertex above the origin.** -/
theorem exists_rowGood_of_localCost_lt_top {κ : ℝ≥0} (hκ : 0 < κ) {ω : Config}
    (h : localCost κ ω < ∞) :
    ∃ h : ℕ, shift (0, (h : ℤ)) ω ∈ RowGood κ ∧ (vSum ω 0 h : ℝ≥0∞) + κ * h ≤ localCost κ ω := by
  classical
  have hex : ∃ j : ℕ, shift (0, (j : ℤ)) ω ∈ RowGood κ := by
    by_contra hne
    push Not at hne
    have hge : ∑' _ : ℕ, (κ : ℝ≥0∞) ≤ localCost κ ω := by
      refine tsum_le_tsum fun i ↦ ?_
      have hi : ω ∈ NotRowGoodUpTo κ i := fun j _ ↦ hne j
      simp [hi]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (by exact_mod_cast hκ.ne')] at hge
    exact absurd (lt_of_le_of_lt hge h) (lt_irrefl _)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hterm : ∀ i ∈ Finset.range (Nat.find hex),
      ((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) * (NotRowGoodUpTo κ i).indicator 1 ω =
        (vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ := by
    intro i hi
    have hmem : ω ∈ NotRowGoodUpTo κ i := fun j hj ↦
      Nat.find_min hex (lt_of_le_of_lt hj (Finset.mem_range.1 hi))
    simp [hmem]
  calc (vSum ω 0 (Nat.find hex) : ℝ≥0∞) + κ * (Nat.find hex)
      = ∑ i ∈ Finset.range (Nat.find hex), ((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_comm (κ : ℝ≥0∞), vSum, ENNReal.ofNNReal_finsetSum]
        simp
    _ = ∑ i ∈ Finset.range (Nat.find hex),
          ((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) * (NotRowGoodUpTo κ i).indicator 1 ω :=
        (Finset.sum_congr rfl hterm).symm
    _ ≤ localCost κ ω := sum_le_tsum _

/-! ### Second moment -/

theorem add_sq_le_four_mul (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
  have h1 : x + y ≤ 2 * max x y := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h2 : max x y ^ 2 ≤ x ^ 2 + y ^ 2 := by
    rcases max_choice x y with h | h <;> rw [h]
    · exact le_self_add
    · exact le_add_self
  calc (x + y) ^ 2 ≤ (2 * max x y) ^ 2 := by gcongr
    _ = 4 * max x y ^ 2 := by rw [mul_pow]; norm_num
    _ ≤ 4 * (x ^ 2 + y ^ 2) := by gcongr

theorem sum_sq_le (n : ℕ) (a : ℕ → ℝ≥0∞) :
    (∑ i ∈ Finset.range n, a i) ^ 2 ≤ ∑ i ∈ Finset.range n, 4 ^ (i + 1) * a i ^ 2 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', add_comm, add_comm _ (4 ^ (0 + 1) * _)]
    calc (a 0 + ∑ i ∈ Finset.range n, a (i + 1)) ^ 2
        ≤ 4 * (a 0 ^ 2 + (∑ i ∈ Finset.range n, a (i + 1)) ^ 2) := add_sq_le_four_mul _ _
      _ ≤ 4 * (a 0 ^ 2 + ∑ i ∈ Finset.range n, 4 ^ (i + 1) * a (i + 1) ^ 2) := by
          gcongr
          exact ih fun i ↦ a (i + 1)
      _ = 4 ^ (0 + 1) * a 0 ^ 2 + ∑ i ∈ Finset.range n, 4 ^ (i + 1 + 1) * a (i + 1) ^ 2 := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring

theorem tsum_sq_le (a : ℕ → ℝ≥0∞) : (∑' i, a i) ^ 2 ≤ ∑' i, 4 ^ (i + 1) * a i ^ 2 := by
  have ht : Tendsto (fun n ↦ (∑ i ∈ Finset.range n, a i) ^ 2) atTop (𝓝 ((∑' i, a i) ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.tendsto_nat_tsum a)
  exact le_of_tendsto' ht fun n ↦ (sum_sq_le n a).trans (sum_le_tsum _)

theorem four_pow_mul_pow_le {θ : ℝ≥0∞} (hθ : 2 ^ 12 * θ ≤ 1) (i : ℕ) :
    4 ^ (i + 1) * θ ^ (i / 4) ≤ 2 ^ 11 * 2⁻¹ ^ i := by
  have hexp : 3 * i + 2 ≤ 11 + 12 * (i / 4) := by omega
  have key : (4 : ℝ≥0∞) ^ (i + 1) * θ ^ (i / 4) * 2 ^ i ≤ 2 ^ 11 := by
    calc (4 : ℝ≥0∞) ^ (i + 1) * θ ^ (i / 4) * 2 ^ i = 2 ^ (3 * i + 2) * θ ^ (i / 4) := by
          rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm _ (2 ^ i), ← mul_assoc,
            ← pow_add, show i + 2 * (i + 1) = 3 * i + 2 by ring]
      _ ≤ 2 ^ (11 + 12 * (i / 4)) * θ ^ (i / 4) :=
          mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hexp) _
      _ = 2 ^ 11 * (2 ^ 12 * θ) ^ (i / 4) := by rw [mul_pow, ← pow_mul, pow_add, mul_assoc]
      _ ≤ 2 ^ 11 * 1 := mul_le_mul_right (pow_le_one₀ (by positivity) hθ) _
      _ = 2 ^ 11 := mul_one _
  have h2 : (2 : ℝ≥0∞) ^ i * 2⁻¹ ^ i = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc (4 : ℝ≥0∞) ^ (i + 1) * θ ^ (i / 4)
      = 4 ^ (i + 1) * θ ^ (i / 4) * 2 ^ i * 2⁻¹ ^ i := by rw [mul_assoc _ (2 ^ i), h2, mul_one]
    _ ≤ 2 ^ 11 * 2⁻¹ ^ i := mul_le_mul_left key _

/-- The vertex `y` is not row-good. -/
def NotRowGoodAt (κ : ℝ≥0) (y : ℤ × ℤ) : Set Config := {ω | shift y ω ∉ RowGood κ}

/-- None of the vertices `(0, 4 l)`, `4 l + 4 ≤ i`, is row-good. -/
def SparseNotRowGood (κ : ℝ≥0) (i : ℕ) : Set Config :=
  ⋂ l ∈ Finset.range (i / 4), NotRowGoodAt κ (0, 4 * (l : ℤ))

theorem measurableSet_cylinderEvents_notRowGoodAt (κ : ℝ≥0) (y : ℤ × ℤ) :
    MeasurableSet[cylinderEvents (rowStrip y.2)] (NotRowGoodAt κ y) := by
  refine measurableSet_cylinderEvents_of_dependsOn
    ((shift y).measurable (measurableSet_rowGood κ).compl) ?_
  intro ω ω' h
  have h' := (DependsOn.comp_shift (dependsOn_rowGood κ) y)
    fun e he ↦ h e (by simpa using image_edgeShift_rowStrip_subset 0 y he)
  exact congrArg Not h'

theorem disjoint_rowStrip_sparse (i : ℕ) :
    Disjoint (rowStrip (i : ℤ)) (⋃ l ∈ Finset.range (i / 4), rowStrip (4 * (l : ℤ))) := by
  refine Set.disjoint_iUnion₂_right.2 fun l hl ↦ (disjoint_rowStrip ?_).symm
  have := Finset.mem_range.1 hl
  omega

theorem measurableSet_cylinderEvents_sparseNotRowGood (κ : ℝ≥0) (i : ℕ) :
    MeasurableSet[cylinderEvents (⋃ l ∈ Finset.range (i / 4), rowStrip (4 * (l : ℤ)))]
      (SparseNotRowGood κ i) := by
  refine Finset.measurableSet_biInter _ fun (l : ℕ) hl ↦ ?_
  exact cylinderEvents_mono (Set.subset_biUnion_of_mem (u := fun l : ℕ ↦ rowStrip (4 * (l : ℤ)))
    hl) _ (measurableSet_cylinderEvents_notRowGoodAt κ (0, 4 * (l : ℤ)))

theorem notRowGoodUpTo_subset (κ : ℝ≥0) (i : ℕ) :
    NotRowGoodUpTo κ i ⊆ SparseNotRowGood κ i := by
  intro ω hω
  simp only [SparseNotRowGood, Set.mem_iInter]
  intro l hl
  have hl' := Finset.mem_range.1 hl
  have h := hω (4 * l) (by omega)
  have he : (((4 * l : ℕ) : ℤ)) = 4 * (l : ℤ) := by push_cast; ring
  rw [he] at h
  exact h

variable {P : Measure Config} {F : Measure ℝ≥0}

theorem measure_sparseNotRowGood [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (κ : ℝ≥0) (i : ℕ) :
    P (SparseNotRowGood κ i) = P (RowGood κ)ᶜ ^ (i / 4) := by
  rw [SparseNotRowGood, measure_biInter_eq_prod hP _ (S := fun l : ℕ ↦ rowStrip (4 * (l : ℤ)))
    (fun l _ l' _ hll' ↦ ?_) fun l _ ↦ measurableSet_cylinderEvents_notRowGoodAt κ (0, 4 * (l : ℤ))]
  · have hB : ∀ l : ℕ, P (NotRowGoodAt κ (0, 4 * (l : ℤ))) = P (RowGood κ)ᶜ := fun l ↦
      (measurePreserving_shift hP _).measure_preimage
        (measurableSet_rowGood κ).compl.nullMeasurableSet
    simp [hB]
  · rcases lt_or_gt_of_ne hll' with h | h
    · exact disjoint_rowStrip (by omega)
    · exact (disjoint_rowStrip (by omega)).symm

/-- The second moment of a term of the local cost. -/
theorem lintegral_sq_term_le [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (κ : ℝ≥0) (i : ℕ) :
    ∫⁻ ω, (((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) * (NotRowGoodUpTo κ i).indicator 1 ω) ^ 2 ∂P ≤
      (∫⁻ ω, ((minCost4 vBypass ω : ℝ≥0∞) + κ) ^ 2 ∂P) * P (RowGood κ)ᶜ ^ (i / 4) := by
  have hf : Measurable[cylinderEvents (rowStrip (i : ℤ))]
      fun ω ↦ ((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) ^ 2 := by
    refine measurable_cylinderEvents_of_dependsOn
      (((measurable_vCost _).coe_nnreal_ennreal.add_const _).pow_const 2) ?_
    intro ω ω' h
    simp only [dependsOn_vCost (0, (i : ℤ)) h]
  calc ∫⁻ ω, (((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) * (NotRowGoodUpTo κ i).indicator 1 ω) ^ 2 ∂P
      ≤ ∫⁻ ω, ((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) ^ 2 *
          (SparseNotRowGood κ i).indicator 1 ω ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [mul_pow]
        refine mul_le_mul_right ?_ _
        by_cases hω : ω ∈ NotRowGoodUpTo κ i
        · simp [hω, notRowGoodUpTo_subset κ i hω]
        · simp [hω]
    _ = (∫⁻ ω, ((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) ^ 2 ∂P) * P (SparseNotRowGood κ i) :=
        lintegral_mul_indicator_eq hP (disjoint_rowStrip_sparse i) hf
          (measurableSet_cylinderEvents_sparseNotRowGood κ i)
    _ = (∫⁻ ω, ((minCost4 vBypass ω : ℝ≥0∞) + κ) ^ 2 ∂P) * P (RowGood κ)ᶜ ^ (i / 4) := by
        rw [measure_sparseNotRowGood hP]
        congr 1
        exact (measurePreserving_shift hP _).lintegral_comp
          (((measurable_minCost4 vBypass).coe_nnreal_ennreal.add_const _).pow_const 2)

/-- **Second moment of the local cost.** -/
theorem lintegral_sq_localCost_lt_top [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) {κ : ℝ≥0}
    (hθ : 2 ^ 12 * P (RowGood κ)ᶜ ≤ 1) :
    ∫⁻ ω, localCost κ ω ^ 2 ∂P < ∞ := by
  have ham : ∀ i : ℕ, Measurable fun ω ↦
      ((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) * (NotRowGoodUpTo κ i).indicator 1 ω := fun i ↦
    ((measurable_vCost _).coe_nnreal_ennreal.add_const _).mul
      (measurable_const.indicator (measurableSet_notRowGoodUpTo κ i))
  have hv : ∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ^ 2 ∂P < ∞ :=
    (lintegral_sq_minCost4_le hP vBypass (fun _ _ ↦ disjoint_vBypass)
      length_vBypass_le).trans_lt (ENNReal.mul_lt_top (by norm_num) hA)
  have hC₀ : ∫⁻ ω, ((minCost4 vBypass ω : ℝ≥0∞) + κ) ^ 2 ∂P < ∞ := by
    calc ∫⁻ ω, ((minCost4 vBypass ω : ℝ≥0∞) + κ) ^ 2 ∂P
        ≤ ∫⁻ ω, 4 * ((minCost4 vBypass ω : ℝ≥0∞) ^ 2 + (κ : ℝ≥0∞) ^ 2) ∂P :=
          lintegral_mono fun ω ↦ add_sq_le_four_mul _ _
      _ = 4 * (∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ^ 2 ∂P + (κ : ℝ≥0∞) ^ 2) := by
          rw [lintegral_const_mul _ (((measurable_minCost4 _).coe_nnreal_ennreal.pow_const
            2).add_const _), lintegral_add_right _ measurable_const, lintegral_const,
            measure_univ, mul_one]
      _ < ∞ := ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨hv, by simp⟩)
  set C₀ := ∫⁻ ω, ((minCost4 vBypass ω : ℝ≥0∞) + κ) ^ 2 ∂P
  calc ∫⁻ ω, localCost κ ω ^ 2 ∂P
      ≤ ∫⁻ ω, ∑' i : ℕ, 4 ^ (i + 1) *
          (((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) * (NotRowGoodUpTo κ i).indicator 1 ω) ^ 2 ∂P :=
        lintegral_mono fun ω ↦ tsum_sq_le _
    _ = ∑' i : ℕ, 4 ^ (i + 1) * ∫⁻ ω,
          (((vCost ω (0, (i : ℤ)) : ℝ≥0∞) + κ) * (NotRowGoodUpTo κ i).indicator 1 ω) ^ 2 ∂P := by
        rw [lintegral_tsum fun i ↦ (((ham i).pow_const 2).const_mul _).aemeasurable]
        exact tsum_congr fun i ↦ lintegral_const_mul _ ((ham i).pow_const 2)
    _ ≤ ∑' i : ℕ, C₀ * (2 ^ 11 * 2⁻¹ ^ i) := by
        refine tsum_le_tsum fun i ↦ ?_
        calc _ ≤ (4 : ℝ≥0∞) ^ (i + 1) * (C₀ * P (RowGood κ)ᶜ ^ (i / 4)) :=
              mul_le_mul_right (lintegral_sq_term_le hP κ i) _
          _ = C₀ * (4 ^ (i + 1) * P (RowGood κ)ᶜ ^ (i / 4)) := by ring
          _ ≤ C₀ * (2 ^ 11 * 2⁻¹ ^ i) := mul_le_mul_right (four_pow_mul_pow_le hθ i) _
    _ = C₀ * 2 ^ 11 * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_assoc]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₀ (by norm_num)) (by norm_num)

end AhlbergHoffman.Shape
