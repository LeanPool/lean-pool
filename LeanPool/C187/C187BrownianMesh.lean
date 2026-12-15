/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianIncrementMoment
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# A full-measure adjacent-increment bound on Brownian meshes

At each integer horizon the bad event at level `n` has probability
at most the horizon times the fourth Gaussian moment times `2⁻ⁿ`.
Intersecting the Borel–Cantelli events over all integer horizons supplies
one measurable set on which all the needed mesh bounds eventually hold.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace C187

/-- The `k`th time at level `n` of the nested mesh of spacing `32⁻ⁿ`. -/
noncomputable def brownianMeshTime (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (32 : ℝ≥0) ^ n

/-- The adjacent increment cutoff at level `n`. -/
noncomputable def brownianMeshCutoff (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem brownianMeshTime_adjacent_gap (n k : ℕ) :
    (nndist (brownianMeshTime n (k + 1) : ℝ) (brownianMeshTime n k : ℝ) : ℝ) =
      (1 / 32 : ℝ) ^ n := by
  rw [coe_nndist, Real.dist_eq]
  change |((k + 1 : ℕ) : ℝ) / (32 : ℝ) ^ n - (k : ℝ) / (32 : ℝ) ^ n| = _
  rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_nonneg (by positivity),
    div_pow, one_pow]

/-- Paths whose given mesh increment reaches the mesh cutoff. -/
noncomputable def brownianMeshBadStep (n k : ℕ) : Set BrownianCylinder :=
  {ω | brownianMeshCutoff n ≤
    ‖brownianCoordinate (brownianMeshTime n (k + 1)) ω -
      brownianCoordinate (brownianMeshTime n k) ω‖}

private theorem measurableSet_brownianMeshBadStep (n k : ℕ) :
    MeasurableSet (brownianMeshBadStep n k) :=
  measurableSet_le measurable_const
    (((measurable_brownianCoordinate _).sub (measurable_brownianCoordinate _)).norm)

private theorem brownianMesh_singleStep_scale (n : ℕ) :
    ((1 / 32 : ℝ) ^ n) ^ 2 / brownianMeshCutoff n ^ 4 = (1 / 64 : ℝ) ^ n := by
  unfold brownianMeshCutoff
  rw [← pow_mul (1 / 32 : ℝ) n 2, ← pow_mul (1 / 2 : ℝ) n 4,
    Nat.mul_comm n 2, Nat.mul_comm n 4, pow_mul (1 / 32 : ℝ) 2 n,
    pow_mul (1 / 2 : ℝ) 4 n, ← div_pow]
  norm_num

private theorem measure_brownianMeshBadStep_le (n k : ℕ) :
    brownianCylinderMeasure (brownianMeshBadStep n k) ≤
      ENNReal.ofReal ((1 / 64 : ℝ) ^ n) * standardGaussianFourthMoment := by
  let s := brownianMeshTime n k
  let t := brownianMeshTime n (k + 1)
  let f : BrownianCylinder → ℝ≥0∞ :=
    fun ω => ENNReal.ofReal (‖brownianCoordinate t ω - brownianCoordinate s ω‖ ^ (4 : ℕ))
  have hδ : 0 < brownianMeshCutoff n := by
    unfold brownianMeshCutoff
    positivity
  have hδ4 : 0 < brownianMeshCutoff n ^ 4 := pow_pos hδ 4
  have hf : Measurable f :=
    (((measurable_brownianCoordinate t).sub (measurable_brownianCoordinate s)).norm.pow_const
      4).ennreal_ofReal
  have hsub : brownianMeshBadStep n k ⊆ {ω | ENNReal.ofReal (brownianMeshCutoff n ^ 4) ≤ f ω} := by
    intro ω hω
    change brownianMeshCutoff n ≤ ‖brownianCoordinate t ω - brownianCoordinate s ω‖ at hω
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ hδ.le hω 4
  calc
    _ ≤ brownianCylinderMeasure {ω | ENNReal.ofReal (brownianMeshCutoff n ^ 4) ≤ f ω} :=
      measure_mono hsub
    _ ≤ (∫⁻ ω, f ω ∂brownianCylinderMeasure) / ENNReal.ofReal (brownianMeshCutoff n ^ 4) :=
      meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr hδ4)
        ENNReal.ofReal_ne_top
    _ = _ := by
      dsimp only [f]
      rw [brownianCoordinate_fourthIncrementMoment, brownianMeshTime_adjacent_gap]
      rw [mul_comm (ENNReal.ofReal (((1 / 32 : ℝ) ^ n) ^ 2)),
        mul_div_assoc, ← ENNReal.ofReal_div_of_pos hδ4, brownianMesh_singleStep_scale]
      exact mul_comm _ _

/-- At least one of the adjacent increments in `[0, K]` reaches the cutoff. -/
noncomputable def brownianMeshBad (K n : ℕ) : Set BrownianCylinder :=
  ⋃ k ∈ Finset.range (K * 32 ^ n), brownianMeshBadStep n k

/-- At each fixed horizon and level the bad event is measurable. -/
theorem measurableSet_brownianMeshBad (K n : ℕ) : MeasurableSet (brownianMeshBad K n) :=
  (Finset.range (K * 32 ^ n)).measurableSet_biUnion
    fun k _ => measurableSet_brownianMeshBadStep n k

private theorem brownianMesh_count_scale (n : ℕ) :
    (32 : ℝ≥0∞) ^ n * ENNReal.ofReal ((1 / 64 : ℝ) ^ n) = (2⁻¹ : ℝ≥0∞) ^ n := by
  calc
    _ = ENNReal.ofReal ((32 : ℝ) ^ n * (1 / 64 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num : 0 ≤ (32 : ℝ)) n),
        ENNReal.ofReal_pow (by norm_num : 0 ≤ (32 : ℝ)) n,
        ENNReal.ofReal_ofNat]
    _ = _ := by
      rw [← mul_pow, show (32 : ℝ) * (1 / 64 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]

/-- The count of adjacent increments gives a geometric probability bound. -/
theorem measure_brownianMeshBad_le (K n : ℕ) :
    brownianCylinderMeasure (brownianMeshBad K n) ≤
      (K : ℝ≥0∞) * standardGaussianFourthMoment * (2⁻¹ : ℝ≥0∞) ^ n := by
  calc
    _ ≤ ∑ k ∈ Finset.range (K * 32 ^ n),
        brownianCylinderMeasure (brownianMeshBadStep n k) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (K * 32 ^ n),
        ENNReal.ofReal ((1 / 64 : ℝ) ^ n) * standardGaussianFourthMoment :=
      Finset.sum_le_sum fun k _ => measure_brownianMeshBadStep_le n k
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      calc
        _ = (K : ℝ≥0∞) * standardGaussianFourthMoment *
            ((32 : ℝ≥0∞) ^ n * ENNReal.ofReal ((1 / 64 : ℝ) ^ n)) := by ac_rfl
        _ = _ := by rw [brownianMesh_count_scale]

/-- The bad-event probabilities are summable at each integer horizon. -/
theorem brownianMeshBad_tsum_lt_top (K : ℕ) :
    (∑' n, brownianCylinderMeasure (brownianMeshBad K n)) < ∞ := by
  refine lt_of_le_of_lt (tsum_le_tsum (measure_brownianMeshBad_le K)) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
    standardGaussianFourthMoment_lt_top) (by simp)

/-- One sample set of eventual adjacent-increment bounds on every integer horizon. -/
noncomputable def brownianMeshGood : Set BrownianCylinder :=
  ⋂ K : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (brownianMeshBad K n)ᶜ

/-- The common Borel–Cantelli set is measurable. -/
theorem measurableSet_brownianMeshGood : MeasurableSet brownianMeshGood :=
  MeasurableSet.iInter fun K => MeasurableSet.iUnion fun N =>
    MeasurableSet.biInter (Set.to_countable {n : ℕ | N ≤ n}) fun n _ =>
      (measurableSet_brownianMeshBad K n).compl

/-- The common set has full cylinder probability. -/
theorem ae_mem_brownianMeshGood : ∀ᵐ ω ∂brownianCylinderMeasure, ω ∈ brownianMeshGood := by
  have h : ∀ᵐ ω ∂brownianCylinderMeasure,
      ∀ K : ℕ, ∀ᶠ n in atTop, ω ∉ brownianMeshBad K n :=
    ae_all_iff.mpr fun K => ae_eventually_notMem (brownianMeshBad_tsum_lt_top K).ne
  filter_upwards [h] with ω hω
  simpa only [brownianMeshGood, mem_iInter, mem_iUnion, mem_compl_iff, eventually_atTop] using hω

/-- On the common good set every adjacent step on each fixed horizon is eventually small. -/
theorem brownianMeshGood_eventually (ω : BrownianCylinder) (hω : ω ∈ brownianMeshGood) (K : ℕ) :
    ∀ᶠ n in atTop, ∀ k < K * 32 ^ n,
      dist (brownianCoordinate (brownianMeshTime n k) ω)
        (brownianCoordinate (brownianMeshTime n (k + 1)) ω) ≤ brownianMeshCutoff n := by
  have h : ∀ᶠ n in atTop, ω ∉ brownianMeshBad K n := by
    simp only [brownianMeshGood, mem_iInter, mem_iUnion, mem_compl_iff] at hω
    exact eventually_atTop.mpr (hω K)
  filter_upwards [h] with n hn k hk
  have hk' : ω ∉ brownianMeshBadStep n k := by
    intro hbad
    apply hn
    simp only [brownianMeshBad, mem_iUnion, Finset.mem_range]
    exact ⟨k, hk, hbad⟩
  rw [dist_comm, dist_eq_norm]
  exact le_of_lt (lt_of_not_ge hk')

/-- A consecutive chain of small adjacent jumps has a linearly bounded displacement. -/
theorem brownianMesh_dist_le_steps {f : ℕ → ℝ} {i j : ℕ} {δ : ℝ} (hij : i ≤ j)
    (hsteps : ∀ k, i ≤ k → k < j → dist (f k) (f (k + 1)) ≤ δ) :
    dist (f i) (f j) ≤ ((j - i : ℕ) : ℝ) * δ := by
  calc
    _ ≤ ∑ k ∈ Finset.Ico i j, δ := dist_le_Ico_sum_of_dist_le hij (fun {k} => hsteps k)
    _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

end C187
