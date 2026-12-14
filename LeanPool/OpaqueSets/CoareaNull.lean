/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The Eilenberg slicing inequality for one-dimensional fibers of a
contracting map to Euclidean offset space. Metric covers give a measurable
majorant even when measurability of the fiber-length function is unknown.
Every set of finite Hausdorff measure has finite fibers almost everywhere,
and a Hausdorff-null remainder has null fibers almost everywhere. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators

private theorem normalized_null_iff {m d : ℕ} (S : Set (Space d)) :
    hmeasure m S = 0 ↔ Measure.hausdorffMeasure (m : ℝ) S = 0 := by
  simp only [hmeasure, Measure.euclideanHausdorffMeasure_def, smul_apply,
    Measure.nnreal_smul_coe_apply, mul_eq_zero, ENNReal.coe_eq_zero,
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero, false_or]

private theorem normalized_finite_iff {m d : ℕ} (S : Set (Space d)) :
    hmeasure m S ≠ ∞ ↔ Measure.hausdorffMeasure (m : ℝ) S ≠ ∞ := by
  rw [hmeasure, Measure.euclideanHausdorffMeasure_def, Measure.coe_nnreal_smul_apply]
  refine ⟨?_, fun h => ENNReal.mul_ne_top ENNReal.coe_ne_top h⟩
  intro h htop
  rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr
    (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero m))] at h
  exact h rfl

/-- At each prescribed scale, a countable cover can attain any cost strictly
above the Hausdorff measure. Empty cover members cost zero. -/
private theorem smallCover {m d : ℕ} {S : Set (Space d)}
    {r ε : ℝ≥0∞} (hr : 0 < r)
    (hε : Measure.hausdorffMeasure ((m + 1 : ℕ) : ℝ) S < ε) :
    ∃ U : ℕ → Set (Space d), (S ⊆ ⋃ i, U i) ∧
      (∀ i, ediam (U i) ≤ r) ∧ (∑' i, ediam (U i) ^ (m + 1)) < ε := by
  classical
  rw [Measure.hausdorffMeasure_apply] at hε
  obtain ⟨U, hc, hb, hsum⟩ := by
    simpa only [iInf_lt_iff] using (le_iSup₂ r hr).trans_lt hε
  refine ⟨U, hc, hb, ?_⟩
  apply lt_of_le_of_lt _ hsum
  apply tsum_le_tsum
  intro i
  change ediam (U i) ^ (m + 1) ≤ ⨆ (_ : (U i).Nonempty), ediam (U i) ^ ((m + 1 : ℕ) : ℝ)
  by_cases hne : (U i).Nonempty
  · simp only [iSup_pos hne, ENNReal.rpow_natCast, le_refl]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A measurable majorant of every fiber's unnormalized Hausdorff length.
Its integral is bounded by the volume of the unit offset ball times the
unnormalized (m+1)-dimensional Hausdorff measure of the ambient set. -/
theorem eilenberg_fiber_majorant {m d : ℕ} (π : Space d → Space m)
    (hπ : LipschitzWith 1 π) {S : Set (Space d)} (hfin : hmeasure (m + 1) S ≠ ∞) :
    ∃ H : Space m → ℝ≥0∞, Measurable H ∧
      (∀ y, Measure.hausdorffMeasure 1 (S ∩ π ⁻¹' {y}) ≤ H y) ∧
      (∫⁻ y, H y) ≤ Measure.hausdorffMeasure ((m + 1 : ℕ) : ℝ) S *
        volume (closedBall (0 : Space m) 1) := by
  classical
  let r : ℕ → ℝ≥0∞ := fun j => (2⁻¹ : ℝ≥0∞) ^ j
  have hr (j) : 0 < r j := by
    apply pos_iff_ne_zero.mpr
    induction j with
    | zero => simp [r]
    | succ j ih =>
      rw [show r (j + 1) = r j * (2 : ℝ≥0∞)⁻¹ from pow_succ _ _]
      exact mul_ne_zero ih (ne_of_gt (ENNReal.inv_pos.mpr (by norm_num)))
  have hrt (j) : r j ≠ ∞ := by dsimp [r]; finiteness
  have hr0 : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one
  let M := Measure.hausdorffMeasure ((m + 1 : ℕ) : ℝ) S
  have hM : M ≠ ∞ := (normalized_finite_iff S).mp hfin
  choose U hcov hd hcost using fun j : ℕ =>
    smallCover (S := S) (m := m) (hr j) (ENNReal.lt_add_right hM (hr j).ne')
  let a := fun j i => ediam (U j i)
  let p (j i : ℕ) : Space d :=
    if ne : (U j i).Nonempty then ne.choose else 0
  let Q (j i : ℕ) := closedBall (π (p j i)) (a j i).toReal
  let term (j i : ℕ) : Space m → ℝ≥0∞ := (Q j i).indicator (fun _ => a j i)
  let G (j : ℕ) (y : Space m) := ∑' i, term j i y
  let V := volume (closedBall (0 : Space m) 1)
  have hV : V ≠ ∞ := measure_closedBall_lt_top.ne
  have hat (j i) : a j i ≠ ∞ := ne_top_of_le_ne_top (hrt j) (hd j i)
  have hQ (j i) : MeasurableSet (Q j i) := isClosed_closedBall.measurableSet
  have hm (j i) : Measurable (term j i) := measurable_const.indicator (hQ j i)
  have hG (j) : Measurable (G j) := Measurable.tsum (hm j)
  have hproj (j i) {x : Space d} (hx : x ∈ U j i) : π x ∈ Q j i := by
    have he : (U j i).Nonempty := ⟨x, hx⟩
    have hp : p j i ∈ U j i := by simpa [p, he] using he.choose_spec
    exact Metric.mem_closedBall.mpr
      ((show dist (π x) (π (p j i)) ≤ dist x (p j i) by
          simpa using hπ.dist_le_mul x (p j i)).trans
        (Metric.dist_le_diam_of_mem' (hat j i) hx hp))
  have hvol (j i) : volume (Q j i) = (a j i) ^ m * V := by
    dsimp only [Q, V]
    rw [Measure.addHaar_closedBall' _ _ ENNReal.toReal_nonneg,
      show Module.finrank ℝ (Space m) = m from finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hat j i)]
  have hint (j) : (∫⁻ y, G j y) ≤ (M + r j) * V := by
    calc
      _ = ∑' i, a j i * volume (Q j i) := by
        rw [show (∫⁻ y, G j y) = ∑' i, ∫⁻ y, term j i y from
          lintegral_tsum (fun i => (hm j i).aemeasurable)]
        exact tsum_congr (fun i => lintegral_indicator_const (hQ j i) (a j i))
      _ = (∑' i, (a j i) ^ (m + 1)) * V := by
        simp only [hvol, pow_succ, ← ENNReal.tsum_mul_right]
        exact tsum_congr (fun i => by ac_rfl)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcost j).le bot_le
  have hlim : Tendsto (fun j => (M + r j) * V) atTop (𝓝 (M * V)) := by
    have hsum : Tendsto (fun j => M + r j) atTop (𝓝 M) := by
      simpa using hr0.const_add M
    exact ENNReal.Tendsto.mul_const hsum (Or.inr hV)
  have integralBound : (∫⁻ y : Space m, liminf (fun j => G j y) atTop) ≤ M * V := by
    calc
      _ ≤ liminf (fun j => ∫⁻ y, G j y) atTop := lintegral_liminf_le hG
      _ ≤ liminf (fun j => (M + r j) * V) atTop := liminf_le_liminf (Eventually.of_forall hint)
      _ = M * V := hlim.liminf_eq
  refine ⟨fun y => liminf (fun j => G j y) atTop, Measurable.liminf hG, ?_, integralBound⟩
  intro y
  let T := fun j i => (U j i) ∩ π ⁻¹' {y}
  have cover (j) : S ∩ π ⁻¹' {y} ⊆ ⋃ i, T j i := by
    rintro x ⟨hx, hxy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov j hx)
    exact mem_iUnion.mpr ⟨i, hi, hxy⟩
  have diamBound (j i) : ediam (T j i) ≤ r j :=
    (ediam_mono inter_subset_left).trans (hd j i)
  have cost (j) : (∑' i, ediam (T j i) ^ (1 : ℝ)) ≤ G j y := by
    apply tsum_le_tsum
    intro i
    change ediam (T j i) ^ (1 : ℝ) ≤ term j i y
    rw [ENNReal.rpow_one]
    by_cases h : y ∈ Q j i
    · simpa [term, h] using (ediam_mono (show T j i ⊆ U j i from inter_subset_left))
    · have hempty : T j i = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxy⟩
        have hp := hproj j i hx
        rw [show π x = y from hxy] at hp
        exact h hp
      simp [hempty, term, h]
  calc
    _ ≤ liminf (fun j => ∑' i, ediam (T j i) ^ (1 : ℝ)) atTop :=
      Measure.hausdorffMeasure_le_liminf_tsum 1 _ r hr0 T
        (Eventually.of_forall diamBound) (Eventually.of_forall cover)
    _ ≤ liminf (fun j => G j y) atTop := liminf_le_liminf (Eventually.of_forall cost)

/-- Every set of finite (m+1)-dimensional Hausdorff measure has finite fiber
length for almost every offset, for any contracting map. -/
theorem finite_fibers_of_lipschitz {m d : ℕ} (π : Space d → Space m)
    (hπ : LipschitzWith 1 π) {S : Set (Space d)} (hfin : hmeasure (m + 1) S ≠ ∞) :
    ∀ᵐ y ∂(volume : Measure (Space m)), hmeasure 1 (S ∩ π ⁻¹' {y}) ≠ ∞ := by
  obtain ⟨H, hm, hle, hint⟩ := eilenberg_fiber_majorant π hπ hfin
  have ht := hint.trans_lt (ENNReal.mul_lt_top ((normalized_finite_iff S).mp hfin).lt_top
    measure_closedBall_lt_top)
  filter_upwards [ae_lt_top hm ht.ne] with y hy
  apply (normalized_finite_iff _).mpr
  simpa only [Nat.cast_one] using ((hle y).trans_lt hy).ne

/-- Every Hausdorff-null remainder has null fiber length almost everywhere. -/
theorem null_fibers_of_lipschitz {m d : ℕ} (π : Space d → Space m)
    (hπ : LipschitzWith 1 π) {S : Set (Space d)} (hn : hmeasure (m + 1) S = 0) :
    ∀ᵐ y ∂(volume : Measure (Space m)), hmeasure 1 (S ∩ π ⁻¹' {y}) = 0 := by
  obtain ⟨H, hm, hle, hint⟩ := eilenberg_fiber_majorant π hπ (hn.trans_ne ENNReal.zero_ne_top)
  rw [(normalized_null_iff S).mp hn, zero_mul] at hint
  filter_upwards [(lintegral_eq_zero_iff hm).mp (le_antisymm hint bot_le)] with y hy
  change H y = 0 at hy
  apply (normalized_null_iff _).mpr
  simpa only [Nat.cast_one] using le_antisymm ((hle y).trans_eq hy) bot_le

/-- Finite measure on almost every planar section, in the affine isometric
coordinates used by the barrier theorem. -/
theorem finite_plane_sections {m : ℕ} (π : Space (m + 2) → Space m)
    (hπ : LipschitzWith 1 π) (e : Space m → Space 2 →ᵃⁱ[ℝ] Space (m + 2))
    (he : ∀ y, Set.range (e y) = π ⁻¹' {y}) {B : Set (Space (m + 2))}
    (hB : hmeasure (m + 1) B ≠ ∞) :
    ∀ᵐ y ∂(volume : Measure (Space m)), hmeasure 1 ((e y) ⁻¹' B) ≠ ∞ := by
  filter_upwards [finite_fibers_of_lipschitz π hπ hB] with y hy
  simpa only [hmeasure, (e y).isometry.euclideanHausdorffMeasure_preimage, he] using hy

/-- Adding any Hausdorff-null remainder preserves almost every fiber length. -/
theorem fiber_length_union_null {m d : ℕ} (π : Space d → Space m)
    (hπ : LipschitzWith 1 π) (B : Set (Space d)) {N : Set (Space d)}
    (hN : hmeasure (m + 1) N = 0) :
    ∀ᵐ y ∂(volume : Measure (Space m)),
      hmeasure 1 ((B ∪ N) ∩ π ⁻¹' {y}) = hmeasure 1 (B ∩ π ⁻¹' {y}) := by
  filter_upwards [null_fibers_of_lipschitz π hπ hN] with y hy
  rw [union_inter_distrib_right]
  refine le_antisymm ?_ (measure_mono subset_union_left)
  simpa only [hy, add_zero] using
    (measure_union_le (μ := hmeasure 1) (B ∩ π ⁻¹' {y}) (N ∩ π ⁻¹' {y}))

end OpaqueSets
