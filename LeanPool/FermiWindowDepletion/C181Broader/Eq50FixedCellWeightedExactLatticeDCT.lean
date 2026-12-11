/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedRationalRay
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq50 Fixed Cell Weighted Exact Lattice DCT -/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace C181Broader

private def eq50DctFloorMode {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : LaurentModes d :=
  fun i => ⌊(n : ℝ) * x i⌋

private def eq50DctFloorBox {d : ℕ} (n : ℕ) (k : LaurentModes d) : Set (Fin d → ℝ) :=
  {x | eq50DctFloorMode n x = k}

private theorem eq50_dct_floor_box_eq {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    eq50DctFloorBox n k =
      (univ : Set (Fin d)).pi (fun i => Ico ((k i : ℝ) / (n : ℝ)) (((k i : ℝ) + 1) / (n : ℝ))) :=
        by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  ext x
  constructor
  · intro hx
    apply mem_univ_pi.mpr
    intro i
    have a : ⌊(n : ℝ) * x i⌋ = k i := congrFun hx i
    obtain ⟨l, u⟩ := Int.floor_eq_iff.mp a
    exact ⟨(div_le_iff₀ np).2 (by simpa only [mul_comm (x i)] using l),
      (lt_div_iff₀ np).2 (by simpa only [mul_comm (x i)] using u)⟩
  · intro hx
    change eq50DctFloorMode n x = k
    funext i
    have z := mem_univ_pi.mp hx i
    apply Int.floor_eq_iff.mpr
    exact ⟨by simpa only [mul_comm (x i)] using (div_le_iff₀ np).1 z.1,
      by simpa only [mul_comm (x i)] using (lt_div_iff₀ np).1 z.2⟩

private theorem eq50_dct_floor_box_measurable {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    MeasurableSet (eq50DctFloorBox n k) := by
  rw [eq50_dct_floor_box_eq hn]
  exact MeasurableSet.univ_pi (fun i : Fin d =>
    (measurableSet_Ico : MeasurableSet (Ico ((k i : ℝ) / (n : ℝ)) (((k i : ℝ) + 1) / (n : ℝ)))))

private theorem eq50_dct_floor_box_measure_ne_top {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    (volume : Measure (Fin d → ℝ)) (eq50DctFloorBox n k) ≠ ⊤ := by
  let a : Fin d → ℝ := fun i => (k i : ℝ) / (n : ℝ)
  let b : Fin d → ℝ := fun i => ((k i : ℝ) + 1) / (n : ℝ)
  have sub : eq50DctFloorBox n k ⊆ Icc a b := by
    intro x hx
    rw [eq50_dct_floor_box_eq hn] at hx
    have e := mem_univ_pi.mp hx
    exact ⟨fun i => (e i).1, fun i => (e i).2.le⟩
  have hI : IsCompact (Icc a b) := isCompact_Icc
  exact ne_top_of_lt ((measure_mono sub).trans_lt hI.measure_lt_top)

private theorem eq50_dct_floor_box_volume {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    ((volume : Measure (Fin d → ℝ)) (eq50DctFloorBox n k)).toReal = ((n : ℝ)⁻¹)^d := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [eq50_dct_floor_box_eq hn, Real.volume_pi_Ico_toReal]
  · simp only
    [add_div, add_sub_cancel_left, one_div, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) np.le

private theorem eq50_dct_floor_error {d n : ℕ} (hn : 0 < n) (x : Fin d → ℝ) :
    dist (eq50FixedCellWeightedRaySlope n (eq50DctFloorMode n x)) x ≤ (n : ℝ)⁻¹ := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have xcell : x ∈ eq50DctFloorBox n (eq50DctFloorMode n x) := rfl
  rw [eq50_dct_floor_box_eq hn] at xcell
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr np.le)).2
  intro i
  rw [Real.norm_eq_abs]
  change |(eq50DctFloorMode n x i : ℝ) / (n : ℝ)-x i| ≤ (n : ℝ)⁻¹
  have c := mem_univ_pi.mp xcell i
  have u := c.2
  rw [add_div, one_div] at u
  exact abs_le.mpr ⟨by linarith only [u],
    by linarith only [c.1, inv_nonneg.mpr np.le]⟩

private theorem eq50_dct_floor_slope_tendsto {d : ℕ} (x : Fin d → ℝ) :
    Tendsto (fun n => eq50FixedCellWeightedRaySlope n (eq50DctFloorMode n x)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  have er := Metric.tendsto_nhds.mp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) ε he
  filter_upwards [eventually_gt_atTop (0 : ℕ), er] with n hn h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))] at h
  exact (eq50_dct_floor_error hn x).trans_lt h

private theorem eq50_dct_floor_piece_integrable {d n : ℕ} (hn : 0 < n)
    (k : LaurentModes d) (c : ℝ) :
    Integrable ((eq50DctFloorBox n k).indicator (fun _ : Fin d → ℝ => c)) volume :=
  (integrable_indicator_iff (eq50_dct_floor_box_measurable hn k)).2
    (integrableOn_const (C := c) (eq50_dct_floor_box_measure_ne_top hn k))

/-- Exact floor-cell integration on the native grade. Kept private because
the two public uses below prescribe the actual weighted log and unit count. -/
private theorem eq50_weighted_dct_on_native_floor {d : ℕ}
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (cF : Convex ℝ F)
    (K : ℕ → Finset (LaurentModes d))
    (hK : ∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n)
    (a : ℕ → LaurentModes d → ℝ) (φ : (Fin d → ℝ) → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n > 0, ∀ k ∈ K n, ‖a n k‖ ≤ C)
    (hφ : ∀ x ∈ interior F,
      Tendsto (fun n => a n (eq50DctFloorMode n x)) atTop (𝓝 (φ x))) :
    Integrable ((interior F).indicator φ) volume ∧
    Tendsto (fun n : ℕ => (∑ k ∈ K n, a n k) / (n : ℝ)^d) atTop
      (𝓝 (∫ x, (interior F).indicator φ x ∂volume)) := by
  classical
  let u (n : ℕ) (x : Fin d → ℝ) :=
    if 0<n ∧ eq50DctFloorMode n x ∈ K n then a n (eq50DctFloorMode n x) else 0
  let roof := (interior F).indicator φ
  have step (n : ℕ) (hn : 0 < n) :
      u n = fun x => ∑ k ∈ K n, (eq50DctFloorBox n k).indicator
        (fun _ : Fin d → ℝ => a n k) x := by
    funext x
    let j := eq50DctFloorMode n x
    change (if 0<n ∧ j ∈ K n then a n j else 0) = _
    by_cases hj : j ∈ K n
    · rw [ite_eq_left ⟨hn, hj⟩, Finset.sum_eq_single j]
      · rw [indicator_of_mem (show x ∈ eq50DctFloorBox n j from rfl)]
      · intro b _ hbj
        exact indicator_of_notMem (fun h => hbj (show j = b from h).symm) _
      · exact fun hnmem => (hnmem hj).elim
    · rw [ite_eq_right (fun h => hj h.2)]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      apply indicator_of_notMem
      intro h
      change j = b at h
      exact hj (h.symm ▸ hb)
  have umeas (n : ℕ) : AEStronglyMeasurable (u n) volume := by
    rcases n.eq_zero_or_pos with rfl|hn
    · have hu : u 0 = (0 : (Fin d → ℝ) → ℝ) := by funext x; simp [u]
      rw [hu]
      exact (integrable_zero (Fin d → ℝ) ℝ volume).aestronglyMeasurable
    · rw [step n hn]
      exact (integrable_finsetSum (μ := (volume : Measure (Fin d → ℝ))) (K n)
        (f := fun k => (eq50DctFloorBox n k).indicator (fun _ => a n k))
        (fun k _ => eq50_dct_floor_piece_integrable hn k (a n k))).aestronglyMeasurable
  have exactIntegral (n : ℕ) (hn : 0 < n) :
      (∫ x, u n x ∂volume) = (∑ k ∈ K n, a n k) / (n : ℝ)^d := by
    rw [step n hn, integral_finsetSum (K n)
      (f := fun k => (eq50DctFloorBox n k).indicator (fun _ => a n k))
      (fun k _ => eq50_dct_floor_piece_integrable hn k (a n k))]
    have piece (k : LaurentModes d) :
        (∫ x, (eq50DctFloorBox n k).indicator (fun _ : Fin d → ℝ => a n k) x ∂volume) =
          ((n : ℝ)⁻¹)^d * a n k := by
      rw [integral_indicator_const _ (eq50_dct_floor_box_measurable hn k), smul_eq_mul,
        measureReal_def, eq50_dct_floor_box_volume hn]
    simp_rw [piece]
    rw [← Finset.mul_sum, inv_pow, div_eq_mul_inv]
    exact mul_comm _ _
  have aec : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      Tendsto (fun n => u n x) atTop (𝓝 (roof x)) := by
    have aeF : (frontier F)ᶜ ∈ ae (volume : Measure (Fin d → ℝ)) :=
      compl_mem_ae_iff.mpr (cF.addHaar_frontier volume)
    filter_upwards [aeF] with x hx
    by_cases hxi : x ∈ interior F
    · rw [show roof x = φ x from indicator_of_mem hxi _]
      apply (hφ x hxi).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        (eq50_dct_floor_slope_tendsto x).eventually (isOpen_interior.mem_nhds hxi)] with n hn hnx
      have hk : eq50DctFloorMode n x ∈ K n :=
        (hK n _).mpr ((eq50_fixed_cell_weighted_ray_slope_mem_iff hn _).mp (interior_subset hnx))
      simp [u, hn, hk]
    · have out : x ∉ F := fun h => hx ⟨subset_closure h, hxi⟩
      rw [show roof x = 0 from indicator_of_notMem hxi _]
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        (eq50_dct_floor_slope_tendsto x).eventually (hF.isClosed.isOpen_compl.mem_nhds out)] with
          n hn hnx
      have hk : eq50DctFloorMode n x ∉ K n := fun h =>
        hnx ((eq50_fixed_cell_weighted_ray_slope_mem_iff hn _).mpr ((hK n _).mp h))
      simp [u, hk]
  obtain ⟨M, hM⟩ := hF.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let S := closedBall (0 : Fin d → ℝ) (M + 1)
  let dom := S.indicator (fun _ : Fin d → ℝ => C)
  have Sm : MeasurableSet S := isClosed_closedBall.measurableSet
  have Sc : IsCompact S := isCompact_closedBall _ _
  have intD : Integrable dom volume :=
    (integrable_indicator_iff Sm).2 (integrableOn_const (C := C) Sc.measure_ne_top)
  have bd (n : ℕ) (x : Fin d → ℝ) : ‖u n x‖ ≤ dom x := by
    by_cases h : 0<n ∧ eq50DctFloorMode n x ∈ K n
    · have nf := (eq50_fixed_cell_weighted_ray_slope_mem_iff h.1 _).mpr ((hK n _).mp h.2)
      have ds := hM nf
      have fe := eq50_dct_floor_error h.1 x
      have f1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h.1)
      have xs : x ∈ S := by
        apply mem_closedBall.mpr
        have t := dist_triangle x (eq50FixedCellWeightedRaySlope n (eq50DctFloorMode n x)) 0
        rw [dist_comm x (eq50FixedCellWeightedRaySlope n (eq50DctFloorMode n x))] at t
        exact (t.trans (add_le_add (fe.trans f1) ds)).trans_eq (add_comm _ _)
      rw [show u n x = a n (eq50DctFloorMode n x) by simp [u, h],
        show dom x = C from indicator_of_mem xs _]
      exact ha n h.1 _ h.2
    · by_cases hx : x ∈ S <;> simp [u, h, dom, hx, hC]
  have rmeas : AEStronglyMeasurable roof (volume : Measure (Fin d → ℝ)) :=
    aestronglyMeasurable_of_tendsto_ae _ umeas aec
  refine ⟨intD.mono' rmeas (aec.mono fun x hx =>
    le_of_tendsto hx.norm (Eventually.of_forall fun n => bd n x)), ?_⟩
  apply (tendsto_integral_of_dominated_convergence dom umeas intD
    (fun n => Eventually.of_forall (bd n)) aec).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact exactIntegral n hn

/-- Signed native weighted log sums and the independent native grade
cardinality limits, over the same compact convex body and exact grade. -/
theorem eq50_fixed_cell_weighted_exact_lattice_dct {d : ℕ}
    (F : Set (Fin d → ℝ)) (hFc : IsCompact F) (hFv : Convex ℝ F)
    (I : Set (UnitAddTorus (Fin d))) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (K : ℕ → Finset (LaurentModes d))
    (hK : ∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n)
    (φ : (Fin d → ℝ) → ℝ)
    (hDir : ∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
      (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
      Tendsto (fun n => fun i => ((k n) i : ℝ) / (n : ℝ)) atTop (𝓝 x) →
      Tendsto (fun n => eq50FixedCellWeightedPrintedT F I w s n (k n) / (n : ℝ))
        atTop (𝓝 (φ x))) :
    Integrable ((interior F).indicator φ) volume ∧
    Tendsto (fun n : ℕ => (∑ k ∈ K n, eq50FixedCellWeightedPrintedT F I w s n k) /
      (n : ℝ)^(d + 1)) atTop (𝓝 (∫ x, (interior F).indicator φ x ∂volume)) ∧
    Tendsto (fun n : ℕ => ((K n).card : ℝ) / (n : ℝ)^d) atTop (𝓝 (volume.real F)) := by
  let a (n : ℕ) (k : LaurentModes d) := eq50FixedCellWeightedPrintedT F I w s n k / (n : ℝ)
  have Aa (n : ℕ) (hn : 0 < n) (k : LaurentModes d) (hk : k ∈ K n) : ‖a n k‖ ≤ w * s / 2 := by
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨lo, hi⟩ := eq50_fixed_cell_weighted_t_linear_bounds I hw hs ((hK n k).mp hk)
    have L : -(w * s / 2) ≤ a n k := by
      apply (le_div_iff₀ np).2
      calc
        _ = -(w * s * (n : ℝ)) / 2 := by ring
        _ ≤ _ := lo
    have U : a n k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hi np.le
    rw [Real.norm_eq_abs, abs_of_nonpos U]
    linarith only [L]
  have Alim (x : Fin d → ℝ) (hx : x ∈ interior F) :
      Tendsto (fun n => a n (eq50DctFloorMode n x)) atTop (𝓝 (φ x)) := by
    have leg : ∀ᶠ n : ℕ in atTop, eq50DctFloorMode n x ∈ fixedCellLaurentGrade F n := by
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        (eq50_dct_floor_slope_tendsto x).eventually (isOpen_interior.mem_nhds hx)] with n hn z
      exact (eq50_fixed_cell_weighted_ray_slope_mem_iff hn _).mp (interior_subset z)
    exact hDir x hx _ leg (eq50_dct_floor_slope_tendsto x)
  obtain ⟨hInt, hSum⟩ := eq50_weighted_dct_on_native_floor F hFc hFv K hK a φ
    (div_nonneg (mul_nonneg hw hs) (by norm_num)) Aa Alim
  refine ⟨hInt, hSum.congr ?_, ?_⟩
  · intro n
    dsimp only [a]
    rw [← Finset.sum_div, div_div, pow_succ (n : ℝ) d, mul_comm (n : ℝ) ((n : ℝ)^d)]
  · obtain ⟨_, hCard⟩ := eq50_weighted_dct_on_native_floor F hFc hFv K hK
      (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ)) zero_le_one
      (fun _ _ _ _ => by simp) (fun _ _ => tendsto_const_nhds)
    have hMass : (∫ x, (interior F).indicator (fun _ : Fin d → ℝ => (1 : ℝ)) x ∂volume) =
        volume.real F := by
      calc
        _ = ∫ x, F.indicator (fun _ : Fin d → ℝ => (1 : ℝ)) x ∂volume := by
          apply integral_congr_ae
          have aeF : (frontier F)ᶜ ∈ ae (volume : Measure (Fin d → ℝ)) :=
            compl_mem_ae_iff.mpr (hFv.addHaar_frontier volume)
          filter_upwards [aeF] with x hx
          by_cases hxi : x ∈ interior F
          · rw [indicator_of_mem hxi, indicator_of_mem (interior_subset hxi)]
          · have out : x ∉ F := fun h => hx ⟨subset_closure h, hxi⟩
            rw [indicator_of_notMem hxi, indicator_of_notMem out]
        _ = _ := by rw [integral_indicator_const _ hFc.isClosed.measurableSet, smul_eq_mul,
          mul_one]
    rw [← hMass]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hCard

end C181Broader
