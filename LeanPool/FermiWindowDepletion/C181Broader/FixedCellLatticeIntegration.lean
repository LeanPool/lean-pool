/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module

public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLatticeGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exact integration and convergence on floor cells -/

public section
noncomputable section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace C181Broader

theorem fixedCell_floor_box_measurable {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    MeasurableSet (fixedCellFloorBox n k) := by
  rw [fixedCell_floor_box_eq hn]
  exact MeasurableSet.univ_pi (fun i : Fin d =>
    (measurableSet_Ico : MeasurableSet (Ico ((k i : ℝ) / (n : ℝ)) (((k i : ℝ) + 1) / (n : ℝ)))))

theorem fixedCell_floor_box_measure_ne_top {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    (volume : Measure (Fin d → ℝ)) (fixedCellFloorBox n k) ≠ ⊤ := by
  let a : Fin d → ℝ := fun i => (k i : ℝ) / (n : ℝ)
  let b : Fin d → ℝ := fun i => ((k i : ℝ) + 1) / (n : ℝ)
  have sub : fixedCellFloorBox n k ⊆ Icc a b := by
    intro x hx
    rw [fixedCell_floor_box_eq hn] at hx
    have e := mem_univ_pi.mp hx
    exact ⟨fun i => (e i).1, fun i => (e i).2.le⟩
  have hI : IsCompact (Icc a b) := isCompact_Icc
  exact ne_top_of_lt ((measure_mono sub).trans_lt hI.measure_lt_top)

theorem fixedCell_floor_box_volume {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    ((volume : Measure (Fin d → ℝ)) (fixedCellFloorBox n k)).toReal = ((n : ℝ)⁻¹)^d := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [fixedCell_floor_box_eq hn, Real.volume_pi_Ico_toReal]
  · simp only
    [add_div, add_sub_cancel_left, one_div, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) np.le

private theorem fixedCell_floor_piece_integrable {d n : ℕ} (hn : 0 < n)
    (k : LaurentModes d) (c : ℝ) :
    Integrable ((fixedCellFloorBox n k).indicator (fun _ : Fin d → ℝ => c)) volume :=
  (integrable_indicator_iff (fixedCell_floor_box_measurable hn k)).2
    (integrableOn_const (C := c) (fixedCell_floor_box_measure_ne_top hn k))

/-- Bounded coefficients on the exact lattice grades integrate to the zero extension
of their interior limits, using coordinatewise floor cells. -/
theorem fixedCell_lattice_dct {d : ℕ}
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (cF : Convex ℝ F)
    (K : ℕ → Finset (LaurentModes d))
    (hK : ∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n)
    (a : ℕ → LaurentModes d → ℝ) (φ : (Fin d → ℝ) → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n > 0, ∀ k ∈ K n, ‖a n k‖ ≤ C)
    (hφ : ∀ x ∈ interior F,
      Tendsto (fun n => a n (fixedCellFloorMode n x)) atTop (𝓝 (φ x))) :
    Integrable ((interior F).indicator φ) volume ∧
    Tendsto (fun n : ℕ => (∑ k ∈ K n, a n k) / (n : ℝ)^d) atTop
      (𝓝 (∫ x, (interior F).indicator φ x ∂volume)) := by
  classical
  let u (n : ℕ) (x : Fin d → ℝ) :=
    if 0<n ∧ fixedCellFloorMode n x ∈ K n then a n (fixedCellFloorMode n x) else 0
  let roof := (interior F).indicator φ
  have step (n : ℕ) (hn : 0 < n) :
      u n = fun x => ∑ k ∈ K n, (fixedCellFloorBox n k).indicator
        (fun _ : Fin d → ℝ => a n k) x := by
    funext x
    let j := fixedCellFloorMode n x
    change (if 0<n ∧ j ∈ K n then a n j else 0) = _
    by_cases hj : j ∈ K n
    · rw [ite_eq_left ⟨hn, hj⟩, Finset.sum_eq_single j]
      · rw [indicator_of_mem (show x ∈ fixedCellFloorBox n j from rfl)]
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
        (f := fun k => (fixedCellFloorBox n k).indicator (fun _ => a n k))
        (fun k _ => fixedCell_floor_piece_integrable hn k (a n k))).aestronglyMeasurable
  have exactIntegral (n : ℕ) (hn : 0 < n) :
      (∫ x, u n x ∂volume) = (∑ k ∈ K n, a n k) / (n : ℝ)^d := by
    rw [step n hn, integral_finsetSum (K n)
      (f := fun k => (fixedCellFloorBox n k).indicator (fun _ => a n k))
      (fun k _ => fixedCell_floor_piece_integrable hn k (a n k))]
    have piece (k : LaurentModes d) :
        (∫ x, (fixedCellFloorBox n k).indicator (fun _ : Fin d → ℝ => a n k) x ∂volume) =
          ((n : ℝ)⁻¹)^d * a n k := by
      rw [integral_indicator_const _ (fixedCell_floor_box_measurable hn k), smul_eq_mul,
        measureReal_def, fixedCell_floor_box_volume hn]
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
        fixedCell_floor_eventually_mem_grade hxi] with n hn hxn
      have hk : fixedCellFloorMode n x ∈ K n := (hK n _).mpr hxn
      simp [u, hn, hk]
    · have out : x ∉ F := fun h => hx ⟨subset_closure h, hxi⟩
      rw [show roof x = 0 from indicator_of_notMem hxi _]
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        (fixedCell_floor_slope_tendsto x).eventually (hF.isClosed.isOpen_compl.mem_nhds out)] with
          n hn hnx
      have hk : fixedCellFloorMode n x ∉ K n := fun h =>
        hnx ((fixedCell_slope_mem_iff hn _).mpr ((hK n _).mp h))
      simp [u, hk]
  obtain ⟨M, hM⟩ := hF.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let S := closedBall (0 : Fin d → ℝ) (M + 1)
  let dom := S.indicator (fun _ : Fin d → ℝ => C)
  have Sm : MeasurableSet S := isClosed_closedBall.measurableSet
  have Sc : IsCompact S := isCompact_closedBall _ _
  have intD : Integrable dom volume :=
    (integrable_indicator_iff Sm).2 (integrableOn_const (C := C) Sc.measure_ne_top)
  have bd (n : ℕ) (x : Fin d → ℝ) : ‖u n x‖ ≤ dom x := by
    by_cases h : 0<n ∧ fixedCellFloorMode n x ∈ K n
    · have nf := (fixedCell_slope_mem_iff h.1 _).mpr ((hK n _).mp h.2)
      have ds := hM nf
      have fe := fixedCell_floor_error h.1 x
      have f1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h.1)
      have xs : x ∈ S := by
        apply mem_closedBall.mpr
        have t := dist_triangle x (fixedCellRaySlope n (fixedCellFloorMode n x)) 0
        rw [dist_comm x (fixedCellRaySlope n (fixedCellFloorMode n x))] at t
        exact (t.trans (add_le_add (fe.trans f1) ds)).trans_eq (add_comm _ _)
      rw [show u n x = a n (fixedCellFloorMode n x) by simp [u, h],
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

end C181Broader
