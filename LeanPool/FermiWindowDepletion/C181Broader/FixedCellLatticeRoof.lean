/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellDirectionalLimit
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellDirectionalRay
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Lattice Roof -/

@[expose] public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace C181Broader

private def fixedCellFloorMode {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : LaurentModes d :=
  fun i => ⌊(n : ℝ) * x i⌋

private def fixedCellFloorBox {d : ℕ} (n : ℕ) (k : LaurentModes d) : Set (Fin d → ℝ) :=
  {x | fixedCellFloorMode n x = k}

private theorem fixedCell_floor_box_eq {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    fixedCellFloorBox n k =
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
    change fixedCellFloorMode n x = k
    funext i
    have z := mem_univ_pi.mp hx i
    apply Int.floor_eq_iff.mpr
    exact ⟨by simpa only [mul_comm (x i)] using (div_le_iff₀ np).1 z.1,
      by simpa only [mul_comm (x i)] using (lt_div_iff₀ np).1 z.2⟩

private theorem fixedCell_floor_box_measurable {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    MeasurableSet (fixedCellFloorBox n k) := by
  rw [fixedCell_floor_box_eq hn]
  exact MeasurableSet.univ_pi (fun i : Fin d =>
    (measurableSet_Ico : MeasurableSet (Ico ((k i : ℝ) / (n : ℝ)) (((k i : ℝ) + 1) / (n : ℝ)))))

private theorem fixedCell_floor_box_measure_ne_top {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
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

private theorem fixedCell_floor_box_volume {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    ((volume : Measure (Fin d → ℝ)) (fixedCellFloorBox n k)).toReal = ((n : ℝ)⁻¹)^d := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [fixedCell_floor_box_eq hn, Real.volume_pi_Ico_toReal]
  · simp only
    [add_div, add_sub_cancel_left, one_div, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) np.le

private theorem fixedCell_floor_error {d n : ℕ} (hn : 0 < n) (x : Fin d → ℝ) :
    dist (fixedCellRaySlope n (fixedCellFloorMode n x)) x ≤ (n : ℝ)⁻¹ := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have xcell : x ∈ fixedCellFloorBox n (fixedCellFloorMode n x) := rfl
  rw [fixedCell_floor_box_eq hn] at xcell
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr np.le)).2
  intro i
  rw [Real.norm_eq_abs]
  change |(fixedCellFloorMode n x i : ℝ) / (n : ℝ)-x i| ≤ (n : ℝ)⁻¹
  have c := mem_univ_pi.mp xcell i
  have u := c.2
  rw [add_div, one_div] at u
  exact abs_le.mpr ⟨by linarith only [u],
    by linarith only [c.1, inv_nonneg.mpr np.le]⟩

private theorem fixedCell_floor_slope_tendsto {d : ℕ} (x : Fin d → ℝ) :
    Tendsto (fun n => fixedCellRaySlope n (fixedCellFloorMode n x)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  have er := Metric.tendsto_nhds.mp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) ε he
  filter_upwards [eventually_gt_atTop (0 : ℕ), er] with n hn h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))] at h
  exact (fixedCell_floor_error hn x).trans_lt h

private def fixedCellLatticeRoofStep {d : ℕ} (F : Set (Fin d → ℝ))
    (E : Set (UnitAddTorus (Fin d))) (n : ℕ) (x : Fin d → ℝ) : ℝ := by
  classical
  exact if 0<n ∧ fixedCellFloorMode n x ∈ fixedCellLaurentGrade F n then
    -(fixedCellPrintedT F E n (fixedCellFloorMode n x) / (n : ℝ)) else 0

private theorem fixedCell_floor_step_sum {d n : ℕ} (hn : 0 < n)
    (F : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d))) (K : Finset (LaurentModes d))
    (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n) :
    fixedCellLatticeRoofStep F E n =
      fun x => ∑ k ∈ K, (fixedCellFloorBox n k).indicator
        (fun _ => -(fixedCellPrintedT F E n k / (n : ℝ))) x := by
  classical
  funext x
  let j := fixedCellFloorMode n x
  by_cases hj : j ∈ K
  · change (if 0<n ∧ j ∈ fixedCellLaurentGrade F n then
        -(fixedCellPrintedT F E n j / (n : ℝ)) else 0) = _
    rw [ite_eq_left (And.intro hn ((hK j).mp hj))]
    rw [Finset.sum_eq_single j]
    · rw [indicator_of_mem (show x ∈ fixedCellFloorBox n j from rfl)]
    · intro b _ hbj
      exact indicator_of_notMem (fun h => hbj (show j = b from h).symm) _
    · exact fun hnmem => (hnmem hj).elim
  · change (if 0<n ∧ j ∈ fixedCellLaurentGrade F n then
        -(fixedCellPrintedT F E n j / (n : ℝ)) else 0) = _
    rw [ite_eq_right (fun h => hj ((hK j).mpr h.2))]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    apply indicator_of_notMem
    intro h
    change j = b at h
    exact hj (h.symm ▸ hb)

private theorem fixedCell_floor_piece_integrable {d n : ℕ} (hn : 0 < n)
    (k : LaurentModes d) (c : ℝ) :
    Integrable ((fixedCellFloorBox n k).indicator (fun _ : Fin d → ℝ => c)) volume :=
  (integrable_indicator_iff (fixedCell_floor_box_measurable hn k)).2
    (integrableOn_const (C := c) (fixedCell_floor_box_measure_ne_top hn k))

private theorem fixedCell_floor_step_integrable {d n : ℕ}
    (F : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d)))
    (K : Finset (LaurentModes d)) (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n) :
    Integrable (fixedCellLatticeRoofStep F E n) volume := by
  classical
  rcases n.eq_zero_or_pos with rfl|hn
  · have eq : fixedCellLatticeRoofStep F E 0 = 0 := by
      funext x
      simp [fixedCellLatticeRoofStep]
    rw [eq]
    exact integrable_zero (Fin d → ℝ) ℝ volume
  rw [fixedCell_floor_step_sum hn F E K hK]
  apply integrable_finsetSum
  intro k _
  exact fixedCell_floor_piece_integrable hn k _

private theorem fixedCell_floor_step_integral {d n : ℕ} (hn : 0 < n)
    (F : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d))) (K : Finset (LaurentModes d))
    (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n) :
    ∫ x, fixedCellLatticeRoofStep F E n x ∂volume =
      -(∑ k ∈ K, fixedCellPrintedT F E n k) / ((n : ℝ)^(d + 1)) := by
  rw [fixedCell_floor_step_sum hn F E K hK]
  rw [integral_finsetSum K (fun k _ => fixedCell_floor_piece_integrable hn k _)]
  have piece (k : LaurentModes d) :
      (∫ x, (fixedCellFloorBox n k).indicator (fun _ : Fin d → ℝ =>
        -(fixedCellPrintedT F E n k / (n : ℝ))) x ∂volume) =
          ((n : ℝ)⁻¹)^d * -(fixedCellPrintedT F E n k / (n : ℝ)) := by
    rw [integral_indicator_const _ (fixedCell_floor_box_measurable hn k), smul_eq_mul,
      measureReal_def, fixedCell_floor_box_volume hn]
  simp_rw [piece]
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div, pow_succ, inv_pow]
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  field_simp [np.ne']

-- Use the ordinary default heartbeat budget.
/-- On the actual compact convex momentum body, the negative interior
directional log norm has an integrable zero extension. The exact grade
sum over nF converges to its integral after division by n^(d+1).
This is internal to the fixed-cell norm problem, prior to determinant
normalization, positivity, or a continuum claim. -/
theorem fixedCell_printed_lattice_roof_average {d : ℕ}
    {F : Set (Fin d → ℝ)} {E : Set (UnitAddTorus (Fin d))}
    (cF : Convex ℝ F) (hF : IsCompact F) (hE : IsCompact E) (Ene : E.Nonempty)
    {C : ℝ} (hC : 0 ≤ C)
    (hAll : ∀ n > 0, ∀ k ∈ fixedCellLaurentGrade F n,
      0 < sInf (fixedCellMonicSupValues F E n k) ∧
      -C * (n : ℝ) ≤ fixedCellPrintedT F E n k ∧ fixedCellPrintedT F E n k ≤ 0) :
    ∃ (K : ℕ → Finset (LaurentModes d)) (roof : (Fin d → ℝ) → ℝ),
      (∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n) ∧
      Integrable roof volume ∧ (∀ x, roof x ∈ Icc 0 C) ∧
      (∀ x ∉ interior F, roof x = 0) ∧
      (∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x) →
        Tendsto (fun n => -(fixedCellPrintedT F E n (k n) / (n : ℝ))) atTop (𝓝 (roof x))) ∧
      Tendsto (fun n : ℕ => -(∑ k ∈ K n, fixedCellPrintedT F E n k) / ((n : ℝ)^(d + 1)))
        atTop (𝓝 (∫ x, roof x ∂volume)) := by
  classical
  have ex (n : ℕ) : ∃ K : Finset (LaurentModes d), ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n := by
    obtain ⟨K, _, hk, _⟩ := fixedCell_exact_grade_enumeration (n := n) F hF
    exact ⟨K, hk⟩
  choose K hK using ex
  let u := fixedCellLatticeRoofStep F E
  have est (x : Fin d → ℝ) (hx : x ∈ interior F) :
      ∃ y ∈ Icc (0 : ℝ) C, ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x) →
        Tendsto (fun n => -(fixedCellPrintedT F E n (k n) / (n : ℝ))) atTop (𝓝 y) := by
    have seedIn : ∀ᶠ n : ℕ in atTop, fixedCellFloorMode n x ∈ fixedCellLaurentGrade F n := by
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        (fixedCell_floor_slope_tendsto x).eventually (isOpen_interior.mem_nhds hx)] with n hn hnx
      exact (fixedCell_slope_mem_iff hn _).mp (interior_subset hnx)
    obtain ⟨L, ⟨Lbd, Lt⟩, _⟩ := fixedCell_printed_unique_interior_directional_limit cF hE Ene hC
      hAll
      hx (fun n => fixedCellFloorMode n x) seedIn (fixedCell_floor_slope_tendsto x)
    exact ⟨-L, ⟨neg_nonneg.mpr Lbd.2, neg_le.mp Lbd.1⟩,
      fun k hk kc => (Lt k hk kc).neg⟩
  let roof (x : Fin d → ℝ) : ℝ := if hx : x ∈ interior F then Classical.choose (est x hx) else 0
  have rb (x : Fin d → ℝ) : roof x ∈ Icc (0 : ℝ) C := by
    by_cases hx : x ∈ interior F
    · simpa only [roof, dite_eq_left hx] using (Classical.choose_spec (est x hx)).1
    · simp [roof, hx, hC]
  have ro (x : Fin d → ℝ) (hx : x ∉ interior F) : roof x = 0 := by simp [roof, hx]
  have rDir (x : Fin d → ℝ) (hx : x ∈ interior F) (k : ℕ → LaurentModes d)
      (hk : ∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n)
      (kc : Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x)) :
      Tendsto (fun n => -(fixedCellPrintedT F E n (k n) / (n : ℝ))) atTop (𝓝 (roof x)) := by
    simpa only [roof, dite_eq_left hx] using (Classical.choose_spec (est x hx)).2 k hk kc
  have umeas (n : ℕ) : AEStronglyMeasurable (u n) volume :=
    (fixedCell_floor_step_integrable F E (K n) (hK n)).aestronglyMeasurable
  have aec : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      Tendsto (fun n => u n x) atTop (𝓝 (roof x)) := by
    have aeF : (frontier F)ᶜ ∈ ae (volume : Measure (Fin d → ℝ)) :=
      compl_mem_ae_iff.mpr (cF.addHaar_frontier volume)
    filter_upwards [aeF] with x hx
    by_cases hi : x ∈ interior F
    · have ev : ∀ᶠ n : ℕ in atTop, fixedCellFloorMode n x ∈ fixedCellLaurentGrade F n := by
        filter_upwards [eventually_gt_atTop (0 : ℕ),
          (fixedCell_floor_slope_tendsto x).eventually (isOpen_interior.mem_nhds hi)] with n hn hnx
        exact (fixedCell_slope_mem_iff hn _).mp (interior_subset hnx)
      apply (rDir x hi _ ev (fixedCell_floor_slope_tendsto x)).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ), ev] with n hn hng
      simp [u, fixedCellLatticeRoofStep, hn, hng]
    · have out : x ∉ F := fun h => hx ⟨subset_closure h, hi⟩
      rw [ro x hi]
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        (fixedCell_floor_slope_tendsto x).eventually (hF.isClosed.isOpen_compl.mem_nhds out)]
          with n hn hnx
      have no : fixedCellFloorMode n x ∉ fixedCellLaurentGrade F n := fun h =>
        hnx ((fixedCell_slope_mem_iff hn _).mpr h)
      simp [u, fixedCellLatticeRoofStep, no]
  obtain ⟨M, hM⟩ := hF.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let S := closedBall (0 : Fin d → ℝ) (M + 1)
  let dom := S.indicator (fun _ : Fin d → ℝ => C)
  have Sm : MeasurableSet S := isClosed_closedBall.measurableSet
  have Sc : IsCompact S := isCompact_closedBall _ _
  have intD : Integrable dom volume :=
    (integrable_indicator_iff Sm).2 (integrableOn_const (C := C) Sc.measure_ne_top)
  have dom0 (x : Fin d → ℝ) : 0 ≤ dom x := by
    by_cases h : x ∈ S <;> simp [dom, h, hC]
  have physBound (n : ℕ) (x : Fin d → ℝ) : ‖u n x‖ ≤ dom x := by
    by_cases h : 0<n ∧ fixedCellFloorMode n x ∈ fixedCellLaurentGrade F n
    · have z := hAll n h.1 _ h.2
      have nr : 0 < (n : ℝ) := Nat.cast_pos.mpr h.1
      have nf := (fixedCell_slope_mem_iff h.1 _).mpr h.2
      have ds := hM nf
      have fe := fixedCell_floor_error h.1 x
      have f1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h.1)
      have xs : x ∈ S := by
        apply mem_closedBall.mpr
        have t := dist_triangle x (fixedCellRaySlope n (fixedCellFloorMode n x)) 0
        rw [dist_comm x (fixedCellRaySlope n (fixedCellFloorMode n x))] at t
        exact t.trans (add_le_add (fe.trans f1) ds) |>.trans_eq (add_comm _ _)
      rw [show u n x = -(fixedCellPrintedT F E n (fixedCellFloorMode n x) / (n : ℝ)) by
          simp [u, fixedCellLatticeRoofStep, h], Real.norm_eq_abs, abs_of_nonneg,
        show dom x = C from indicator_of_mem xs _]
      · have h1 := (le_div_iff₀ nr).2 z.2.1
        linarith only [h1]
      · exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg z.2.2 nr.le)
    · simpa [u, fixedCellLatticeRoofStep, h] using dom0 x
  have rmeas : AEStronglyMeasurable roof (volume : Measure (Fin d → ℝ)) :=
    aestronglyMeasurable_of_tendsto_ae _ umeas aec
  have ri : Integrable roof volume := by
    apply intD.mono' rmeas
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ interior F
    · have xs : x ∈ S := (closedBall_subset_closedBall (show M ≤ M + 1 by linarith))
        (hM (interior_subset hx))
      rw [show dom x = C from indicator_of_mem xs _, Real.norm_eq_abs, abs_of_nonneg (rb x).1]
      exact (rb x).2
    · simpa [ro x hx] using dom0 x
  have Dconv := tendsto_integral_of_dominated_convergence dom umeas intD
    (fun n => Eventually.of_forall (physBound n)) aec
  refine ⟨K, roof, hK, ri, rb, ro, rDir, Dconv.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact fixedCell_floor_step_integral hn F E (K n) (hK n)

end C181Broader
