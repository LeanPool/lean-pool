/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLatticeRoof
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLatticeRoof
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellDirectionalRay
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10SpatialDeterminant
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Hard Action Limit -/

@[expose] public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology Pointwise

namespace C181Broader

private theorem fixedCell_grade_volume_bound {d n : ℕ} (hn : 0 < n)
    {F : Set (Fin d → ℝ)} {M : ℝ} (hM : F ⊆ closedBall 0 M)
    (K : Finset (LaurentModes d)) (hK : ∀ k ∈ K, k ∈ fixedCellLaurentGrade F n) :
    (K.card : ℝ) / (n : ℝ)^d ≤ (volume : Measure (Fin d → ℝ)).real (closedBall 0 (M + 1)) := by
  classical
  let S : Set (Fin d → ℝ) := closedBall 0 (M + 1)
  let U := ⋃ k ∈ K, fixedCellFloorBox n k
  let μ : Measure (Fin d → ℝ) := volume
  have Sc : IsCompact S := isCompact_closedBall _ _
  have Ssub : U ⊆ S := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := (mem_iUnion₂.mp hx)
    change fixedCellFloorMode n x = k at hxk
    have nF := (fixedCell_slope_mem_iff hn _).mpr (hK k hk)
    have dm := hM nF
    have fe := fixedCell_floor_error hn x
    rw [hxk] at fe
    have f1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    apply mem_closedBall.mpr
    have t := dist_triangle x (fixedCellRaySlope n k) 0
    rw [dist_comm x (fixedCellRaySlope n k)] at t
    exact (t.trans (add_le_add (fe.trans f1) dm)).trans_eq (add_comm _ _)
  have pair : PairwiseDisjoint (K : Set (LaurentModes d)) (fixedCellFloorBox n) := by
    intro a _ b _ nab
    apply Set.disjoint_left.2
    intro x ha hb
    exact nab ((show fixedCellFloorMode n x = a from ha).symm.trans
      (show fixedCellFloorMode n x = b from hb))
  have valu : μ.real U = (K.card : ℝ) / (n : ℝ)^d := by
    rw [show μ.real U = ∑ k ∈ K, μ.real (fixedCellFloorBox n k) from
      measureReal_biUnion_finset pair (fun k _ => fixedCell_floor_box_measurable hn k)
        (fun k _ => fixedCell_floor_box_measure_ne_top hn k)]
    simp_rw [show ∀ k, μ.real (fixedCellFloorBox n k) = ((n : ℝ)⁻¹)^d from
      fixedCell_floor_box_volume hn]
    simp only [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
  rw [← valu]
  exact measureReal_mono Ssub Sc.measure_ne_top

private def fixedCellArcPoly (m : ℕ) : ℝ :=
  2 * Real.pi * fixedCellTrigArcFactor m (Real.pi / 16)

private theorem fixedCell_arc_poly_base_pos : 0 < fixedCellArcPoly 0 := by
  have hp := Real.pi_pos
  have c : Real.cos (Real.pi / 16) < Real.cos ((Real.pi / 16) / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [hp]) (by linarith only
      [hp])
  have u : 0 < Real.sin ((Real.pi / 16) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [hp])
  dsimp only [fixedCellArcPoly, fixedCellTrigArcFactor]
  exact mul_pos (by positivity)
    (div_pos (div_pos (by positivity) (mul_pos hp (sub_pos.mpr c))) (sq_pos_of_pos u))

private theorem fixedCell_arc_poly_eq (m : ℕ) :
    fixedCellArcPoly m = fixedCellArcPoly 0 * ((m : ℝ) + 1)^2 := by
  simp [fixedCellArcPoly, fixedCellTrigArcFactor]
  ring

private theorem fixedCell_arc_poly_log_bound {d n : ℕ} (hn : 0 < n)
    {D : ℝ} (hD : 0 ≤ D) :
    Real.log ((fixedCellArcPoly ⌈(n : ℝ) * D⌉₊)^d) ≤
      (d : ℝ) * Real.log (fixedCellArcPoly 0 * (D + 2)^2) + (2 * (d : ℝ)) * Real.log (n : ℝ) := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let m := ⌈(n : ℝ) * D⌉₊
  let b := fixedCellArcPoly 0 * (D + 2)^2
  have bp : 0 < b := mul_pos fixedCell_arc_poly_base_pos (sq_pos_of_pos (by linarith only [hD]))
  have lp : 0 < fixedCellArcPoly m := by
    rw [fixedCell_arc_poly_eq]
    exact mul_pos fixedCell_arc_poly_base_pos (sq_pos_of_pos (by positivity))
  have ml : (m : ℝ) + 1 ≤ (D + 2) * (n : ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * D from mul_nonneg np.le hD)
    nlinarith only [h, n1]
  have step : fixedCellArcPoly m ≤ b * (n : ℝ)^2 := by
    rw [fixedCell_arc_poly_eq]
    have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ (m : ℝ) + 1 by positivity) ml 2) fixedCell_arc_poly_base_pos.le
    simpa only [b, mul_pow, mul_assoc] using g
  have logstep := Real.log_le_log lp step
  rw [Real.log_mul bp.ne' (pow_ne_zero _ np.ne'), Real.log_pow] at logstep
  rw [Real.log_pow]
  have q := mul_le_mul_of_nonneg_left logstep (Nat.cast_nonneg d)
  norm_num at q
  linarith only [q]

private theorem fixedCell_sum_lex_equiv {d : ℕ} {K : Finset (LaurentModes d)}
    (e : Fin K.card ≃ K) (f : LaurentModes d → ℝ) :
    (∑ i, f (e i).val) = ∑ k ∈ K, f k :=
  (e.sum_comp (fun k => f k.val)).trans (Finset.sum_coe_sort K f)

private theorem fixedCell_physical_geometry {d n : ℕ} (hn : 0 < n)
    (A : Set (PhysicalSpace d)) {s M : ℝ} (hs : 0 < s)
    (body : ∀ x ∈ A, ‖x‖ ≤ M) (small : s * M ≤ Real.pi / 4)
    (hL : 0 < 2 * Real.pi * (n : ℝ)) :
    let H := (s * (n : ℝ)) • A
    (∀ x ∈ H, ‖x‖ ≤ M * (s * (n : ℝ))) ∧
    (∀ x ∈ H, ∀ i, |x.ofLp i| ≤ (2 * Real.pi * (n : ℝ)) / 8) ∧
    H ⊆ centralSpatialCell (inv_pos.mpr hL) := by
  dsimp only
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB (x : PhysicalSpace d) (hx : x ∈ (s * (n : ℝ)) • A) : ‖x‖ ≤ M * (s * (n : ℝ)) := by
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    rw [norm_smul, Real.norm_of_nonneg (mul_pos hs np).le, mul_comm M]
    exact mul_le_mul_of_nonneg_left (body y hy) (mul_pos hs np).le
  have hS (x : PhysicalSpace d) (hx : x ∈ (s * (n : ℝ)) • A) (i : Fin d) :
      |x.ofLp i| ≤ (2 * Real.pi * (n : ℝ)) / 8 := by
    have h : |x.ofLp i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact h.trans ((hB x hx).trans (by nlinarith only [mul_le_mul_of_nonneg_right small np.le]))
  exact ⟨hB, hS, fun x hx => (centralSpatialCell_inv_iff hL x).mpr (fun i => by
    obtain ⟨lo, hi⟩ := abs_le.mp (hS x hx i)
    exact ⟨by linarith only [lo, hL], by linarith only [hi, hL]⟩)⟩

-- Use the ordinary default heartbeat budget.
/-- Fixed small s, normalized physical hard spatial Fredholm action (z=0)
on the actual torus band nF. Its limit at R=sn is the exact nonnegative
directional roof integral times 2/s^(d+1). This does not assert strict
positivity, concavity, or any continuum/plane limit. -/
theorem fixedCell_printed_hard_spatial_limit {d N : ℕ} (hd : 0 < d)
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (cF : Convex ℝ F)
    (inF : (0 : Fin d → ℝ) ∈ F) (A : Set (PhysicalSpace d)) (hAc : IsCompact A) (hAv : Convex ℝ A)
    {s κ M Amax D : ℝ} (hs : 0 < s) (hk : 0 < κ)
    (hM : 1 ≤ M) (hAmax : 0 ≤ Amax) (hD : 0 ≤ D)
    (body : ∀ x ∈ A, ‖x‖ ≤ Amax) (small : s * Amax ≤ Real.pi / 4)
    (Nr : 1 ≤ s * (N : ℝ))
    (Nd : 1 ≤ (κ * s) * (2 * Real.pi * (N : ℝ)) / 64)
    (rate : C182LargeR.shiftRate M Amax + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2)
      ≤ (Real.pi * Real.log 4) * κ / 16)
    (B : Set (PhysicalSpace d)) (hB : MeasurableSet B)
    (pad : ∀ u ∈ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' F,
      ∀ x : PhysicalSpace d, (∀ i, |x.ofLp i| ≤ κ * s) → u + x ∈ B)
    (freq : ∀ x ∈ eq10CycleBand B, ‖x‖ ≤ M)
    (box : ∀ u ∈ F, ∀ i, |u i| ≤ D) :
    let E := (interior ((fun x : PhysicalSpace d => fun i =>
      ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ
    let C := (C182LargeR.shiftRate M Amax * s + Real.log 8) / 2
    ∃ (K : ℕ → Finset (LaurentModes d)) (roof : (Fin d → ℝ) → ℝ) (act : ℕ → ℝ),
      (∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n) ∧
      Integrable roof volume ∧ (∀ x, roof x ∈ Icc 0 C) ∧
      (∀ x ∉ interior F, roof x = 0) ∧
      (∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x) →
        Tendsto (fun n => -(fixedCellPrintedT F E n (k n) / (n : ℝ))) atTop (𝓝 (roof x))) ∧
      (∀ (n : ℕ), 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
          (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
        IsEq10SpatialAction
          (eq10TorusInside (inv_pos.mpr hL) (K n) ((s * (n : ℝ)) • A) inside) 0 (act n)) ∧
      Tendsto (fun n : ℕ => act n / (s * (n : ℝ))^(d + 1)) atTop
        (𝓝 ((2 : ℝ) * (∫ x, roof x ∂volume) / s^(d + 1))) := by
  classical
  dsimp only
  let E := (interior ((fun x : PhysicalSpace d => fun i =>
    ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ
  have hE : IsCompact E := isOpen_interior.isClosed_compl.isCompact
  obtain ⟨posC, Ene, all⟩ := fixedCell_printed_physical_all_grade_floor hd F cF inF A hAc hAv
    hs hk hM hAmax body small Nr Nd rate B hB pad freq box
  obtain ⟨K, roof, hK, ri, rb, ro, rDir, rav⟩ := fixedCell_printed_lattice_roof_average cF hF hE
    Ene
    posC all
  let act (n : ℕ) := -∑ k ∈ K n, Real.log (fixedCellL2OptimalSq F E n k)
  let approx (n : ℕ) := -(∑ k ∈ K n, fixedCellPrintedT F E n k) / (n : ℝ)^(d + 1)
  let err (n : ℕ) := act n / (n : ℝ)^(d + 1) - 2 * approx n
  have actionAt (n : ℕ) (hn : 0 < n) :
      ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
        (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL))
        (e : Fin (K n).card ≃ K n),
      IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (K n) ((s * (n : ℝ)) • A) inside) 0
        (act
        n) := by
    have hL : 0 < 2 * Real.pi * (n : ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr hn)
    obtain ⟨_, sm, inH⟩ := fixedCell_physical_geometry hn A hs body small hL
    let H := (s * (n : ℝ)) • A
    have same := fixedCell_printed_same_angular_window hn s A hL inH
    obtain ⟨K', e, kg, _, _, hAct⟩ := fixedCell_closed_exterior_gram_action (n := n) hd F hF hL H
      (hAc.smul _) (hAv.smul _) sm inH
    have ke : K' = K n := Finset.ext (fun k => (kg k).trans (hK n k).symm)
    subst K'
    rw [same] at hAct
    change IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (K n) H inH) 0
      (-∑ j, Real.log (fixedCellL2OptimalSq F E n (e j).val)) at hAct
    rw [fixedCell_sum_lex_equiv e (fun k => Real.log (fixedCellL2OptimalSq F E n k))] at hAct
    exact ⟨hL, inH, e, hAct⟩
  have errorAt (n : ℕ) (hn : 0 < n) (hN : N ≤ n) :
      let W := (fixedCellArcPoly ⌈(n : ℝ) * D⌉₊)^d
      0 ≤ err n ∧ err n ≤ ((K n).card : ℝ) * Real.log W / (n : ℝ)^(d + 1) ∧ 0 ≤ Real.log W := by
    let L := 2 * Real.pi * (n : ℝ)
    let R := s * (n : ℝ)
    let H := R • A
    let W := (fixedCellArcPoly ⌈(n : ℝ) * D⌉₊)^d
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have nN : (N : ℝ) ≤ n := Nat.cast_le.mpr hN
    have hL : 0 < L := mul_pos (by positivity) np
    have hR : 1 ≤ R := Nr.trans (mul_le_mul_of_nonneg_left nN hs.le)
    have hδ : 1 ≤ (κ * s) * L / 64 := by
      apply Nd.trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left nN (mul_nonneg (by norm_num) Real.pi_pos.le))
        (mul_nonneg hk.le hs.le)) (by norm_num)
    obtain ⟨bound, sm, inH⟩ := fixedCell_physical_geometry hn A hs body small hL
    have scale : (κ * s) * L = 2 * Real.pi * κ * R := by dsimp only [L, R]; ring
    have hNorm (k : LaurentModes d) (kg : k ∈ fixedCellLaurentGrade F n) :
        let V := fixedCellPrintedT F E n k - Real.log (fixedCellL2OptimalSq F E n k) / 2
        0 ≤ V ∧ V ≤ Real.log W / 2 := by
      have same := fixedCell_printed_same_angular_window hn s A hL inH
      have out := fixedCell_printed_t_norm_summary hd hn F k kg hL rfl hR hδ hM hAmax scale rate
        H (hAc.smul R).isClosed.measurableSet (hAv.smul R) bound sm inH B hB pad freq box
      rw [same] at out
      exact out.2.2.2.2
    obtain ⟨_, _, e, _⟩ := actionAt n hn
    have ha : act n = -∑ i, Real.log (fixedCellL2OptimalSq F E n (e i).val) :=
      congrArg Neg.neg (fixedCell_sum_lex_equiv e (fun k => Real.log
        (fixedCellL2OptimalSq F E n k))).symm
    have er := fixedCell_finite_hard_average_error hn F E e (hK n) ha hNorm
    have change_err : err n = (act n-(-2 * (∑ i, fixedCellPrintedT F E n (e i).val))) / (n :
      ℝ)^(d + 1)
      := by
      rw [fixedCell_sum_lex_equiv]
      dsimp [err, approx]
      ring
    have zG : (0 : LaurentModes d) ∈ fixedCellLaurentGrade F n :=
      Set.mem_smul_set.mpr ⟨0, inF, by funext i; simp⟩
    have ln0 : 0 ≤ Real.log W := by
      obtain ⟨l, u⟩ := hNorm 0 zG
      linarith only [l, u]
    rw [change_err]
    exact ⟨er.1, er.2, ln0⟩
  obtain ⟨M0, hm0⟩ := hF.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let V0 := (volume : Measure (Fin d → ℝ)).real (closedBall 0 (M0 + 1))
  let B0 := (d : ℝ) * Real.log (fixedCellArcPoly 0 * (D + 2)^2)
  let cap (n : ℕ) := V0 * (B0 / (n : ℝ) + (2 * (d : ℝ)) * (Real.log (n : ℝ) / (n : ℝ)))
  have exp0 : Tendsto (fun n : ℕ => B0 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B0
  have log0 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have cap0 : Tendsto cap atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (exp0.add (log0.const_mul (2 * (d : ℝ)))).const_mul V0
  have eventual : ∀ᶠ n : ℕ in atTop, 0 ≤ err n ∧ err n ≤ cap n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop N] with n np nN
    let W := (fixedCellArcPoly ⌈(n : ℝ) * D⌉₊)^d
    have nR : 0 < (n : ℝ) := Nat.cast_pos.mpr np
    obtain ⟨lo, hi, sig⟩ := errorAt n np nN
    have cm : ((K n).card : ℝ) / (n : ℝ)^d ≤ V0 :=
      fixedCell_grade_volume_bound np hm0 (K n) (fun k h => (hK n k).1 h)
    have lm : Real.log W / (n : ℝ) ≤ B0 / (n : ℝ) + (2 * (d : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))
      := by
      have h := div_le_div_of_nonneg_right (fixedCell_arc_poly_log_bound (d := d) np hD) nR.le
      simpa only [B0, add_div, mul_div_assoc] using h
    refine ⟨lo, hi.trans ?_⟩
    rw [pow_succ, ← div_mul_div_comm]
    exact mul_le_mul cm lm (div_nonneg sig nR.le) measureReal_nonneg
  have err0 : Tendsto err atTop (𝓝 0) :=
    squeeze_zero' (eventual.mono fun _ h => h.1) (eventual.mono fun _ h => h.2) cap0
  have nlimit : Tendsto (fun n : ℕ => act n / (n : ℝ)^(d + 1)) atTop
      (𝓝 ((2 : ℝ) * (∫ x, roof x ∂volume))) := by
    have sum := err0.add (rav.const_mul (2 : ℝ))
    rw [zero_add] at sum
    apply sum.congr
    intro n
    change err n + 2 * approx n = _
    dsimp only [err]
    ring
  refine ⟨K, roof, act, hK, ri, rb, ro, rDir, ?_, ?_⟩
  · intro n hn
    obtain ⟨hL, inH, _, aH⟩ := actionAt n hn
    exact ⟨hL, inH, aH⟩
  · apply (nlimit.div_const (s^(d + 1))).congr
    intro n
    simp only [div_div, mul_pow, mul_comm ((n : ℝ)^(d + 1)) (s^(d + 1))]

end C181Broader
