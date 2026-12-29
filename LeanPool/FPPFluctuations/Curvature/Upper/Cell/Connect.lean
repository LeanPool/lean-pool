/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Profile
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Rounding
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Shape
import LeanPool.FPPFluctuations.Lattice.ScCell.Chain
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic connections from either anchor to all sites of a cell (pl:924–941). -/

public section

namespace FPPCurvature

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private theorem upperCell_place_zero (o : Vertex 1) (back : Bool) :
    upperCellPlace o back 0 = o := by cases back <;> simp [upperCellPlace]

private theorem upperCell_cost_triangle (μ : PtNorm 1) (t b : ℝ) (o : Vertex 1)
    (back : Bool) (ω : Config 1) (p q r : Vertex 1) :
    upperCellCost μ t b o back ω p r ≤
      upperCellCost μ t b o back ω p q + upperCellCost μ t b o back ω q r := by
  have h : (passageTime ω (upperCellPlace o back p) (upperCellPlace o back r) : ℝ) ≤
      (passageTime ω (upperCellPlace o back p) (upperCellPlace o back q) : ℝ) +
        (passageTime ω (upperCellPlace o back q) (upperCellPlace o back r) : ℝ) := by
    exact_mod_cast passageTime_triangle ω (upperCellPlace o back p) (upperCellPlace o back q)
      (upperCellPlace o back r)
  simp only [upperCellCost, scCell_linear_sub]
  linarith only [h]

private theorem upperCell_passage_eq (o : Vertex 1) (back : Bool) (ω : Config 1) (p q : Vertex 1) :
    let l := if back then upperCellPlace o back q else upperCellPlace o back p
    passageTime ω (upperCellPlace o back p) (upperCellPlace o back q) =
      passageTime ω l (l + (q - p)) := by
  cases back
  · have h : o + p + (q - p) = o + q := by abel
    simp only [upperCellPlace, Bool.false_eq_true, ite_false, h]
  · have h : o - q + (q - p) = o - p := by abel
    simpa only [upperCellPlace, ite_true, h] using passageTime_symm ω (o - p) (o - q)

private theorem upperCell_connector_cover {P : Measure (Config 1)} {μ : PtNorm 1}
    {ρ n w Q x v t b a θ K C : ℝ} (o : Vertex 1) (back : Bool)
    (hn : 0 < n) (hw : 0 < w) (hwn : w ≤ n) (ht : |t| ≤ 2)
    (ha : 0 < a) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 8) (haN : 32 ≤ n * a)
    (hC : 1 ≤ C)
    (hbudget : ∀ J : ℕ,
      (∑ j ∈ Finset.range (J + 1),
        (2 * θ * scCellScale a j * Q + K * (scCellScale a j) ^ ρ *
          Q * scCellTail x (v + scCellTrialRate * (j + 1)))) ≤
        (C * θ * a + C * a ^ ρ * scCellTail x v) * Q)
    (htrial : ∀ (j : ℕ) (p q : Vertex 1) (y : ℝ), 32 ≤ n * scCellScale a j →
      upperCellEdgeFits n t w θ (scCellScale a j) (q - p) y →
      P {ω | 2 * θ * scCellScale a j * Q + K * (scCellScale a j) ^ ρ *
          Q * scCellTail x (v + scCellTrialRate * (j + 1)) < upperCellCost μ t b o back ω p q} ≤
        ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1))))) :
    P {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
        (C * θ * a + C * a ^ ρ * scCellTail x v) * Q < upperCellCost μ t b o back ω 0 q} ≤
      ENNReal.ofReal (C * Real.exp (-v)) := by
  classical
  obtain ⟨J, hJ, hJ', hdepth⟩ := scCell_stop haN
  let Z (j : ℕ) (p : Fin j → ScCellBranch) := scCellRound n t w (scCellNode a θ j p)
  let src (j : ℕ) (i : ScCellTrial j) := Z j (Fin.init i.1)
  let dst (j : ℕ) (i : ScCellTrial j) :=
    if j < J then Z (j + 1) i.1 else src j i + scCellOffset i.2
  let Y (j : ℕ) (i : ScCellTrial j) :=
    if j < J then (scCellNode a θ (j + 1) i.1).2 - (scCellNode a θ j (Fin.init i.1)).2
    else scCoordY t w (dst j i) - (scCellNode a θ j (Fin.init i.1)).2
  let H (j : ℕ) := 2 * θ * scCellScale a j * Q +
    K * (scCellScale a j) ^ ρ * Q * scCellTail x (v + scCellTrialRate * (j + 1))
  let B (j : ℕ) (i : ScCellTrial j) : Set (Config 1) :=
    if j ≤ J ∧ upperCellEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)
    then {ω | H j < upperCellCost μ t b o back ω (src j i) (dst j i)}
    else ∅
  have hB (j : ℕ) (i : ScCellTrial j) :
      P (B j i) ≤ ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1)))) := by
    unfold B
    split
    · rename_i h
      exact htrial j (src j i) (dst j i) (Y j i) (hdepth j h.1) h.2
    · rw [measure_empty]
      exact bot_le
  have hsub : {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
      (C * θ * a + C * a ^ ρ * scCellTail x v) * Q < upperCellCost μ t b o back ω 0 q} ⊆
        ⋃ j, ⋃ i, B j i := by
    rintro ω ⟨q, hq₁, hq₂, hbad⟩
    by_contra hout
    have hgood (j : ℕ) (i : ScCellTrial j) (hj : j ≤ J)
        (hi : upperCellEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)) :
        upperCellCost μ t b o back ω (src j i) (dst j i) ≤ H j := by
      apply le_of_not_gt
      intro h
      apply hout
      have htest : j ≤ J ∧ upperCellEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)
        :=
        ⟨hj, hi⟩
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, by
        simpa only [B, ite_eq_left htest, mem_ofPred_eq] using h⟩⟩
    have hchain (j : ℕ) (hj : j ≤ J) (p : Fin j → ScCellBranch) :
        upperCellCost μ t b o back ω 0 (Z j p) ≤ ∑ l ∈ Finset.range j, H l := by
      induction j with
      | zero =>
        rw [show Z 0 p = 0 from scCell_round_node_zero n t w a θ p]
        simp [upperCellCost, passageTime_self, scCell_linear_zero]
      | succ j ih =>
        let e : ScCellOffset := (0, 0)
        let i : ScCellTrial j := (p, e)
        have hj' : j < J := by omega
        have hfit : upperCellEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i) := by
          simpa only [dst, Y, ite_eq_left hj', src, i, Z, upperCellEdgeFits] using
            scCell_rounded_edge hn ht hw hwn ha hθ hθ₁ j (hdepth j hj'.le) p
        have he := hgood j i hj'.le hfit
        simp only [dst, ite_eq_left hj', src, i] at he
        rw [Finset.sum_range_succ]
        exact (upperCell_cost_triangle μ t b o back ω 0 (Z j (Fin.init p)) (Z (j + 1) p)).trans
          (add_le_add (ih hj'.le (Fin.init p)) he)
    have hq₁' : |(scCoordR n q, scCoordY t w q).1 - (a, (0 : ℝ)).1| ≤ 2 * θ * a / 2 := by
      dsimp only
      linarith only [hq₁]
    have hq₂' : |(scCoordR n q, scCoordY t w q).2 - (a, (0 : ℝ)).2| ≤ 2 * θ * a / 2 := by
      dsimp only
      rw [sub_zero]
      linarith only [hq₂]
    obtain ⟨p, hp₁, hp₂⟩ := scCellCenter_cover ha (show 0 ≤ 2 * θ by positivity)
      (a, 0) (scCoordR n q, scCoordY t w q) hq₁' hq₂' J
    have hp₁' : |scCoordR n q - (scCellCenter a (2 * θ) (a, 0) J p).1| ≤ θ * scCellScale a J := by
      linarith only [hp₁]
    have hp₂' : |scCoordY t w q - (scCellCenter a (2 * θ) (a, 0) J p).2| ≤ θ * scCellScale a J := by
      linarith only [hp₂]
    obtain ⟨hs, hs', hy, hr, hk, hl₁, hl₂⟩ :=
      scCell_terminal_edge hn ht hw hwn ha hθ₁ J hJ hJ' p q hp₁' hp₂'
    obtain ⟨e, he⟩ := scCell_offset_exists (q - Z J p) hl₁ hl₂
    let i : ScCellTrial J := (Fin.snoc p (false, false), e)
    have hsrc : src J i = Z J p := by simp only [src, i, Fin.init_snoc]
    have hdst : dst J i = q := by
      simp only [dst, lt_irrefl, ite_false, hsrc, i, he]
      abel
    have hfit : upperCellEdgeFits n t w θ (scCellScale a J) (dst J i - src J i) (Y J i) := by
      simpa only [Y, lt_irrefl, ite_false, hdst, hsrc, i, Fin.init_snoc, upperCellEdgeFits] using
        And.intro hs (And.intro hs' (And.intro hy (And.intro hr hk)))
    have hh := hgood J i le_rfl hfit
    rw [hsrc, hdst] at hh
    have hl := (upperCell_cost_triangle μ t b o back ω 0 (Z J p) q).trans
      (add_le_add (hchain J le_rfl p) hh)
    rw [← Finset.sum_range_succ] at hl
    exact hbad.not_ge (hl.trans (hbudget J))
  exact (measure_mono hsub).trans ((scCell_measure_trials P B v hB).trans
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Real.exp_nonneg _) hC)))

private theorem upperCell_pair_weight_small {ρ r y δ a₁ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (hδ : 0 < δ) (hδa : δ ≤ a₁) (ha₁ : 1 ≤ a₁)
    (hr : 0 < r) (hr' : r ≤ 2 * δ) (hy : |y| ≤ δ) :
    scPairWeight ρ r y ≤ (2 * (a₁ + a₁ ^ 2)) * δ ^ ρ := by
  have ha₁₀ := zero_lt_one.trans_le ha₁
  have hα : 0 ≤ (1 - ρ) / 4 := by linarith only [hρ']
  have hm : max 1 (δ ^ ((1 - ρ) / 4)) ≤ a₁ := max_le ha₁
    ((Real.rpow_le_rpow hδ.le hδa hα).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le ha₁ (by linarith only [hρ] : (1 - ρ) / 4 ≤ 1)))
  have ht : scTimeFactor ρ δ ≤ a₁ * δ ^ ρ := by
    unfold scTimeFactor
    split
    · exact le_mul_of_one_le_left (Real.rpow_nonneg hδ.le _) ha₁
    · rename_i h
      rw [show 1 - ρ / 2 = ρ + (1 - 3 * ρ / 2) by ring, Real.rpow_add hδ, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hδ.le _)
      calc
        δ ^ (1 - 3 * ρ / 2) ≤ a₁ ^ (1 - 3 * ρ / 2) :=
          Real.rpow_le_rpow hδ.le hδa (by linarith only [hρ'])
        _ ≤ a₁ := by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le ha₁ (by linarith only [hρ] : 1 - 3 * ρ / 2 ≤ 1)
  have hsqrt : Real.sqrt |y| ≤ a₁ * δ ^ ρ := by
    calc
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hy
      _ = δ ^ (1 / 2 - ρ : ℝ) * δ ^ ρ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hδ.le _)
        calc
          _ ≤ a₁ ^ (1 / 2 - ρ : ℝ) := Real.rpow_le_rpow hδ.le hδa (by linarith only [hρ'])
          _ ≤ a₁ := by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le ha₁ (by linarith only [hρ] : 1 / 2 - ρ ≤ 1)
  have hcomp := upperCell_pair_compare hρ hρ' hδ hr hr' (y := y)
  have hw : scPairWeight ρ δ y ≤ (a₁ + a₁ ^ 2) * δ ^ ρ := by
    unfold scPairWeight
    have hh := mul_le_mul hm hsqrt (Real.sqrt_nonneg _) ha₁₀.le
    linarith only [ht, hh, show (a₁ + a₁ ^ 2) * δ ^ ρ =
      a₁ * δ ^ ρ + a₁ * (a₁ * δ ^ ρ) by ring]
  exact hcomp.trans (by
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2)))

private theorem upperCell_edge_threshold (μ : PtNorm 1) {ρ c D H a₁ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hc : 0 < c) (hD : 0 < D) (hH : 0 < H) (ha₁ : 1 ≤ a₁) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n w Q t b Z x v θ δ s k y : ℝ},
      0 < n → 0 < w → c * Z ^ 2 * n ^ ρ ≤ Q → 1 ≤ Z → 1 ≤ x → x ≤ H * Z ^ 2 → 1 ≤ v →
      n * secondDiff μ t (w / n) = Q →
      (b = symmSecant μ t (w / n) ∨ ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u) →
      |symmSecant μ t (w / n)| + Q / w ≤ μ.val (pt2 0 1) →
      0 < δ → δ ≤ a₁ → 32 ≤ n * δ → θ ≤ 1 / 8 →
      n * δ / 4 ≤ s → s ≤ 2 * n * δ → |y| ≤ θ * δ → |k - t * s - w * y| ≤ 3 →
      D * scCellTail x v *
          (scPairWeight ρ (s / n) y * Q + Z * max 1 ((s / n) ^ ((1 - ρ) / 4))) +
        (s * slopeCost μ (k / s) - (s * slopeCost μ t + b * (k - t * s))) ≤
        2 * θ * δ * Q + B * δ ^ ρ * Q * scCellTail x v := by
  let L := μ.val (pt2 0 1)
  let M := 2 * (a₁ + a₁ ^ 2)
  have hL : 0 ≤ L := apply_nonneg _ _
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨D * M * (1 + c⁻¹) + 6 * L * H / c, by positivity, ?_⟩
  intro n w Q t b Z x v θ δ s k y hn hw hQlow hZ hx hxZ hv heq hb hp hδ hδ₁ hphys hθ hs hs' hy hr
  have hZ₀ := zero_lt_one.trans_le hZ
  have hQ : 0 < Q := (by positivity : 0 < c * Z ^ 2 * n ^ ρ).trans_le hQlow
  have hs₁ : 1 ≤ s := by linarith only [hs, hphys]
  have hs₀ := zero_lt_one.trans_le hs₁
  have hr' : s / n ≤ 2 * δ := (div_le_iff₀ hn).2 (by linarith only [hs'])
  have hyδ := mul_le_mul_of_nonneg_right hθ hδ.le
  have hy' : |y| ≤ s / n := (le_div_iff₀ hn).2 (by
    calc
      |y| * n ≤ (1 / 8 * δ) * n := mul_le_mul_of_nonneg_right (hy.trans hyδ) hn.le
      _ ≤ s := by linarith only [hs, hphys])
  have hweight := upperCell_pair_weight_small hρ hρ' hδ hδ₁ ha₁ (div_pos hs₀ hn) hr'
    (by linarith only [hy, hyδ, hδ])
  obtain ⟨hb', hgap⟩ := upperCell_secant_gap μ hn hw hQ heq hb hp
  have hshape := upperCell_rounded_shape μ hn hw hQ heq hs₀ hy' hr hb' hgap
  have hphysρ : 1 ≤ n ^ ρ * δ ^ ρ := by
    rw [← Real.mul_rpow hn.le hδ.le, ← Real.one_rpow ρ]
    exact Real.rpow_le_rpow zero_le_one (by linarith only [hphys]) hρ.le
  have hQδ : c * Z ^ 2 ≤ δ ^ ρ * Q := calc
    _ ≤ (c * Z ^ 2) * (n ^ ρ * δ ^ ρ) := le_mul_of_one_le_right (by positivity) hphysρ
    _ = δ ^ ρ * (c * Z ^ 2 * n ^ ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQlow (by positivity)
  have hB := scCellTail_nonneg x v
  have hxB : 1 ≤ x * scCellTail x v := calc
    _ ≤ v := hv
    _ = x * (v / x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hx)
  have hconst : 6 * L ≤ (6 * L * H / c) * (δ ^ ρ * Q * scCellTail x v) := by
    have hxQ : x ≤ H * (δ ^ ρ * Q / c) :=
      hxZ.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).2 (by linarith only [hQδ])) hH.le)
    calc
      _ ≤ (6 * L) * (x * scCellTail x v) := le_mul_of_one_le_right (by positivity) hxB
      _ ≤ (6 * L) * (H * (δ ^ ρ * Q / c) * scCellTail x v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxQ hB) (by positivity)
      _ = _ := by ring
  have htime : scTimeFactor ρ (s / n) ≤ scPairWeight ρ (s / n) y := by
    unfold scPairWeight
    exact le_add_of_nonneg_right (by positivity)
  have hfactor := (upperCell_rounding_factor hρ hρ' hn hs₁ hZ hc hQlow).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htime.trans hweight)
      (inv_nonneg.mpr hc.le)) hQ.le)
  have htrial : scPairWeight ρ (s / n) y * Q + Z * max 1 ((s / n) ^ ((1 - ρ) / 4)) ≤
      M * (1 + c⁻¹) * (δ ^ ρ * Q) := by
    change scPairWeight ρ (s / n) y ≤ M * δ ^ ρ at hweight
    have hh := mul_le_mul_of_nonneg_right hweight hQ.le
    dsimp only [M] at hh ⊢
    linarith only [hh, hfactor, show (2 * (a₁ + a₁ ^ 2)) * (1 + c⁻¹) * (δ ^ ρ * Q) =
      (2 * (a₁ + a₁ ^ 2)) * δ ^ ρ * Q + c⁻¹ * ((2 * (a₁ + a₁ ^ 2)) * δ ^ ρ) * Q by ring]
  have hshape' := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * Q by positivity)
  have htrial' := mul_le_mul_of_nonneg_left htrial (show 0 ≤ D * scCellTail x v by positivity)
  linarith only [hshape, hshape', htrial', hconst, show
    2 * θ * δ * Q + (D * M * (1 + c⁻¹) + 6 * L * H / c) * δ ^ ρ * Q * scCellTail x v =
      2 * Q * (θ * δ) + D * scCellTail x v * (M * (1 + c⁻¹) * (δ ^ ρ * Q)) +
        (6 * L * H / c) * (δ ^ ρ * Q * scCellTail x v) by ring]

/-- (u:connect), (u:cap) (pl:924–941): cells of side `θ a` at distance `a` from an anchor `o`
(earlier anchor `σ = 1`, later anchor `σ = −1`), `a ∈ [a₀, a₁]`, centering `b` = the symmetric
secant or any support slope. -/
theorem measure_exists_upperConnect_gt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (D Cw a₁ : ℝ) (hD : 0 < D) (hCw : 0 < Cw) (ha₁ : 1 ≤ a₁) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ a₁ →
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ (n : ℕ) (Z x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ a₁ → 1 ≤ Z → 1 ≤ x →
        |t| ≤ 1 →
        UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
        Z ^ 2 * scWidth μ n t (envelopeB μ ρ Z n t) ≤ envelopeB μ ρ Z n t ^ 2 →
        scWidth μ n t (envelopeB μ ρ Z n t) ≤ Cw * n →
        ∀ b : ℝ, (b = symmSecant μ t (scWidth μ n t (envelopeB μ ρ Z n t) / n) ∨
            ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) →
        ∀ (o : Vertex 1) (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q : Vertex 1, |σ * scCoordR n (q - o) - a| ≤ θ * a ∧
              |σ * scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q - o)| ≤ θ * a ∧
              (C * θ * a + C * a ^ ρ * max (v / x) ((v / x) ^ 2)) * envelopeB μ ρ Z n t <
                (passageTime ω o q : ℝ) - σ * scLinear μ t b (q - o)} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨E, hE, hpair⟩ := measure_upperCell_rounded_pair_gt_le F P hP μ hμ (K := 3) hρ hρ' hD
  obtain ⟨H, hH, hcap⟩ := exists_upperCell_profile_x_le F hF P hP μ hρ hρ' hD
  obtain ⟨c, hc, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  obtain ⟨B, hB, hthreshold⟩ := upperCell_edge_threshold μ hρ hρ' hc hE hH ha₁
  obtain ⟨C₀, hC₀, hsum⟩ := scCell_sum_thresholds hρ hB
  let L := max 1 Cw
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := hCw.trans_le (le_max_right _ _)
  let C := C₀ * L
  have hC₀C : C₀ ≤ C := le_mul_of_one_le_right (zero_le_one.trans hC₀) hL
  refine ⟨C, (1 / 8) / L, by positivity, by positivity, ?_⟩
  intro θ a₀ hθ hθ₁ ha₀ _ha₀'
  obtain ⟨N, hN⟩ := exists_nat_ge (32 / a₀)
  refine ⟨max 1 N, le_max_left .., ?_⟩
  intro n Z x t a hn₁ ha₀a ha₁' hZ hx ht hreg _hw₂ hwN b hb o σ hσ v hv
  let Q := envelopeB μ ρ Z n t
  let w := scWidth μ n t Q
  let w' := w / L
  let θ' := θ * L
  have hθ' : 0 ≤ θ' := by positivity
  have hθ'₁ : θ' ≤ 1 / 8 := (le_div_iff₀ hL₀).mp hθ₁
  have hθθ' : θ ≤ θ' := le_mul_of_one_le_right hθ.le hL
  have hn : 1 ≤ n := (le_max_left _ _).trans hn₁
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha := ha₀.trans_le ha₀a
  have hna : 32 ≤ (n : ℝ) * a := calc
    32 ≤ (N : ℝ) * a₀ := (div_le_iff₀ ha₀).1 hN
    _ ≤ _ := mul_le_mul (by exact_mod_cast (le_max_right 1 N).trans hn₁) ha₀a ha₀.le hn₀.le
  obtain ⟨hQlow, _, _, hp⟩ := hwidth n Z t hn hZ (ht.trans (by norm_num))
  have hQ : 0 < Q := (by positivity : 0 < c * Z ^ 2 * (n : ℝ) ^ ρ).trans_le hQlow
  obtain ⟨hw, heq⟩ := scWidth_spec μ hn₀ hQ t
  have hw' : 0 < w' := div_pos hw hL₀
  have hw'N : w' ≤ n := (div_le_iff₀ hL₀).mpr
    (hwN.trans (by
      rw [mul_comm (n : ℝ) L]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 Cw) hn₀.le))
  have hcore (back : Bool) :
      P {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ' * a ∧ |scCoordY t w' q| ≤ θ' * a ∧
        (C₀ * θ' * a + C₀ * a ^ ρ * scCellTail x v) * Q < upperCellCost μ t b o back ω 0 q} ≤
          ENNReal.ofReal (C₀ * Real.exp (-v)) := by
    apply upperCell_connector_cover o back hn₀ hw' hw'N (ht.trans (by norm_num)) ha hθ' hθ'₁ hna hC₀
      (hsum ha hθ' hQ hx hv)
    intro j p q y' hj hgeom
    obtain ⟨hs, hs', hy, hr, hk⟩ := hgeom
    let d := q - p
    let s := d.1.toNat
    let k := d.2 0
    let l := if back then upperCellPlace o back q else upperCellPlace o back p
    let y := y' / L
    have hdpos : 1 ≤ (d.1 : ℝ) := by linarith only [hs, hj]
    have hdpos' : 1 ≤ d.1 := by exact_mod_cast hdpos
    have his : (s : ℤ) = d.1 := Int.toNat_of_nonneg (by omega)
    have hsr : (s : ℝ) = d.1 := by exact_mod_cast his
    have hsNat : 1 ≤ s := by omega
    have hd : vtx s k = d := by rw [his, scCell_vtx_self]
    have hpT (ω : Config 1) :
        passageTime ω (upperCellPlace o back p) (upperCellPlace o back q) =
          passageTime ω l (l + vtx s k) := by
      rw [hd]
      exact upperCell_passage_eq o back ω p q
    let u := v + scCellTrialRate * (j + 1)
    have hu : 1 ≤ u := scCell_trial_parameter_ge hv j
    have hk' : |(k : ℝ)| ≤ 3 * s := by rw [hsr]; exact hk
    have hr' : |(k : ℝ) - t * s - w * y| ≤ 3 := by
      rw [hsr, show w * y = w' * y' by dsimp only [y, w']; ring]
      exact hr
    have hy' : |y| ≤ θ' * scCellScale a j := by
      dsimp only [y]
      rw [abs_div, abs_of_pos hL₀, div_le_iff₀ hL₀]
      exact hy.trans (le_mul_of_one_le_right
        (mul_nonneg hθ' (scCellScale_pos ha j).le) hL)
    have htrial := hpair n Z x t hn hZ ht hreg l s k y hsNat hk' hr' u hu
    have hcmp := hthreshold hn₀ hw hQlow hZ hx (hcap n Z x hn hZ hx hreg) hu heq hb hp
      (scCellScale_pos ha j) (scCellScale_le ha.le j |>.trans ha₁') hj hθ'₁
      (hsr.symm ▸ hs) (hsr.symm ▸ hs') hy' hr'
    refine (measure_mono fun ω hω => ?_).trans htrial
    change E * scCellTail x u *
        (scPairWeight ρ ((s : ℝ) / n) y * Q + Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) <
      |(passageTime ω l (l + vtx s k) : ℝ) - (s : ℝ) * slopeCost μ ((k : ℝ) / s)|
    change 2 * θ' * scCellScale a j * Q + B * (scCellScale a j) ^ ρ *
      Q * scCellTail x u < upperCellCost μ t b o back ω p q at hω
    apply lt_of_not_ge
    intro hω'
    have hle := (le_abs_self ((passageTime ω l (l + vtx s k) : ℝ) -
      (s : ℝ) * slopeCost μ ((k : ℝ) / s))).trans hω'
    have hω'' := hcmp.trans_lt hω
    dsimp only [upperCellCost] at hω''
    rw [hpT ω] at hω''
    have hlin : scLinear μ t b (q - p) =
        (s : ℝ) * slopeCost μ t + b * ((k : ℝ) - t * s) := by
      unfold scLinear
      rw [hsr]
    rw [hlin] at hω''
    linarith only [hω'', hle]
  have hYscale (z : Vertex 1) : scCoordY t w' z = L * scCoordY t w z := by
    dsimp only [w', scCoordY]
    rw [div_div_eq_mul_div]
    ring
  have hbudget : (C₀ * θ' * a + C₀ * a ^ ρ * scCellTail x v) * Q ≤
      (C * θ * a + C * a ^ ρ * scCellTail x v) * Q := by
    have hh := mul_le_mul_of_nonneg_right hC₀C (show 0 ≤ a ^ ρ * scCellTail x v by
      exact mul_nonneg (Real.rpow_nonneg ha.le _) (scCellTail_nonneg x v))
    apply mul_le_mul_of_nonneg_right _ hQ.le
    dsimp only [θ', C]
    nlinarith only [hh]
  refine ((measure_mono ?_).trans (hcore (if σ = 1 then false else true))).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₀C (Real.exp_nonneg _)))
  rintro ω ⟨q, h₁, h₂, h₃⟩
  change _ < (passageTime ω o q : ℝ) - σ * scLinear μ t b (q - o) at h₃
  have hh₁ := h₁.trans (mul_le_mul_of_nonneg_right hθθ' ha.le)
  have hh₂ : L * |σ * scCoordY t w (q - o)| ≤ θ' * a := by
    dsimp only [θ']
    linarith only [mul_le_mul_of_nonneg_left h₂ hL₀.le,
      show L * (θ * a) = θ * L * a by ring]
  have hh₃ := hbudget.trans_lt h₃
  rcases hσ with rfl | rfl
  · refine ⟨q - o, ?_, ?_, ?_⟩
    · simpa only [one_mul] using hh₁
    · rw [hYscale, abs_mul, abs_of_pos hL₀]
      simpa only [one_mul] using hh₂
    · have hq : o + (q - o) = q := by abel
      simpa only [upperCellCost, ite_true, upperCell_place_zero, upperCellPlace, Bool.false_eq_true,
        ite_false, hq, add_zero, sub_zero, one_mul] using hh₃
  · have hR : scCoordR n (o - q) = -scCoordR n (q - o) := by
      simp only [scCoordR, Prod.fst_sub, Int.cast_sub]
      ring
    have hY : scCoordY t w (o - q) = -scCoordY t w (q - o) := by
      simp only [scCoordY, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
      ring
    have hlin : scLinear μ t b (o - q) = -scLinear μ t b (q - o) := by
      rw [scCell_linear_sub, scCell_linear_sub]
      ring
    refine ⟨o - q, ?_, ?_, ?_⟩
    · simpa only [hR, neg_one_mul] using hh₁
    · rw [hYscale, hY, abs_mul, abs_of_pos hL₀]
      simpa only [neg_one_mul] using hh₂
    · have hne : ¬ (-1 : ℝ) = 1 := by norm_num
      simpa only [upperCellCost, ite_eq_right hne, upperCell_place_zero, upperCellPlace, ite_true,
        sub_sub_cancel, sub_zero, hlin, neg_one_mul] using hh₃

end FPPCurvature
