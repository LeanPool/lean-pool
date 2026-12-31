/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Bounds
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Free lower tails and cheap-exit bounds for the fine lower certificate
(corridors.tex, lines 324–330). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corFill_measure_box_union_le (P : Measure (Config 1)) (k : ℤ)
    (p : Vertex 1) (r : ℕ) (E : Vertex 1 → Set (Config 1)) {a : ℝ≥0∞}
    (h : ∀ x ∈ corBox k p r, P (E x) ≤ a) :
    P {ω | ∃ x ∈ corBox k p r, ω ∈ E x} ≤ ENNReal.ofReal ((2 * (r : ℝ) + 1)^2) * a := by
  let S := (corBox_finite k p r).toFinset
  have hS (x : Vertex 1) : x ∈ S ↔ x ∈ corBox k p r := Set.Finite.mem_toFinset _
  have hsub : {ω | ∃ x ∈ corBox k p r, ω ∈ E x} ⊆ ⋃ x ∈ S, E x := by
    rintro ω ⟨x, hx, hw⟩
    exact mem_iUnion₂.mpr ⟨x, (hS x).mpr hx, hw⟩
  have hcard : S.card ≤ (2 * r + 1)^2 := by
    rw [← Set.ncard_eq_toFinset_card _ (corBox_finite k p r)]
    exact corBox_ncard_le k p r
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _x ∈ S, a := Finset.sum_le_sum fun x hx => h x ((hS x).mp hx)
    _ = (S.card : ℝ≥0∞) * a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)) a

theorem corFill_measure_box_pair_union_le (P : Measure (Config 1)) (k : ℤ)
    (p : Vertex 1) (r : ℕ) (E : Vertex 1 → Vertex 1 → Set (Config 1)) {a : ℝ≥0∞}
    (h : ∀ x ∈ corBox k p r, ∀ y ∈ corBox k p r, P (E x y) ≤ a) :
    P {ω | ∃ x ∈ corBox k p r, ∃ y ∈ corBox k p r, ω ∈ E x y} ≤
      ENNReal.ofReal ((2 * (r : ℝ) + 1)^4) * a := by
  have hu := corFill_measure_box_union_le P k p r
    (fun x => {ω | ∃ y ∈ corBox k p r, ω ∈ E x y})
    (fun x hx => corFill_measure_box_union_le P k p r (E x) (h x hx))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add] at hu
  exact hu

private theorem corFill_measure_lower_pair_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ (x y : Vertex 1) (h v : ℝ), 1 ≤ v →
      B * (Real.sqrt (‖point y - point x‖ * v) + v) ≤ h →
      ∀ A : Set (Edge 1),
        P {ω | (corTimeIn A ω x y : EReal) < ((μ.val (point (y - x)) - h : ℝ) : EReal)} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨B, hB, htail⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  refine ⟨B, hB, ?_⟩
  intro P _ hP μ hμ x y h v hv hthreshold A
  have hsub : {ω | (corTimeIn A ω x y : EReal) < ((μ.val (point (y - x)) - h : ℝ) : EReal)}
      ⊆ {ω | (passageTime ω x y : ℝ) < μ.val (point (y - x)) - h} := by
    intro ω hω
    have hle : (passageTime ω x y : ℝ≥0∞) ≤ corTimeIn A ω x y :=
      le_iInf₂ fun γ _ => ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)
    apply EReal.coe_lt_coe_iff.mp
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle).trans_lt hω
  refine (measure_mono hsub).trans ?_
  by_cases heq : x = y
  · subst y
    have hh : 0 ≤ h := (by positivity : 0 ≤ B * (Real.sqrt (‖point x - point x‖ * v) + v)).trans
      hthreshold
    have hbad : {ω : Config 1 | (passageTime ω x x : ℝ) < μ.val (point (x - x)) - h} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, passageTime_self, NNReal.coe_zero, sub_self, point_zero, map_zero,
        zero_sub,
        mem_empty_iff_false, iff_false, not_lt, neg_nonpos]
      exact hh
    rw [hbad, measure_empty]
    exact bot_le
  have hlo := (hmean P hP μ hμ x y heq).1
  refine (measure_mono ?_).trans (htail P hP x y heq v hv)
  intro ω hω
  change (passageTime ω x y : ℝ) < μ.val (point (y - x)) - h at hω
  rw [point_sub] at hω
  change _ < |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P|
  have hneg := neg_le_abs ((passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P)
  linarith only [hthreshold, hlo, hω, hneg]

theorem corFill_measure_not_lower_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℕ)
    (hK : 1 ≤ K) :
    ∃ (K' : ℕ) (C d : ℝ), K < K' ∧ 0 < C ∧ 0 < d ∧
      ∀ (k N : ℤ), |k| ≤ 1 → ∀ (x : Vertex 1) (ℓ : ℕ) (h v : ℝ),
        1 ≤ v → C * (Real.sqrt (ℓ * v) + v) ≤ h →
        P {ω | ¬corFineLower μ k N x (K * ℓ) (K' * ℓ) h ∅ ω} ≤
          ENNReal.ofReal ((2 * (K * ℓ : ℝ) + 1)^4) *
            (ENNReal.ofReal (Real.exp (-v)) + ENNReal.ofReal (C * Real.exp (-(d * ℓ)))) := by
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨B, hB, hlower⟩ := corFill_measure_lower_pair_le F hW
  obtain ⟨a, d, A, ha, hd, hA, hkesten⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨M, hM, hnorm⟩ := locTest_timeConstant_le F hW
  let J := max 1 ⌈6 * M * K / a⌉₊
  let C := max A ((6 * K + 1) * B)
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  have hJ : 1 ≤ J := le_max_left _ _
  have hbudget : 6 * M * K ≤ a * (J : ℝ) := by
    have hceil : 6 * M * K / a ≤ (J : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right 1 ⌈6 * M * K / a⌉₊))
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hceil
  refine ⟨K + J, C, d, by omega, hC, hd, ?_⟩
  intro k N hk x ℓ h v hv hthreshold
  let r := K * ℓ
  let s := (K + J) * ℓ
  let E := corFillEdges k N x s \ (∅ : Set (Edge 1))
  let L (y z : Vertex 1) : Set (Config 1) :=
    {ω | (corTimeIn E ω y z : EReal) < ((μ.val (point (z - y)) - h : ℝ) : EReal)}
  let G (y : Vertex 1) : Set (Config 1) :=
    {ω | ∃ (z : Vertex 1) (γ : (latticeGraph 1).Walk y z), γ.IsPath ∧
      J * ℓ ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  let EL := {ω | ∃ y ∈ corBox k x r, ∃ z ∈ corBox k x r, ω ∈ L y z}
  let EG := {ω | ∃ y ∈ corBox k x r, ω ∈ G y}
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hℓ' : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hv' : 0 ≤ v := by linarith
  have hdist {y z : Vertex 1} (hy : y ∈ corBox k x r) (hz : z ∈ corBox k x r) :
      ‖point z - point y‖ ≤ (6 * K : ℝ) * ℓ := by
    simpa only [r, Nat.cast_mul, mul_assoc] using corCoarse_chord_norm_le hk hy hz
  have hL : P EL ≤ ENNReal.ofReal ((2 * (r : ℝ) + 1)^4) *
      ENNReal.ofReal (Real.exp (-v)) := by
    refine corFill_measure_box_pair_union_le P k x r L fun y hy z hz => ?_
    apply hlower P hP μ hμ y z h v hv _ E
    apply le_trans _ hthreshold
    have hroot : Real.sqrt (‖point z - point y‖ * v) ≤
        (6 * K + 1) * Real.sqrt (ℓ * v) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hℓ' hv')]
      have hcoef : (6 * K : ℝ) ≤ (6 * K + 1)^2 := by nlinarith
      calc
        _ ≤ ((6 * K : ℝ) * ℓ) * v :=
          mul_le_mul_of_nonneg_right (hdist hy hz) hv'
        _ = (6 * K : ℝ) * (ℓ * v) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hℓ' hv')
    have hcoef : B ≤ C := by
      have hCB : (6 * K + 1) * B ≤ C := le_max_right _ _
      nlinarith
    have hroot' := mul_le_mul_of_nonneg_left hroot hB.le
    have hroot'' := mul_le_mul_of_nonneg_right (le_max_right A ((6 * K + 1) * B))
      (Real.sqrt_nonneg (ℓ * v))
    have hv'' := mul_le_mul_of_nonneg_right hcoef hv'
    nlinarith only [hroot', hroot'', hv'']
  have hG : P EG ≤ ENNReal.ofReal ((2 * (r : ℝ) + 1)^4) *
      ENNReal.ofReal (C * Real.exp (-(d * ℓ))) := by
    refine (corFill_measure_box_union_le P k x r G
      (a := ENNReal.ofReal (C * Real.exp (-(d * ℓ)))) ?_).trans ?_
    · intro y _
      refine (hkesten P hP y (J * ℓ)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hJℓ : (ℓ : ℝ) ≤ ((J * ℓ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left ℓ (by omega : 0 < J)
      exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hJℓ hd.le))) (Real.exp_nonneg _) hC.le
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by decide : 2 ≤ 4)
  have hsub : {ω | ¬corFineLower μ k N x r s h ∅ ω} ⊆ EL ∪ EG := by
    intro ω hbad
    by_contra hgood
    apply hbad
    refine ⟨?_, ?_⟩
    · intro y hy z hz
      exact le_of_not_gt fun hfail => hgood (Or.inl ⟨y, hy, z, hz, hfail⟩)
    · intro y hy z hz u hu w hw
      apply corCoarse_le_timeIn_of_forall_walkCost
      intro γ _
      have hlen : J * ℓ ≤ γ.bypass.length := by
        simpa only [r, s, Nat.add_mul, Nat.add_sub_cancel_left] using
          corCoarse_boundary_length_le hk hy hz γ.bypass
      have hchord : μ.val (point (w - u)) ≤ a * (γ.bypass.length : ℝ) := by
        rw [point_sub]
        calc
          _ ≤ M * ‖point w - point u‖ := hnorm P hP μ hμ u w
          _ ≤ M * ((6 * K : ℝ) * ℓ) := mul_le_mul_of_nonneg_left (hdist hu hw) hM.le
          _ = (6 * M * K) * ℓ := by ring
          _ ≤ (a * J) * ℓ := mul_le_mul_of_nonneg_right hbudget hℓ'
          _ ≤ _ := by
            rw [mul_assoc, ← Nat.cast_mul]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) ha.le
      by_contra! hcheap
      have hloop : (walkCost ω γ.bypass : ℝ) ≤ (walkCost ω γ : ℝ) :=
        NNReal.coe_le_coe.mpr (walkCost_bypass_le ω γ)
      exact hgood (Or.inr ⟨y, hy, z, γ.bypass, γ.bypass_isPath, hlen,
        hloop.trans (hcheap.le.trans hchord)⟩)
  simpa only [r, Nat.cast_mul, mul_add] using
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hL hG))

end FPPLattice
