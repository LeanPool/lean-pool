/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Box.Union
import LeanPool.FPPFluctuations.Lattice.Classical.Paths

/-! Typicality for unbounded-weight boxes (J1:716–731 and J1:965–979). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem pattern_measure_not_reachable_le (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hW : AssumptionW 1 G) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
        ∀ (N r₂ r₃ : ℕ), r₂ ≤ r₃ → ∀ s : Vertex 1,
          P {ω | ∃ w ∈ patBox N r₂ s, ¬ ∃ γ : (latticeGraph 1).Walk (N • s) w,
            WalkIn (patBox N r₃ s) γ ∧ (walkCost ω γ : ℝ) ≤ (B * r₂ + 1) * N} ≤
            ENNReal.ofReal ((2 * ((r₂ : ℝ) * N) + 1)^4 * (B * Real.exp (-(c * N)))) := by
  obtain ⟨B, c, hB, hc, htail⟩ := measure_walkCost_gt_le G hW.1
  refine ⟨B, c, hB, hc, fun P _ hP N r₂ r₃ h23 s => ?_⟩
  let E (w : Vertex 1) := {ω | ¬ ∃ γ : (latticeGraph 1).Walk (N • s) w,
    WalkIn (patBox N r₃ s) γ ∧ (walkCost ω γ : ℝ) ≤ (B * r₂ + 1) * N}
  have hE (w : Vertex 1) (hw : w ∈ patBox N r₂ s) :
      P (E w) ≤ ENNReal.ofReal (B * Real.exp (-(c * N))) := by
    obtain ⟨γ, hp, hlen⟩ := exists_isPath_length_eq_l1Dist (N • s) w
    have hl : γ.length ≤ r₂ * N := by
      rwa [hlen, l1Dist_comm]
    have hγ : WalkIn (patBox N r₃ s) γ := by
      intro z hz
      change l1Dist z (N • s) ≤ r₃ * N
      rw [l1Dist_comm]
      exact (pattern_l1Dist_le_length_of_mem γ hz).trans (hl.trans (Nat.mul_le_mul_right _ h23))
    have hsub : E w ⊆ {ω | B * γ.length + N < (walkCost ω γ : ℝ)} := by
      intro ω hω
      change B * γ.length + N < (walkCost ω γ : ℝ)
      apply lt_of_not_ge
      intro hwCost
      apply hω
      refine ⟨γ, hγ, hwCost.trans ?_⟩
      have hl' : (γ.length : ℝ) ≤ (r₂ : ℝ) * N := by exact_mod_cast hl
      calc
        _ ≤ B * ((r₂ : ℝ) * N) + N := by gcongr
        _ = _ := by ring
    refine (measure_mono hsub).trans ((htail P hP γ hp.isTrail N (by positivity)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) hc.le))) hB.le
  refine (pattern_measure_box_union_le P N r₂ s E hE).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hbase : 1 ≤ 2 * ((r₂ : ℝ) * N) + 1 := le_add_of_nonneg_left (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (show (2 : ℕ) ≤ 4 by decide))
    (by positivity)

private theorem pattern_exists_measure_box_weight_ge_le (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hW : AssumptionW 1 G) (η : ℝ) (hη : 0 < η) (N r : ℕ) :
    ∃ Θ₀ : ℝ, ∀ Θ : ℝ, Θ₀ ≤ Θ →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
        ∀ s : Vertex 1,
          P {ω | Θ ≤ ∑ᶠ e ∈ edgesIn (patBox N r s), (ω e : ℝ)} ≤ ENNReal.ofReal η := by
  obtain ⟨C, c, hC, hc, htail⟩ := measure_sum_weight_gt_le G hW.1
  have ht := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id))).const_mul C
  rw [mul_zero] at ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
  let t' := max t 0
  refine ⟨C * ((2 * ((r : ℝ) * N) + 1)^4) + t' + 1, ?_⟩
  intro Θ hΘ P _ hP s
  let S := (finite_edgesIn_patBox N r s).toFinset
  have hS : (S.card : ℝ) ≤ (2 * ((r : ℝ) * N) + 1)^4 := by
    exact_mod_cast pattern_edgesIn_patBox_card_le N r s
  have hcut : C * S.card + t' < Θ := by
    linarith only [mul_le_mul_of_nonneg_left hS hC.le, hΘ]
  have hsub : {ω : Config 1 | Θ ≤ ∑ᶠ e ∈ edgesIn (patBox N r s), (ω e : ℝ)} ⊆
      {ω | C * S.card + t' < ∑ e ∈ S, (ω e : ℝ)} := by
    intro ω hω
    change Θ ≤ ∑ᶠ e ∈ edgesIn (patBox N r s), (ω e : ℝ) at hω
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_edgesIn_patBox N r s)] at hω
    exact hcut.trans_le hω
  refine (measure_mono hsub).trans ((htail P hP S t' (le_max_right _ _)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (ht t' (le_max_left _ _)).le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Nat.cast_nonneg _)) hc.le))) hC.le

theorem tendsto_measure_not_isTypicalBoxU (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hW : AssumptionW 1 G) (δ D : ℝ) (hδ : 0 < δ) (hD : 0 < D)
    (h121 : ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
      ∀ u w : Vertex 1, P {ω | ∃ γ : (latticeGraph 1).Walk u w,
        (walkCost ω γ : ℝ) ≤ ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(D * (l1Dist u w : ℝ)))))
    (r₁ r₂ : ℕ) (h12 : r₁ < r₂) :
    ∃ (a : ℝ) (r₃ : ℕ), 0 < a ∧ r₂ < r₃ ∧ ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ Θ₀ : ℝ, ∀ Θ : ℝ, Θ₀ ≤ Θ →
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G → ∀ s : Vertex 1,
          P {ω | ¬ IsTypicalBoxU (minWeight G) δ a Θ N r₁ r₂ r₃ s ω} ≤ ENNReal.ofReal η := by
  obtain ⟨B, c, hB, hc, hreach⟩ := pattern_measure_not_reachable_le G hW
  let a := B * (r₂ : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hmin : 0 < (minWeight G : ℝ) + δ := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hδ
  let r₃ := max (r₂ + 1) ⌈4 * a / ((minWeight G : ℝ) + δ)⌉₊
  have h23 : r₂ < r₃ := Nat.lt_of_succ_le (le_max_left _ _)
  have hgap : 4 * a ≤ ((minWeight G : ℝ) + δ) * r₃ := by
    have hceil : 4 * a / ((minWeight G : ℝ) + δ) ≤ (r₃ : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (le_max_right (r₂ + 1) ⌈4 * a / ((minWeight G : ℝ) + δ)⌉₊))
    exact (div_le_iff₀ hmin).mp hceil |>.trans_eq (mul_comm _ _)
  refine ⟨a, r₃, ha, h23, fun η hη => ?_⟩
  have hthird : 0 < η / 3 := by positivity
  obtain ⟨M, _, hM⟩ := pattern_eventually_box_poly_mul_exp_le r₂ hB.le hc hthird
  obtain ⟨L, _, hL⟩ := pattern_eventually_box_poly_mul_exp_le r₃ zero_le_one hD hthird
  refine ⟨max M L, fun N hN => ?_⟩
  obtain ⟨Θ₀, hweight⟩ := pattern_exists_measure_box_weight_ge_le G hW (η / 3) hthird N r₂
  refine ⟨Θ₀, fun Θ hΘ P _ hP s => ?_⟩
  let E : Set (Config 1) := {ω | ∃ w ∈ patBox N r₂ s, ¬ ∃ γ : (latticeGraph 1).Walk (N • s) w,
    WalkIn (patBox N r₃ s) γ ∧ (walkCost ω γ : ℝ) ≤ a * N}
  let H : Set (Config 1) := {ω | ∃ u ∈ patBox N r₃ s, ∃ w ∈ patBox N r₃ s,
    (r₂ - r₁) * N ≤ l1Dist u w ∧ ∃ γ : (latticeGraph 1).Walk u w,
      (walkCost ω γ : ℝ) ≤ ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ)}
  let W : Set (Config 1) := {ω | Θ ≤ ∑ᶠ e ∈ edgesIn (patBox N r₂ s), (ω e : ℝ)}
  have hk : N ≤ (r₂ - r₁) * N := by
    simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ r₂ - r₁ by omega)
  have hE : P E ≤ ENNReal.ofReal (η / 3) :=
    (hreach P hP N r₂ r₃ h23.le s).trans
      (ENNReal.ofReal_le_ofReal (hM N ((le_max_left _ _).trans hN)))
  have hH : P H ≤ ENNReal.ofReal (η / 3) := by
    refine (pattern_measure_exists_cheap_box_walk_le G δ D hD h121 P hP N r₃ _ hk s).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_mul] using hL N ((le_max_right _ _).trans hN)
  have hsub : {ω | ¬ IsTypicalBoxU (minWeight G) δ a Θ N r₁ r₂ r₃ s ω} ⊆ E ∪ H ∪ W := by
    intro ω hbad
    by_contra hgood
    rw [mem_union, not_or, mem_union, not_or] at hgood
    obtain ⟨⟨hEω, hHω⟩, hWω⟩ := hgood
    have hlong (u : Vertex 1) (hu : u ∈ patBox N r₃ s) (w : Vertex 1) (hw : w ∈ patBox N r₃ s)
        (hd : (r₂ - r₁) * N ≤ l1Dist u w) (γ : (latticeGraph 1).Walk u w) :
        ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ) ≤ walkCost ω γ :=
      le_of_not_ge (fun h => hHω ⟨u, hu, w, hw, hd, γ, h⟩)
    apply hbad
    refine ⟨fun w hw => not_not.mp (fun h => hEω ⟨w, hw, h⟩), ?_,
      fun u hu w hw hd γ _ => hlong u hu w hw hd γ, lt_of_not_ge hWω⟩
    intro w hw γ _
    have hd : l1Dist (N • s) w = r₃ * N := (l1Dist_comm _ _).trans hw
    have hr : r₂ - r₁ ≤ r₃ := (Nat.sub_le ..).trans h23.le
    have hcost := hlong (N • s) (by simp [patBox]) w hw.le
      (hd ▸ Nat.mul_le_mul_right N hr) γ
    refine le_trans ?_ hcost
    rw [hd, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hE hH))
    (hweight Θ hΘ P hP s)).trans_eq ?_
  rw [← ENNReal.ofReal_add hthird.le hthird.le,
    ← ENNReal.ofReal_add (add_nonneg hthird.le hthird.le) hthird.le]
  congr 1
  ring

end FPPCurvature
