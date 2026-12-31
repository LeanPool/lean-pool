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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Box.Passage
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Box.Union
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime

/-! Typicality for bounded-case boxes with local walk witnesses (J1:1252–1256 and J1:1395–1421). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem pattern_measure_exists_cheap_long_path_le (G : Measure ℝ≥0)
    {a b C : ℝ} (hb : 0 < b) (hC : 0 < C)
    (htail : ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
      ∀ (x : Vertex 1) (l : ℕ),
        P {ω | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧ l ≤ γ.length ∧
            (walkCost ω γ : ℝ) ≤ a * γ.length} ≤ ENNReal.ofReal (C * Real.exp (-(b * l))))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P G)
    (N r l : ℕ) (hl : N ≤ l) (s : Vertex 1) :
    P {ω | ∃ x ∈ patBox N r s, ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y),
        γ.IsPath ∧ l ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length} ≤
      ENNReal.ofReal ((2 * ((r : ℝ) * N) + 1)^4 * (C * Real.exp (-(b * N)))) := by
  let E (x : Vertex 1) := {ω : Config 1 | ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y),
    γ.IsPath ∧ l ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  have hE (x : Vertex 1) : P (E x) ≤ ENNReal.ofReal (C * Real.exp (-(b * N))) := by
    refine (htail P hP x l).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hb.le))) hC.le
  refine (pattern_measure_box_union_le P N r s E (fun x _ => hE x)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hbase : 1 ≤ 2 * ((r : ℝ) * N) + 1 := le_add_of_nonneg_left (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (show (2 : ℕ) ≤ 4 by decide))
    (by positivity)

theorem tendsto_measure_not_isTypicalBox (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hW : AssumptionW 1 G) (δ D : ℝ) (_hδ : 0 < δ) (hD : 0 < D)
    (h121 : ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
      ∀ u w : Vertex 1, P {ω | ∃ γ : (latticeGraph 1).Walk u w,
        (walkCost ω γ : ℝ) ≤ ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(D * (l1Dist u w : ℝ)))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ r₃ r₄ : ℕ, 1 ≤ r₃ → K * r₃ ≤ r₄ →
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
        ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ s : Vertex 1,
          P {ω | ¬ IsTypicalBox μ (minWeight G) δ ε N r₃ r₄ s ω} ≤ ENNReal.ofReal η := by
  obtain ⟨a, b, C, ha, hb, hC, htail⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le G hW.2
  obtain ⟨B, hB, hnorm⟩ := locTest_timeConstant_le G hW
  let J := ⌈(2 * B + 1) / a⌉₊ + 1
  have hJ : 1 ≤ J := by dsimp [J]; omega
  have hcoef : 2 * B + 1 ≤ a * J := by
    have hceil : (2 * B + 1) / a ≤ (J : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (Nat.le_succ ⌈(2 * B + 1) / a⌉₊))
    exact ((div_le_iff₀ ha).mp hceil).trans_eq (mul_comm _ _)
  refine ⟨J + 1, Nat.succ_pos _, fun r₃ r₄ hr h34 η hη => ?_⟩
  have hthird : 0 < η / 3 := by positivity
  obtain ⟨L, _, hL⟩ := pattern_eventually_box_poly_mul_exp_le r₄ zero_le_one hD hthird
  obtain ⟨M, _, hM⟩ := pattern_eventually_box_poly_mul_exp_le r₃ hC.le hb hthird
  obtain ⟨Q, hQ⟩ := pattern_eventually_measure_inaccurate_passage_le G hW r₃ hr _ hthird
  refine ⟨max (max L M) Q, fun N hN P _ hP μ hμ s => ?_⟩
  let l := J * (r₃ * N)
  have hl : N ≤ l := by
    calc
      N = 1 * (1 * N) := by simp
      _ ≤ J * (r₃ * N) := Nat.mul_le_mul hJ (Nat.mul_le_mul_right _ hr)
  have hrN : N ≤ r₃ * N := by simpa only [one_mul] using Nat.mul_le_mul_right N hr
  have houter : l + r₃ * N ≤ r₄ * N := by
    calc
      _ = ((J + 1) * r₃) * N := by dsimp [l]; ring
      _ ≤ _ := Nat.mul_le_mul_right N h34
  let H : Set (Config 1) := {ω | ∃ u ∈ patBox N r₄ s, ∃ w ∈ patBox N r₄ s, N ≤ l1Dist u w ∧
    ∃ γ : (latticeGraph 1).Walk u w,
      (walkCost ω γ : ℝ) ≤ ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ)}
  let E : Set (Config 1) := {ω | ∃ u ∈ patBox N r₃ s, ∃ w ∈ patBox N r₃ s,
    (N : ℝ) < |(passageTime ω u w : ℝ) - μ.val (point w - point u)|}
  let W : Set (Config 1) := {ω | ∃ u ∈ patBox N r₃ s,
    ∃ (w : Vertex 1) (γ : (latticeGraph 1).Walk u w), γ.IsPath ∧ l ≤ γ.length ∧
      (walkCost ω γ : ℝ) ≤ a * γ.length}
  have hH : P H ≤ ENNReal.ofReal (η / 3) := by
    refine (pattern_measure_exists_cheap_box_walk_le G δ D hD h121 P hP N r₄ N le_rfl s).trans ?_
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [one_mul] using hL N ((le_max_left L M).trans ((le_max_left _ _).trans hN)))
  have hE : P E ≤ ENNReal.ofReal (η / 3) :=
    hQ N ((le_max_right _ _).trans hN) P hP μ hμ s
  have hW' : P W ≤ ENNReal.ofReal (η / 3) :=
    (pattern_measure_exists_cheap_long_path_le G hb hC htail P hP N r₃ l hl s).trans
      (ENNReal.ofReal_le_ofReal (hM N ((le_max_right L M).trans ((le_max_left _ _).trans hN))))
  have hsub : {ω | ¬ IsTypicalBox μ (minWeight G) δ ε N r₃ r₄ s ω} ≤ᵐ[P] H ∪ E ∪ W := by
    filter_upwards [CurvatureVariance.ae_exists_isPath_walkCost_eq_passageTime le_rfl G hW.2 P hP]
      with ω hgeo hbad
    by_contra hgood
    rw [mem_union, not_or, mem_union, not_or] at hgood
    obtain ⟨⟨hHω, hEω⟩, hWω⟩ := hgood
    apply hbad
    refine ⟨fun u hu w hw hd γ _ => le_of_not_ge (fun h => hHω ⟨u, hu, w, hw, hd, γ, h⟩), ?_⟩
    intro u hu w hw
    have harr := abs_le.mp (le_of_not_gt (fun h => hEω ⟨u, hu, w, hw, h⟩))
    have hμ₀ : 0 ≤ μ.val (point w - point u) := apply_nonneg _ _
    have hεμ := mul_nonneg hε.le hμ₀
    refine ⟨?_, ?_⟩
    · intro γ _
      have hcost : (passageTime ω u w : ℝ) ≤ walkCost ω γ := by
        exact_mod_cast passageTime_le_walkCost ω γ
      linarith only [harr.1, hεμ, hcost]
    · obtain ⟨γ, hp, hcost⟩ := hgeo u w
      have hupper : (walkCost ω γ : ℝ) ≤ μ.val (point w - point u) + N := by
        rw [hcost]
        linarith only [harr.2]
      have htime : (walkCost ω γ : ℝ) ≤ a * l := by
        have hdist := pattern_norm_sub_le_of_mem_patBox hu hw
        have hμ := hnorm P hP μ hμ u w
        calc
          _ ≤ μ.val (point w - point u) + N := hupper
          _ ≤ B * (2 * (r₃ : ℝ) * N) + N :=
            add_le_add (hμ.trans (mul_le_mul_of_nonneg_left hdist hB.le)) le_rfl
          _ ≤ (2 * B + 1) * ((r₃ : ℝ) * N) := by
            have ht : (N : ℝ) ≤ (r₃ : ℝ) * N := by exact_mod_cast hrN
            linarith only [ht]
          _ ≤ (a * J) * ((r₃ : ℝ) * N) := mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = a * l := by dsimp [l]; push_cast; ring
      have hshort : γ.length ≤ l := by
        apply le_of_not_gt
        intro hlong
        exact hWω ⟨u, hu, w, γ, hp, hlong.le, htime.trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hlong.le) ha.le)⟩
      refine ⟨γ, ?_, by linarith only [hupper, hεμ]⟩
      intro z hz
      change l1Dist z (N • s) ≤ r₄ * N
      have hz' := pattern_l1Dist_le_length_of_mem γ hz
      have htri := l1Dist_triangle z u (N • s)
      rw [l1Dist_comm z u] at htri
      exact htri.trans ((Nat.add_le_add (hz'.trans hshort) hu).trans houter)
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hH hE)) hW').trans_eq ?_
  rw [← ENNReal.ofReal_add hthird.le hthird.le,
    ← ENNReal.ofReal_add (add_nonneg hthird.le hthird.le) hthird.le]
  congr 1
  ring

end FPPCurvature
