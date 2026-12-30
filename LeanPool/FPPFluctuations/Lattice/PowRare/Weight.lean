/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice

/-! The finite rectangle of edges read by the movement charge in power.tex, lines 381–387. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.Percolation

private def powRareEdgeCondition (n m : ℕ) (x : Vertex 1) (e : Edge 1) : Prop :=
  e ∈ stripEdgeSet 0 n ∧
    ∃ u v : Vertex 1, |u.1 - x.1| ≤ 3 ∧ |u.2 0 - x.2 0| ≤ (m : ℤ) + 3 ∧
      e.val = Sym2.mk u v

private def powRareDirectedEdge (u : Vertex 1) (d : Option (Fin 1) × Bool) : Edge 1 :=
  ⟨Sym2.mk u (u + unitStep d.1 d.2),
    (SimpleGraph.mem_edgeSet _).mpr (latticeGraph_adj_iff.mpr ⟨d.1, d.2, rfl⟩)⟩

private noncomputable def powRareWeightCandidates (m : ℕ) (x : Vertex 1) : Finset (Edge 1) :=
  ((Finset.Icc (x.1 - 3) (x.1 + 3) ×ˢ
    Finset.Icc (x.2 0 - m - 3) (x.2 0 + m + 3)) ×ˢ Finset.univ).image
      (fun p => powRareDirectedEdge (vtx p.1.1 p.1.2) p.2)

private noncomputable def powRareWeightEdges (n m : ℕ) (x : Vertex 1) : Finset (Edge 1) := by
  classical
  exact (powRareWeightCandidates m x).filter (powRareEdgeCondition n m x)

private theorem powRare_mem_weightEdges {n m : ℕ} {x : Vertex 1} {e : Edge 1} :
    e ∈ powRareWeightEdges n m x ↔ powRareEdgeCondition n m x e := by
  classical
  change e ∈ (powRareWeightCandidates m x).filter _ ↔ _
  rw [Finset.mem_filter]
  refine ⟨And.right, fun he => ⟨?_, he⟩⟩
  obtain ⟨_, u, v, hu, hv, huv⟩ := he
  have ha := e.property
  rw [huv, SimpleGraph.mem_edgeSet] at ha
  obtain ⟨k, b, rfl⟩ := latticeGraph_adj_iff.mp ha
  have heq : vtx u.1 (u.2 0) = u :=
    Prod.ext rfl (funext fun j => congrArg u.2 (Subsingleton.elim 0 j))
  apply Finset.mem_image.mpr
  refine ⟨((u.1, u.2 0), (k, b)), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_product]
    change (u.1 ∈ _ ∧ u.2 0 ∈ _) ∧ (k, b) ∈ Finset.univ
    obtain ⟨h₁, h₂⟩ := abs_le.mp hu
    obtain ⟨h₃, h₄⟩ := abs_le.mp hv
    exact ⟨⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _⟩
  · apply Subtype.ext
    change Sym2.mk (vtx u.1 (u.2 0)) (vtx u.1 (u.2 0) + unitStep k b) = e.val
    rw [heq, huv]

private theorem powRare_weightEdges_card (n m : ℕ) (x : Vertex 1) :
    (powRareWeightEdges n m x).card ≤ 28 * (2 * m + 7) := by
  classical
  calc
    _ ≤ (powRareWeightCandidates m x).card := Finset.card_filter_le _ _
    _ ≤ _ := by
      unfold powRareWeightCandidates
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        Fintype.card_option, Fintype.card_fin, Fintype.card_bool, Int.card_Icc, Int.card_Icc]
      have h₁ : x.1 + 3 + 1 - (x.1 - 3) = 7 := by omega
      have h₂ : x.2 0 + m + 3 + 1 - (x.2 0 - m - 3) = (2 * m + 7 : ℕ) := by
        push_cast
        omega
      rw [h₁, h₂, Int.toNat_natCast]
      norm_num
      omega

private theorem powRare_moveCharge_eq (n m : ℕ) (x : Vertex 1) (ω : Config 1) :
    powMoveCharge n m x ω = 10 + ∑ e ∈ powRareWeightEdges n m x, (ω e : ℝ) := by
  classical
  unfold powMoveCharge
  congr 1
  refine (tsum_eq_sum (s := powRareWeightEdges n m x) ?_).trans ?_
  · intro e he
    have hh : ¬powRareEdgeCondition n m x e := fun h => he (powRare_mem_weightEdges.mpr h)
    exact ite_eq_right hh
  · apply Finset.sum_congr rfl
    intro e he
    exact ite_eq_left (powRare_mem_weightEdges.mp he)

theorem powRare_measurable_moveCharge (n m : ℕ) (x : Vertex 1) :
    Measurable (powMoveCharge n m x) := by
  change Measurable (fun ω => powMoveCharge n m x ω)
  simp_rw [powRare_moveCharge_eq]
  exact measurable_const.add (Finset.measurable_sum _ fun e _ =>
    measurable_coe_nnreal_real.comp (measurable_pi_apply e))

theorem powRare_moveCharge_congr {n m : ℕ} {x : Vertex 1} {ω ξ : Config 1}
    (h : ∀ e ∈ corInternalEdges (corBox 0 x (m + 4)), ω e = ξ e) :
    powMoveCharge n m x ω = powMoveCharge n m x ξ := by
  rw [powRare_moveCharge_eq, powRare_moveCharge_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨_, u, v, hu, hv, huv⟩ := powRare_mem_weightEdges.mp he
  have ha := e.property
  rw [huv, SimpleGraph.mem_edgeSet] at ha
  have hadj := corRadius_eq_one_of_adj (k := 0) (by norm_num) ha
  have hub : u ∈ corBox 0 x (m + 3) := by
    rw [mem_corBox_iff]
    simp only [corColumn, zero_mul, add_zero]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hu
    obtain ⟨h₃, h₄⟩ := abs_le.mp hv
    push_cast
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hvb : v ∈ corBox 0 x (m + 4) := by
    have hr := corCoarse_radius_sub_le_add 0 x u v
    change corRadius 0 (u - x) ≤ m + 3 at hub
    change corRadius 0 (v - x) ≤ m + 4
    omega
  have hue : u ∈ corBox 0 x (m + 4) := corCoarse_box_mono (by omega) hub
  rw [h e (by
    intro z hz
    rw [huv] at hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hue
    · exact hvb)]

theorem powRare_measure_moveCharge (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∃ (L D d : ℝ), 1 ≤ L ∧ 0 < D ∧ 0 < d ∧
      ∀ n m : ℕ, ∀ x : Vertex 1, ∀ r : ℝ, L * (m + 1) ≤ r →
        P {ω | r / 2 < powMoveCharge n m x ω} ≤ ENNReal.ofReal (D * Real.exp (-(d * r))) := by
  obtain ⟨D, d, hD, hd, htail⟩ := measure_sum_weight_gt_le F hexp
  refine ⟨4 * (10 + 196 * D), D, d / 4, by linarith, hD, by positivity, ?_⟩
  intro n m x r hr
  let S := powRareWeightEdges n m x
  have hcard : (S.card : ℝ) ≤ 196 * (m + 1) := by
    exact_mod_cast ((powRare_weightEdges_card n m x).trans (show 28 * (2 * m + 7) ≤
      196 * (m + 1) by omega))
  have hr₄ : 10 + D * S.card ≤ r / 4 := by
    nlinarith only [hr, mul_le_mul_of_nonneg_left hcard hD.le,
      Nat.cast_nonneg (α := ℝ) m]
  have hpos : 0 ≤ r / 4 := le_trans (by positivity) hr₄
  refine (measure_mono (t := {ω | D * S.card + r / 4 < ∑ e ∈ S, (ω e : ℝ)}) ?_).trans ?_
  · intro ω hω
    change r / 2 < powMoveCharge n m x ω at hω
    rw [powRare_moveCharge_eq] at hω
    change D * S.card + r / 4 < ∑ e ∈ S, (ω e : ℝ)
    linarith only [hr₄, hω]
  · refine (htail P hP S (r / 4) hpos).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hD.le
    have hh := mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) S.card)
    nlinarith only [hh]

end FPPLattice
