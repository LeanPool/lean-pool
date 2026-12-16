/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Ordinary passage, horizontal comparison, and vertical translations of layered profiles. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

theorem passageTime_le_layeredTime (L : ℕ) (i j : ℤ) (ω : Config 1) (y w : ℤ) :
    (passageTime ω (cutSite L i y) (cutSite L j w) : ℝ≥0∞) ≤ layeredTime L i j ω y w :=
  le_iInf₂ fun p _ => ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω p)

theorem layeredProfile_ge_tilted_passageTime {L m : ℕ} (q : ℝ) (ω : Config 1) (y w : ℤ) :
    (((passageTime ω (cutSite L 0 y) (cutSite L m w) : ℝ) - q * ((w : ℝ) - y) : ℝ) : EReal) ≤
      (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal) := by
  rw [sub_eq_add_neg, EReal.coe_add]
  apply add_le_add_left
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (passageTime_le_layeredTime L 0 m ω y w)

private theorem layer_exists_east_path {L : ℕ} (hL : 0 < (L : ℤ)) (y : ℤ) (n : ℕ) (x : ℤ) :
    ∃ p : (latticeGraph 1).Walk (vtx x y) (vtx (x + n) y),
      (∀ z ∈ p.support, x ≤ z.1) ∧ p.IsPath ∧ p.length = n ∧
      (∀ d ∈ p.darts, ¬ IsVerticalEdge ⟨d.edge, d.edge_mem⟩ ∧
        x ≤ edgeColumn ⟨d.edge, d.edge_mem⟩ ∧ edgeColumn ⟨d.edge, d.edge_mem⟩ < x + n) ∧
      (p.darts.map (fun d => layerOf L ⟨d.edge, d.edge_mem⟩)).Pairwise (· ≤ ·) := by
  induction n generalizing x with
  | zero =>
    rw [show x + ((0 : ℕ) : ℤ) = x by omega]
    exact ⟨Walk.nil, by simp [vtx]⟩
  | succ n ih =>
    obtain ⟨p, hsupp, hpath, hlen, hp, hsorted⟩ := ih (x + 1)
    have hadj : (latticeGraph 1).Adj (vtx x y) (vtx (x + 1) y) := by
      apply latticeGraph_adj.mpr
      left
      exact Prod.ext rfl (funext fun _ => (add_zero y).symm)
    have hend : x + 1 + (n : ℤ) = x + (↑(n + 1) : ℤ) := by omega
    let d : (latticeGraph 1).Dart := ⟨(vtx x y, vtx (x + 1) y), hadj⟩
    have hc : edgeColumn ⟨d.edge, d.edge_mem⟩ = x := by
      change min x (x + 1) = x
      exact min_eq_left (by omega)
    have hh : ¬ IsVerticalEdge ⟨d.edge, d.edge_mem⟩ := by
      change x ≠ x + 1
      omega
    refine ⟨(Walk.cons hadj p).copy rfl (congrArg (fun z => vtx z y) hend), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Walk.support_copy, Walk.support_cons, List.mem_cons]
      rintro z (rfl | hz)
      · exact le_rfl
      · exact (show x ≤ x + 1 by omega).trans (hsupp z hz)
    · rw [Walk.isPath_def, Walk.support_copy, Walk.support_cons, List.nodup_cons]
      refine ⟨fun hz => ?_, (Walk.isPath_def p).mp hpath⟩
      have h := hsupp _ hz
      change x + 1 ≤ x at h
      omega
    · simp only [Walk.length_copy, Walk.length_cons, hlen]
    · simp only [Walk.darts_copy, Walk.darts_cons, List.mem_cons]
      rintro e (rfl | he)
      · change ¬ IsVerticalEdge ⟨d.edge, d.edge_mem⟩ ∧
          x ≤ edgeColumn ⟨d.edge, d.edge_mem⟩ ∧
          edgeColumn ⟨d.edge, d.edge_mem⟩ < x + (↑(n + 1) : ℤ)
        exact ⟨hh, hc.ge, hc.trans_lt (by omega)⟩
      · obtain ⟨hv, hlo, hhi⟩ := hp e he
        exact ⟨hv, (show x ≤ x + 1 by omega).trans hlo, hend ▸ hhi⟩
    · simp only [Walk.darts_copy, Walk.darts_cons, List.map_cons, List.pairwise_cons]
      refine ⟨?_, hsorted⟩
      rintro c hc'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc'
      change edgeColumn ⟨d.edge, d.edge_mem⟩ / (L : ℤ) ≤
        edgeColumn ⟨e.edge, e.edge_mem⟩ / (L : ℤ)
      rw [hc]
      exact Int.ediv_le_ediv hL ((show x ≤ x + 1 by omega).trans (hp e he).2.1)

/-- The horizontal path through all the layers gives a deterministic upper comparison. -/
theorem exists_layeredProfile_le_horizontal_cost {L m : ℕ} (hL : 1 ≤ L) (q : ℝ) (y : ℤ) :
    ∃ p : (latticeGraph 1).Walk (cutSite L 0 y) (cutSite L m y),
      p.IsTrail ∧ p.length = m * L ∧ ∀ ω : Config 1,
        layeredProfile L m q ω y ≤ ((walkCost ω p : ℝ) : EReal) := by
  have hL' : 0 < (L : ℤ) := by omega
  obtain ⟨p, _, hpath, hlen, hp, hsorted⟩ := layer_exists_east_path hL' y (m * L) 0
  have hwalk : IsLayeredWalk L 0 m p := by
    refine ⟨fun d hd => ?_, hsorted⟩
    obtain ⟨hv, hlo, hhi⟩ := hp d hd
    refine ⟨fun hj => hv hj.1, Int.ediv_nonneg hlo hL'.le, ?_⟩
    exact (Int.ediv_lt_iff_lt_mul hL').mpr (by simpa only [zero_add, Nat.cast_mul] using hhi)
  have hstart : vtx 0 y = cutSite L 0 y := by simp only [cutSite, zero_mul]
  have hend : vtx (0 + (↑(m * L) : ℤ)) y = cutSite L m y := by
    simp only [cutSite, zero_add, Nat.cast_mul]
  let p' := p.copy hstart hend
  have hwalk' : IsLayeredWalk L 0 m p' := by
    simpa only [p', IsLayeredWalk, Walk.darts_copy] using hwalk
  have hp' : p'.IsPath := by simpa only [Walk.isPath_def, p', Walk.support_copy] using hpath
  refine ⟨p', hp'.isTrail, by simpa only [p', Walk.length_copy] using hlen, fun ω => ?_⟩
  have ht : layeredTime L 0 m ω y y ≤ (walkCost ω p' : ℝ≥0∞) := iInf₂_le p' hwalk'
  refine (iInf_le _ y).trans ?_
  simpa only [sub_self, mul_zero, neg_zero, EReal.coe_zero, add_zero, EReal.coe_nnreal_eq_coe_real]
    using EReal.coe_ennreal_le_coe_ennreal_iff.mpr ht

theorem layeredProfile_map_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) {L m : ℕ} (hL : 1 ≤ L) (q : ℝ) (y₀ : ℤ) :
    P.map (fun ω (y : ℤ) => (layeredProfile L m q ω (y + y₀)).toReal) =
      P.map (fun ω (y : ℤ) => (layeredProfile L m q ω y).toReal) := by
  let T := translate (vtx 0 y₀)
  let G := fun (ω : Config 1) (y : ℤ) => (layeredProfile L m q ω y).toReal
  have hT : MeasurePreserving T P P := IsIIDWeights.measurePreserving_translate hP _
  have hG : Measurable G :=
    measurable_pi_iff.mpr fun y => (measurable_layeredProfile L m q y).ereal_toReal
  have htranslate (ω : Config 1) (y : ℤ) :
      layeredProfile L m q ω (y + y₀) = layeredProfile L m q (T ω) y := by
    unfold layeredProfile
    rw [← (Equiv.addRight y₀).iInf_comp]
    congr 1
    funext w
    change (layeredTime L 0 m ω (y + y₀) (w + y₀) : EReal) +
        ((-(q * (((w + y₀ : ℤ) : ℝ) - ((y + y₀ : ℤ) : ℝ))) : ℝ) : EReal) = _
    have ht := layeredTime_translate hL 0 m 0 y₀ y w ω
    simp only [add_zero, zero_mul] at ht
    rw [ht, Int.cast_add, Int.cast_add, add_sub_add_right_eq_sub]
  have hcomp : (fun ω (y : ℤ) => (layeredProfile L m q ω (y + y₀)).toReal) = G ∘ T := by
    funext ω y
    exact congrArg EReal.toReal (htranslate ω y)
  rw [hcomp, ← Measure.map_map hG hT.measurable, hT.map_eq]

end FPPCurvature
