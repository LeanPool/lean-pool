/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! Locating segments of a layered walk in intervals of whole layers (pl:3710–3718). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem compact_dart_columns {L : ℕ} (hL : 1 ≤ L) (d : (latticeGraph 1).Dart)
    (hn : ¬ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩) :
    let i := layerOf L ⟨d.edge, d.edge_mem⟩
    (i * L ≤ d.fst.1 ∧ d.fst.1 ≤ (i + 1) * L) ∧
      (i * L ≤ d.snd.1 ∧ d.snd.1 ≤ (i + 1) * L) := by
  let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
  have he := (inLayer_iff_mem_stripEdgeSet hL (layerOf L e) e).mp ⟨hn, rfl⟩
  exact ⟨he.1 _ (Sym2.mem_mk_left _ _), he.1 _ (Sym2.mem_mk_right _ _)⟩

/-- All visits lie in the time range of the layers of a nonempty walk. -/
theorem compact_walk_columns {L : ℕ} (hL : 1 ≤ L) {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π) (hne : ¬π.Nil) :
    ∀ v ∈ π.support, a * L ≤ v.1 ∧ v.1 ≤ b * L := by
  intro v hv
  obtain ⟨e, he, hv'⟩ := (π.mem_support_iff_exists_mem_edges_of_not_nil hne).mp hv
  rw [Walk.edges_eq_map_darts, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  obtain ⟨hn, ha, hb⟩ := hπ.1 d hd
  have hL' : 0 ≤ (L : ℤ) := by positivity
  have hlo := mul_le_mul_of_nonneg_right ha hL'
  have hhi := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hb) hL'
  obtain ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ := compact_dart_columns hL d hn
  change v ∈ s(d.fst, d.snd) at hv'
  rcases Sym2.mem_iff.mp hv' with rfl | rfl
  · exact ⟨hlo.trans hx₁, hx₂.trans hhi⟩
  · exact ⟨hlo.trans hy₁, hy₂.trans hhi⟩

/-- The used layers start and end within one layer length of the endpoint columns. -/
theorem compact_tight_layers {L : ℕ} (hL : 1 ≤ L) {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π) (hne : ¬π.Nil) :
    ∃ i j : ℤ, i < j ∧ IsLayeredWalk L i j π ∧
      x.1 - L ≤ i * L ∧ j * L ≤ y.1 + L := by
  have hp : π.darts ≠ [] := by
    intro he
    apply hne
    rw [← Walk.length_eq_zero_iff, ← Walk.length_darts, he]
    rfl
  have hpLen : 0 < π.darts.length := List.length_pos_iff.mpr hp
  have lastLt : π.darts.length - 1 < π.darts.length := by omega
  let first := π.darts[0]
  let last := π.darts[π.darts.length - 1]
  let k := fun d : (latticeGraph 1).Dart => layerOf L ⟨d.edge, d.edge_mem⟩
  have hpair := List.pairwise_map.mp hπ.2
  have hf : first ∈ π.darts := List.getElem_mem hpLen
  have hl : last ∈ π.darts := List.getElem_mem lastLt
  have hmin (d : (latticeGraph 1).Dart) (hd : d ∈ π.darts) : k first ≤ k d := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    by_cases hz : 0 < i
    · exact List.pairwise_iff_getElem.mp hpair 0 i hpLen hi hz
    · have he : i = 0 := by omega
      subst i
      exact le_rfl
  have hmax (d : (latticeGraph 1).Dart) (hd : d ∈ π.darts) : k d ≤ k last := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    by_cases he : i = π.darts.length - 1
    · subst i
      exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair i _ hi lastLt (by omega)
  have hfirst : first.fst = x := by
    dsimp only [first]
    rw [Walk.darts_getElem_eq_getVert]
    exact π.getVert_zero
  have hlast : last.snd = y := by
    dsimp only [last]
    rw [Walk.darts_getElem_eq_getVert]
    apply π.getVert_of_length_le
    rw [Walk.length_darts] at hpLen ⊢
    omega
  have hstart : x.1 ≤ (k first + 1) * L := hfirst ▸
    (compact_dart_columns hL first (hπ.1 first hf).1).1.2
  have hend : k last * L ≤ y.1 := hlast ▸
    (compact_dart_columns hL last (hπ.1 last hl).1).2.1
  refine ⟨k first, k last + 1, by have := hmin last hl; omega,
    ⟨fun d hd => ⟨(hπ.1 d hd).1, hmin d hd, Int.lt_add_one_iff.mpr (hmax d hd)⟩, hπ.2⟩,
    ?_, ?_⟩
  · rw [add_mul, one_mul] at hstart
    omega
  · rw [add_mul, one_mul]
    omega

/-- Taking a consecutive range of darts preserves membership in the layers. -/
theorem compact_layered_take_drop {L : ℕ} {a b : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L a b π) (i n : ℕ) :
    IsLayeredWalk L a b ((π.drop i).take n) := by
  have hd : ((π.drop i).take n).darts.Sublist π.darts := by
    rw [Walk.darts_take, Walk.darts_drop]
    exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  exact ⟨fun d h => hπ.1 d (hd.subset h), hπ.2.sublist (hd.map _)⟩

/-- The indexed reduced cost agrees with the reduced cost of the corresponding walk. -/
theorem compact_segmentReduced_eq (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) {i j : ℕ} (hij : i ≤ j) :
    segmentReduced μ t ω π i j =
      reducedCost μ t (deriv (slopeCost μ) t) ω ((π.drop i).take (j - i)) := by
  simp only [segmentReduced, segmentCost, reducedCost, walkCost, Walk.darts_take, Walk.darts_drop,
    Walk.drop_getVert, Nat.add_sub_of_le hij]
  congr 1
  generalize ((π.darts.drop i).take (j - i)) = ds
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, NNReal.coe_add, ih]

private theorem compact_reducedCost_append (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y z : Vertex 1} (π₁ : (latticeGraph 1).Walk x y) (π₂ : (latticeGraph 1).Walk y z) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (π₁.append π₂) =
      reducedCost μ t (deriv (slopeCost μ) t) ω π₁ +
        reducedCost μ t (deriv (slopeCost μ) t) ω π₂ := by
  simp only [reducedCost, CurvatureVariance.Infra.FPP.walkCost_append, NNReal.coe_add, tangentLine,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

/-- Partition the total reduced cost into the prefix, indexed segment, and suffix. -/
theorem compact_reducedCost_split (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) {i j : ℕ} (hij : i ≤ j) :
    reducedCost μ t (deriv (slopeCost μ) t) ω π =
      reducedCost μ t (deriv (slopeCost μ) t) ω (π.take i) +
        segmentReduced μ t ω π i j +
        reducedCost μ t (deriv (slopeCost μ) t) ω (π.drop j) := by
  conv_lhs => rw [← π.append_take_drop_eq i, ← (π.drop i).append_take_drop_eq (j - i)]
  rw [compact_segmentReduced_eq _ _ _ _ hij, compact_reducedCost_append,
    compact_reducedCost_append, add_assoc]
  simp only [reducedCost, walkCost, Walk.darts_drop, List.drop_drop, Nat.add_sub_of_le hij,
    Walk.drop_getVert]

end FPPCurvature
