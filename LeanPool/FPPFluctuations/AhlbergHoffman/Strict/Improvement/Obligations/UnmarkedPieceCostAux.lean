/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks

/-!
# Helpers for `unmarkedPieceCost`

The slice `(γ.drop i).take (j - i)` of a lattice walk `γ` is a walk between the vertices of `γ` at
the indices `i` and `j`, with
support the vertices at the indices `i, …, j` and darts the darts `i, …, j - 1`. If all those
vertices lie in a window, the slice is a
walk confined to the bonds of the window, and its cost is `segmentCost γ i j`.
-/

@[expose] public section

open AhlbergHoffman SimpleGraph

namespace AhlbergHoffman.Strict.Improvement.UnmarkedPieceCostAux

/-- The vertex of a walk at an index below the length of its support is the entry of the support
list.
-/
theorem getVert_eq_getD {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (k : ℕ) (hk : k < γ.support.length) :
    γ.getVert k = γ.support.getD k s₀ := by
  have hk' : k ≤ γ.length := by
    have := γ.length_support
    omega
  rw [γ.getVert_eq_support_getElem hk']
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- The slice of a walk between the vertex indices `i ≤ j`, with the endpoints prescribed up to
equality, is a walk with the support
`(γ.support.drop i).take (j - i + 1)` and the darts `(γ.darts.drop i).take (j - i)`. -/
theorem slice_exists {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ) (hij : i ≤ j) (hj : j <
γ.support.length) :
    ∃ γ' : grid.Walk (γ.support.getD i s₀) (γ.support.getD j s₀),
      γ'.support = (γ.support.drop i).take (j - i + 1) ∧ γ'.darts = (γ.darts.drop i).take (j - i) :=
      by
  have hlen : i ⊓ γ.length = i := by
    have := γ.length_support
    omega
  have h1 : (γ.drop i).getVert 0 = γ.support.getD i s₀ := by
    rw [Walk.drop_getVert, Nat.add_zero, getVert_eq_getD γ i (by omega)]
  have h2 : (γ.drop i).getVert (j - i) = γ.support.getD j s₀ := by
    rw [Walk.drop_getVert, getVert_eq_getD γ (i + (j - i)) (by omega)]
    congr 2
    omega
  refine ⟨((γ.drop i).take (j - i)).copy (by simpa using h1) h2, ?_, ?_⟩
  · simp [Walk.support_take, Walk.drop_support_eq_support_drop_min, hlen]
  · simp [Walk.darts_take, Walk.darts_drop]

/-- Every vertex of a walk whose support is the list of the vertices of `γ` at the indices `i, …, j`
is the vertex of `γ` at an
index between `i` and `j`. -/
theorem mem_of_support_eq {s₀ s₁ a b : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (γ' : grid.Walk a b) (i j : ℕ)
    (hij : i ≤ j) (hj : j < γ.support.length) (hs : γ'.support = (γ.support.drop i).take (j - i +
    1)) (v : ℤ × ℤ)
    (hv : v ∈ γ'.support) : ∃ k, i ≤ k ∧ k ≤ j ∧ v = γ.support.getD k s₀ := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
  have hm2 : m < j - i + 1 := by
    have := hm
    rw [hs, List.length_take] at this
    omega
  have hlen : i + m < γ.support.length := by
    have := hm
    rw [hs, List.length_take, List.length_drop] at this
    omega
  refine ⟨i + m, by omega, by omega, ?_⟩
  rw [List.getElem_of_eq hs, List.getElem_take, List.getElem_drop]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]

/-- The cost of a walk with the darts of a slice is the cost of the slice. -/
theorem walkCost_eq_segmentCost (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ) {a b :
ℤ × ℤ}
    (γ' : grid.Walk a b) (hd : γ'.darts = (γ.darts.drop i).take (j - i)) :
    (walkCost ω γ' : ℝ) = segmentCost ω γ i j := by
  simp [walkCost, segmentCost, hd, NNReal.coe_list_sum, List.map_map, Function.comp_def]

/-- A walk whose support lists vertices of the window lies in the bonds of the window. -/
theorem darts_mem_of_support {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n : ℕ+) (CK : ℕ)
(z₀ : ℤ × ℤ)
    {a b : ℤ × ℤ} (γ' : grid.Walk a b) (hw : ∀ v ∈ γ'.support, inWindow g n CK z₀ v) :
    ∀ d ∈ γ'.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ windowEdges g n CK z₀ := by
  intro d hd v hv
  have hv' : v ∈ (d.edge : Sym2 (ℤ × ℤ)) := hv
  rw [SimpleGraph.Dart.edge, Sym2.mem_iff] at hv'
  rcases hv' with rfl | rfl
  · exact hw _ (γ'.dart_fst_mem_support_of_mem_darts hd)
  · exact hw _ (γ'.dart_snd_mem_support_of_mem_darts hd)

end AhlbergHoffman.Strict.Improvement.UnmarkedPieceCostAux
