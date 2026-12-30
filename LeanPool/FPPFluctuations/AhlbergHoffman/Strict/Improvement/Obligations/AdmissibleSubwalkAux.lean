/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links

/-!
# Helpers for `admissibleSubwalk`

The slice `(γ.drop i).take (i' - i)` of a lattice walk has the support `(γ.support.drop i).take (i'
- i + 1)`, so its vertices are
the vertices of `γ` at the indices `i, …, i'`, in order. This file proves the facts used to see that
such a slice is an
admissible crossing as soon as the vertex conditions hold, that its cost is the cost `segmentCost γ
i i'` of the slice, and that the
cost of a slice is additive.
-/

@[expose] public section

open AhlbergHoffman SimpleGraph

namespace AhlbergHoffman.Strict.Improvement.AdmissibleSubwalkAux

/-- The vertex of a walk at an index below the length of its support is the entry of the support
list.
-/
theorem getVert_eq_getD {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (k : ℕ) (hk : k < γ.support.length)
  (d : ℤ × ℤ) :
    γ.getVert k = γ.support.getD k d := by
  have hk' : k ≤ γ.length := by
    have := γ.length_support
    omega
  rw [γ.getVert_eq_support_getElem hk']
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- The slice of a walk between the vertex indices `i` and `i'`. -/
def slice {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i i' : ℕ) :
    grid.Walk (γ.getVert i) ((γ.drop i).getVert (i' - i)) :=
  (γ.drop i).take (i' - i)

/-- The support of the slice is the sublist of the vertices of `γ` at the indices `i, …, i'`. -/
theorem support_slice {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i i' : ℕ) (hii : i ≤ i')
    (hi' : i' < γ.support.length) :
    (slice γ i i').support = (γ.support.drop i).take (i' - i + 1) := by
  have hlen : i ⊓ γ.length = i := by
    have := γ.length_support
    omega
  simp [slice, Walk.support_take, Walk.drop_support_eq_support_drop_min, hlen]

/-- The end vertex of the slice is the vertex of `γ` at the index `i'`. -/
theorem getVert_slice {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i i' : ℕ) (hii : i ≤ i') :
    (γ.drop i).getVert (i' - i) = γ.getVert i' := by
  rw [Walk.drop_getVert]
  congr 1
  omega

/-- The slice of a walk between two vertex indices, with endpoints prescribed up to equality, has
the expected support and
darts. -/
theorem slice_exists {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i i' : ℕ) (hii : i ≤ i')
    (hi' : i' < γ.support.length) (a b : ℤ × ℤ) (ha : a = γ.support.getD i 0)
    (hb : b = γ.support.getD i' 0) :
    ∃ γ' : grid.Walk a b, γ'.support = (γ.support.drop i).take (i' - i + 1) ∧
      γ'.darts = (γ.darts.drop i).take (i' - i) := by
  have h1 : γ.getVert i = a := by
    rw [getVert_eq_getD γ i (by omega) 0, ha]
  have h2 : (γ.drop i).getVert (i' - i) = b := by
    rw [getVert_slice γ i i' hii, getVert_eq_getD γ i' hi' 0, hb]
  refine ⟨(slice γ i i').copy h1 h2, ?_, ?_⟩
  · rw [Walk.support_copy, support_slice γ i i' hii hi']
  · simp [slice, Walk.darts_take, Walk.darts_drop]

/-- The cost of a walk with the darts of a slice is the cost of the slice. -/
theorem walkCost_eq_segmentCost (ω : Config) {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (i i' : ℕ) {a b : ℤ ×
ℤ}
    (γ' : grid.Walk a b) (hd : γ'.darts = (γ.darts.drop i).take (i' - i)) :
    (walkCost ω γ' : ℝ) = segmentCost ω γ i i' := by
  simp [walkCost, segmentCost, hd, NNReal.coe_list_sum, List.map_map, Function.comp_def]

/-- The cost of the slices is additive. -/
theorem segmentCost_add (ω : Config) {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (i i' i'' : ℕ) (h1 : i ≤ i')
    (h2 : i' ≤ i'') :
    segmentCost ω γ i i'' = segmentCost ω γ i i' + segmentCost ω γ i' i'' := by
  unfold segmentCost
  have e : i'' - i = (i' - i) + (i'' - i') := by omega
  have e' : i + (i' - i) = i' := by omega
  rw [e, List.take_add, List.drop_drop, e', List.map_append, List.sum_append]

/-- The tilted excess of the slices is additive. -/
theorem segmentExcess_add (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {s₁ : ℤ × ℤ}
    (γ : grid.Walk 0 s₁) (i i' i'' : ℕ) (h1 : i ≤ i') (h2 : i' ≤ i'') :
    segmentExcess h n ω γ i i'' = segmentExcess h n ω γ i i' + segmentExcess h n ω γ i' i'' := by
  unfold segmentExcess
  rw [segmentCost_add ω γ i i' i'' h1 h2]
  have : toPlane (γ.support.getD i'' 0) - toPlane (γ.support.getD i 0) =
      (toPlane (γ.support.getD i' 0) - toPlane (γ.support.getD i 0)) +
        (toPlane (γ.support.getD i'' 0) - toPlane (γ.support.getD i' 0)) := by abel
  rw [this, map_add]
  ring

/-- The vertices of a walk whose support is the sublist of the vertices of `γ` at the indices `i, …,
i'`: the entry at the
index `m` is the vertex of `γ` at `i + m`, which is at most `i'`. -/
theorem getElem_of_support_eq {s₁ a b : ℤ × ℤ} (γ : grid.Walk 0 s₁) (γ' : grid.Walk a b) (i i' : ℕ)
    (hii : i ≤ i') (hi' : i' < γ.support.length)
    (hs : γ'.support = (γ.support.drop i).take (i' - i + 1)) (m : ℕ) (hm : m < γ'.support.length) :
    i + m ≤ i' ∧ γ'.support[m] = γ.support.getD (i + m) 0 := by
  have hm2 : m < (i' - i + 1) := by
    have := hm
    rw [hs, List.length_take] at this
    omega
  have hlen : i + m < γ.support.length := by
    have := hm
    rw [hs, List.length_take, List.length_drop] at this
    omega
  refine ⟨by omega, ?_⟩
  rw [List.getElem_of_eq hs, List.getElem_take, List.getElem_drop]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]

/-- Every vertex of a walk with such a support is the vertex of `γ` at an index between `i` and
`i'`.
-/
theorem mem_of_support_eq {s₁ a b : ℤ × ℤ} (γ : grid.Walk 0 s₁) (γ' : grid.Walk a b) (i i' : ℕ)
    (hii : i ≤ i') (hi' : i' < γ.support.length)
    (hs : γ'.support = (γ.support.drop i).take (i' - i + 1)) (v : ℤ × ℤ) (hv : v ∈ γ'.support) :
    ∃ k, i ≤ k ∧ k ≤ i' ∧ v = γ.support.getD k 0 := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨h1, h2⟩ := getElem_of_support_eq γ γ' i i' hii hi' hs m hm
  exact ⟨i + m, by omega, h1, h2⟩

/-- A walk whose vertices are those of a slice of `γ` is an admissible crossing as soon as the slice
satisfies the vertex
conditions. -/
theorem isAdmissibleCrossing_of_support {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (n :
ℕ+) (φ : ℝ)
    (j kk : ℤ) {s₁ a b : ℤ × ℤ} (γ : grid.Walk 0 s₁) (γ' : grid.Walk a b) (i i' : ℕ)
    (hii : i ≤ i') (hi' : i' < γ.support.length)
    (hs : γ'.support = (γ.support.drop i).take (i' - i + 1))
    (hband : ∀ k, i ≤ k → k ≤ i' →
      |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤ bandWidth g ∧
      (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) • toPlane
      (γ.support.getD k 0)) 0 ∧
      uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ≤
        ((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g)
    (hdraw : ∀ k k', i ≤ k → k ≤ k' → k' ≤ i' →
      uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 - backAllowance g ≤
        uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k' 0)) 0) :
    IsAdmissibleCrossing g n φ j kk γ' := by
  refine ⟨fun v hv => ?_, fun i₁ i₂ h12 => ?_⟩
  · obtain ⟨k, hk1, hk2, rfl⟩ := mem_of_support_eq γ γ' i i' hii hi' hs v hv
    exact hband k hk1 hk2
  · obtain ⟨a1, e1⟩ := getElem_of_support_eq γ γ' i i' hii hi' hs i₁.val i₁.isLt
    obtain ⟨a2, e2⟩ := getElem_of_support_eq γ γ' i i' hii hi' hs i₂.val i₂.isLt
    have h12' : i₁.val ≤ i₂.val := h12
    rw [Fin.getElem_fin, Fin.getElem_fin, e1, e2]
    exact hdraw (i + i₁.val) (i + i₂.val) (by omega) (by omega) a2

end AhlbergHoffman.Strict.Improvement.AdmissibleSubwalkAux
