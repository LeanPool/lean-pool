/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PlaneBaire
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactDecreasing

/-!
# Closed covers in topologies with continuous coordinate lines

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample

/-- A countable closed cover contains a Euclidean rectangle when both coordinate
lines are continuous. -/
theorem exists_rectangle_subset_closed_cover {X : Type*} [TopologicalSpace X]
    (e : ℝ × ℝ → X)
    (hh : ∀ b : ℝ, Continuous fun a : ℝ ↦ e (a, b))
    (hv : ∀ a : ℝ, Continuous fun b : ℝ ↦ e (a, b))
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n)) (hcov : ⋃ n, C n = univ) :
    ∃ n, ∃ U V : Set ℝ, IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      U ×ˢ V ⊆ e ⁻¹' C n := by
  classical
  let I := {q : ℚ × ℚ // q.1 < q.2}
  let E (i : ℕ × I) : Set ℝ :=
    {x | ∀ y ∈ Ioo (i.2.val.1 : ℝ) i.2.val.2, e (x, y) ∈ C i.1}
  have hE : ∀ i, IsClosed (E i) := by
    intro i
    have heq : E i = ⋂ y, ⋂ (_ : y ∈ Ioo (i.2.val.1 : ℝ) i.2.val.2),
        (fun x ↦ e (x, y)) ⁻¹' C i.1 := by
      ext x
      simp [E]
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ (hC i.1).preimage (hh y)
  have hEc : (univ : Set ℝ) ⊆ ⋃ i, E i := by
    intro x _
    obtain ⟨n, W, hW, hWne, hWC⟩ := exists_subset_of_isOpen_subset_iUnion
      (O := univ) isOpen_univ univ_nonempty
      (C := fun n ↦ (fun y ↦ e (x, y)) ⁻¹' C n)
      (fun n ↦ (hC n).preimage (hv x)) (fun y _ ↦ by
        simpa only [mem_iUnion, mem_preimage] using
          (show e (x, y) ∈ ⋃ n, C n by rw [hcov]; trivial))
    obtain ⟨q, r, hqr, hsub⟩ := exists_rat_Ioo_subset hW hWne
    exact mem_iUnion.mpr ⟨(n, ⟨(q, r), hqr⟩), fun y hy ↦ hWC (hsub hy)⟩
  obtain ⟨i, U, hU, hUne, hUE⟩ := exists_subset_of_isOpen_subset_iUnion
    isOpen_univ univ_nonempty hE hEc
  refine ⟨i.1, U, Ioo (i.2.val.1 : ℝ) i.2.val.2, hU, hUne, isOpen_Ioo,
    nonempty_Ioo.mpr (by exact_mod_cast i.2.property), ?_⟩
  exact fun _ hz ↦ hUE hz.1 _ hz.2

/-- Euclidean-dense decreasing closed sets with empty intersection obstruct
countable metacompactness in a plane topology with continuous coordinate lines. -/
theorem not_countablyMetacompactSpace_of_plane_dense_closed_sets
    {X : Type*} [TopologicalSpace X] (e : ℝ × ℝ → X)
    (hh : ∀ b : ℝ, Continuous fun a : ℝ ↦ e (a, b))
    (hv : ∀ a : ℝ, Continuous fun b : ℝ ↦ e (a, b))
    (F : ℕ → Set X) (hFc : ∀ n, IsClosed (F n)) (hFm : Antitone F)
    (hF : ⋂ n, F n = ∅) (hd : ∀ n, Dense (e ⁻¹' F n)) :
    ¬ CountablyMetacompactSpace X := by
  intro h
  let := h
  obtain ⟨G, hGo, hFG, hG⟩ :=
    exists_open_supersets_of_countablyMetacompactSpace F hFc hFm hF
  have hcov : ⋃ n, (G n)ᶜ = univ := by rw [← compl_iInter, hG, compl_empty]
  obtain ⟨n, U, V, hU, hUne, hV, hVne, hsub⟩ :=
    exists_rectangle_subset_closed_cover e hh hv (fun n ↦ (G n)ᶜ)
      (fun n ↦ (hGo n).isClosed_compl) hcov
  obtain ⟨z, hzUV, hzF⟩ := (hd n).inter_open_nonempty (U ×ˢ V)
    (hU.prod hV) (hUne.prod hVne)
  exact hsub hzUV (hFG n hzF)

end TopologyByExample
