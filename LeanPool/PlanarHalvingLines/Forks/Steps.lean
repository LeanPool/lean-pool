/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Bins

/-! # Rare branches and increments along fork steps -/

@[expose] public section

namespace Halving.Forks

open Finset Real

namespace NodeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι)

/-- The inc given by `Real.log (((T.node n i).card : ℝ) / (T.node (n + 1) i).card)`. -/
noncomputable def inc (n : ℕ) (i : ι) : ℝ :=
  Real.log (((T.node n i).card : ℝ) / (T.node (n + 1) i).card)

/--
The rare given by `(min ((T.node (n + 1) i).card : ℝ) ((T.sib n i).card : ℝ)) < l * (T.node n
i).card`.
-/
def rare (l : ℝ) (n : ℕ) (i : ι) : Prop :=
  (min ((T.node (n + 1) i).card : ℝ) ((T.sib n i).card : ℝ)) < l * (T.node n i).card

noncomputable instance rareDec (l : ℝ) (n : ℕ) (i : ι) : Decidable (T.rare l n i) := by
  unfold rare; infer_instance

theorem children_congr {n : ℕ} {i j : ι} (hj : j ∈ T.node n i) :
    (T.node (n + 1) j = T.node (n + 1) i ∧ T.sib n j = T.sib n i) ∨
      (T.node (n + 1) j = T.sib n i ∧ T.sib n j = T.node (n + 1) i) := by
  have hn : T.node n j = T.node n i := T.node_eq _ _ _ hj
  rcases T.child_eq_or_sib hj with h | h
  · left
    refine ⟨h, ?_⟩
    unfold sib; rw [hn, h]
  · right
    refine ⟨h, ?_⟩
    unfold sib
    rw [hn, h]
    unfold sib
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 ⟨h1, h3⟩
    · intro hx
      exact ⟨T.node_succ_sub n i hx, fun h' => h'.2 hx⟩

theorem rare_congr {l : ℝ} {n : ℕ} {i j : ι} (hj : j ∈ T.node n i) : T.rare l n j ↔ T.rare l n i
    := by
  unfold rare
  rw [T.node_eq _ _ _ hj]
  rcases T.children_congr hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, min_comm]

theorem sum_group {n : ℕ} (S : Finset ι) (hS : ∀ i ∈ S, ∀ j ∈ T.node n i, j ∈ S) (F : ι → ℝ) :
    ∑ i ∈ S, F i = ∑ W ∈ S.image (T.node n), ∑ i ∈ W, F i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.node n) (t := S.image (T.node n))
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.sum_congr rfl
  intro W hW
  obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hW
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; rw [← h]; exact T.mem_node _ _
  · intro hj; exact ⟨hS i0 hi0 j hj, T.node_eq _ _ _ hj⟩

end NodeTree

end Halving.Forks
