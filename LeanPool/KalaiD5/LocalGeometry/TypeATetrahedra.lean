/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.TypeARidges

/-!
# Tetrahedral ridges of the type `A = Δ₃ × [-1, 1]`

In a polytope of type `A` every vertex lies in a ridge with four vertices, and a ridge with six
vertices meets a ridge with four vertices in a triangle.

Write `f₀ K = (extremePoints ℝ (K : Set E)).ncard`. `CombEquiv.typeA_tetrahedra` is proved like
`CombEquiv.typeA_ridges`: the two finite facts about `WithBot (PairFace 3 1)` are proved by
`decide` (no `native_decide`) and transported to a polytope of type `A` by a pair description of
its face poset (`exists_pairIso_of_combEquiv`, `rank_eq_rkB`, `ncard_extremePoints_eq_f0B`,
`natCard_face_eq`). The vertices of the face `R ∩ T` are counted through its rank-1 faces
(`ncard_extremePoints_face_eq`, `Face.rank_eq_one_iff`).
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

private theorem typeA_atom_below_tetra :
    ∀ a : WithBot (PairFace 3 1), rkB a = 1 →
      (Finset.univ.filter fun z : WithBot (PairFace 3 1) ↦
        rkB z = 4 ∧ f0B z = 4 ∧ a ≤ z).Nonempty := by
  decide

private theorem typeA_prism_tetra_inter :
    ∀ z w : WithBot (PairFace 3 1), rkB z = 4 → f0B z = 6 → rkB w = 4 → f0B w = 4 →
      (Finset.univ.filter fun y : WithBot (PairFace 3 1) ↦
        y ≤ z ∧ y ≤ w ∧ rkB y = 1).card = 3 := by
  decide

/-- in a polytope `X` of type `A = Δ₃ × Δ₁`, (a) every vertex lies
in a ridge (a face of rank `4`) with four vertices, and (b) a ridge with six vertices meets a ridge
with four vertices in a face with exactly three vertices. -/
theorem CombEquiv.typeA_tetrahedra (hX : PolytopeSet X)
    (hA : CombEquiv X (simplexModel 3 ×ˢ simplexModel 1)) :
    (∀ x ∈ extremePoints ℝ X, ∃ T : Face X, T.rank = 4 ∧
      (extremePoints ℝ (T : Set E)).ncard = 4 ∧ x ∈ (T : Set E)) ∧
    ∀ R T : Face X, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 6 → T.rank = 4 →
      (extremePoints ℝ (T : Set E)).ncard = 4 →
      (extremePoints ℝ ((R : Set E) ∩ T)).ncard = 3 := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hX hA
  refine ⟨fun x hx ↦ ?_, fun R T hR hR6 hT hT4 ↦ ?_⟩
  · let G : Face X := ⟨{x}, convex_singleton _, isExtreme_singleton.2 hx⟩
    have hG : G.rank = 1 := (Face.rank_eq_one_iff hX _).2 ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := typeA_atom_below_tetra (Θ G) (by rw [← rank_eq_rkB h]; exact hG)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨Θ.symm z, ?_, ?_, ?_⟩
    · rw [rank_eq_rkB h, Θ.apply_symm_apply]; exact hz.1
    · rw [ncard_extremePoints_eq_f0B hX h, Θ.apply_symm_apply]; exact hz.2.1
    · have hGz : G ≤ Θ.symm z := Θ.le_symm_apply.2 hz.2.2
      exact hGz (mem_singleton x)
  · let K : Face X := ⟨(R : Set E) ∩ T, R.isFaceOf.inter T.isFaceOf⟩
    have hK := ncard_extremePoints_face_eq hX K
    change (extremePoints ℝ ((R : Set E) ∩ T)).ncard = _ at hK
    have hc := @natCard_face_eq E _ _ X 3 1 Θ hX h
      (fun (z : WithBot (PairFace 3 1)) (a _ : ℕ) ↦ z ≤ Θ R ∧ z ≤ Θ T ∧ a = 1)
      (fun _ _ _ ↦ inferInstance)
    have hKc : Nat.card {G : Face X // G.rank = 1 ∧ G ≤ K} =
        Nat.card {G : Face X // Θ G ≤ Θ R ∧ Θ G ≤ Θ T ∧ G.rank = 1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ by
        change G.rank = 1 ∧ (G : Set E) ⊆ (R : Set E) ∩ T ↔ _
        rw [subset_inter_iff, Θ.le_iff_le, Θ.le_iff_le]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩)
    rw [hK, hKc, hc]
    convert typeA_prism_tetra_inter (Θ R) (Θ T) (by rw [← rank_eq_rkB h]; exact hR)
      (by rw [← ncard_extremePoints_eq_f0B hX h]; exact hR6) (by rw [← rank_eq_rkB h]; exact hT)
      (by rw [← ncard_extremePoints_eq_f0B hX h]; exact hT4)

end KalaiD5
