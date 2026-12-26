/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.WhitneyInduction

/-!
# Whitney two-isomorphism theorem

The general theorem for finite networks without isolated vertices,
with independent vertex and edge universes and a prescribed edge correspondence.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
section WhitneyGeneralTheorem
open Theorie.Matroides
universe u₁ u₂ u₃ u₄
variable {V : Type u₁} {W : Type u₂} {E : Type u₃} {F : Type u₄}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype E] [Fintype F] in
/-- Whitney two-isomorphism theorem for finite networks without isolated vertices,
with the prescribed edge correspondence. -/
theorem whitney_twoIsomorphism_theorem [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
      WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  constructor
  · intro hm
    classical
    let p := Fintype.equivFin V
    let q := Fintype.equivFin W
    let a := Fintype.equivFin E
    let b := Fintype.equivFin F
    let G₀ := (G.reindexVertices p.symm).reindexEdges a.symm
    let H₀ := (H.reindexVertices q.symm).reindexEdges b.symm
    let f₀ := (a.symm.trans f).trans b
    have hG : WhitneyTwoIsomorphic G G₀ a := by
      apply whitneyTwoIsomorphic_of_graphicalIsomorphism G G₀ p a
      intro e
      left
      change p (G.tail e) = p (G.tail (a.symm (a e))) ∧
        p (G.head e) = p (G.head (a.symm (a e)))
      simp
    have hH : WhitneyTwoIsomorphic H H₀ b := by
      apply whitneyTwoIsomorphic_of_graphicalIsomorphism H H₀ q b
      intro e
      left
      change q (H.tail e) = q (H.tail (b.symm (b e))) ∧
        q (H.head e) = q (H.head (b.symm (b e)))
      simp
    have hmG := whitneyTwoIsomorphic_matroid hG
    have hmH := whitneyTwoIsomorphic_matroid hH
    have hm₀ : G₀.graphicMatroid.mapEquiv f₀ = H₀.graphicMatroid := by
      apply (G₀.graphicMatroid_map_eq_iff_indep H₀ f₀).mpr
      intro I
      have h₁ := (G.graphicMatroid_map_eq_iff_indep G₀ a).mp hmG (Set.image a.symm I)
      have h₂ := (G.graphicMatroid_map_eq_iff_indep H f).mp hm (Set.image a.symm I)
      have h₃ := (H.graphicMatroid_map_eq_iff_indep H₀ b).mp hmH (Set.image f (Set.image a.symm I))
      have hI : Set.image a (Set.image a.symm I) = I := by
        ext x
        simp
      rw [hI] at h₁
      have hJ : Set.image b (Set.image f (Set.image a.symm I)) = Set.image f₀ I := by
        simp only [Set.image_image]
        rfl
      rw [hJ] at h₃
      exact h₁.symm.trans (h₂.trans h₃)
    have hiG₀ : ∀ v, ∃ e, G₀.tail e = v ∨ G₀.head e = v := by
      intro v
      obtain ⟨e, he⟩ := hiG (p.symm v)
      refine ⟨a e, ?_⟩
      change p (G.tail (a.symm (a e))) = v ∨ p (G.head (a.symm (a e))) = v
      rcases he with he | he
      · left; simp [he]
      · right; simp [he]
    have hiH₀ : ∀ w, ∃ e, H₀.tail e = w ∨ H₀.head e = w := by
      intro w
      obtain ⟨e, he⟩ := hiH (q.symm w)
      refine ⟨b e, ?_⟩
      change q (H.tail (b.symm (b e))) = w ∨ q (H.head (b.symm (b e))) = w
      rcases he with he | he
      · left; simp [he]
      · right; simp [he]
    have h₀ := whitney_strong_induction.{0, 0} (Fintype.card (Fin (Fintype.card E)))
      G₀ H₀ f₀ rfl hm₀ hiG₀ hiH₀
    have ht := whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_trans hG h₀)
      (whitneyTwoIsomorphic_symm hH)
    have hf : (a.trans f₀).trans b.symm = f := by
      ext e
      simp [f₀]
    rw [hf] at ht
    exact ht
  · intro h
    exact whitneyTwoIsomorphic_matroid h

end WhitneyGeneralTheorem
end Theorie.Reseaux
