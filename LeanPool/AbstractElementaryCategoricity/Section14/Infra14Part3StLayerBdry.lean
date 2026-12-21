/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3PfBoundary

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:268-277
- step: Prescribe the boundary maps of these enlarged shapes by f_i on the entire old cube and by
  the given h_t on every enlarged proper face of the new cube.
- excerpt: Prescribe the boundary maps of these enlarged shapes by $ f_{i} $ on the entire old cube
  and by the given $ h_{t} $ on every enlarged proper face of the new cube. They commute on all
  indicated subfaces: on an old proper face the two prescriptions already agree by the invariant
  for $ f_{i}. $

A full isomorphism of the lower layers and an isomorphism of the proper upper faces, commuting with
the inclusions and the layer maps, form a prescribed boundary isomorphism of the shape L' (aec.tex
5270). Every proper face of the n+1 axes is an old label castUp s (any s, including the old top) or
a new label withLast s with s proper.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_layer_bdry {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} {n : ℕ} {L Q : Set (Finset (Fin n))}
    {Z Z' : GeometricSystem K (n + 1) (extendFamily n L Q)} (PZ : Z.IsPointed D)
      (PZ' : Z'.IsPointed D)
    (φ : ∀ s : Finset (Fin n), (Z.vertex (castUp n s)).carrier ≃[K.τ]
      (Z'.vertex (castUp n s)).carrier)
    (ψ : ∀ s : Finset (Fin n), s ≠ Finset.univ →
      (Z.vertex (withLast n s)).carrier ≃[K.τ] (Z'.vertex (withLast n s)).carrier)
    (hφ : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) x,
      φ t (Z.le (castUp_mono hst) x) = Z'.le (castUp_mono hst) (φ s x))
    (hψ : ∀ {s t : Finset (Fin n)} (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (hst : s ⊆ t) x,
      ψ t ht (Z.le (withLast_mono hst) x) = Z'.le (withLast_mono hst) (ψ s hs x))
    (hφψ : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      ψ s hs (Z.le (castUp_subset_withLast s) x) = Z'.le (castUp_subset_withLast s) (φ s x))
    (hφp : ∀ s a, φ s (PZ.copy (castUp n s) a) = PZ'.copy (castUp n s) a)
    (hψp : ∀ s (hs : s ≠ Finset.univ) a,
      ψ s hs (PZ.copy (withLast n s) a) = PZ'.copy (withLast n s) a) :
    ∃ H : PrescribedBoundaryIso K Z Z', H.IsPointed PZ PZ' ∧
      (∀ s x, H.onFace (castUp n s) (castUp_ne_univ s) x = φ s x) ∧
      ∀ s (hs : s ≠ Finset.univ) x, H.onFace (withLast n s) (withLast_ne_univ hs) x = ψ s hs x := by
  let F : ∀ u : Finset (Fin (n + 1)), u ≠ Finset.univ →
      (Z.vertex u).carrier ≃[K.τ] (Z'.vertex u).carrier := fun u hu =>
    if hl : Fin.last n ∈ u then
      (Z'.leEquiv (withLast_toOld_eq hl)).comp ((ψ _ (toOld_ne_univ_of_last hl hu)).comp
        (Z.leEquiv (withLast_toOld_eq hl)).symm)
    else
      (Z'.leEquiv (castUp_toOld_eq hl)).comp ((φ _).comp (Z.leEquiv (castUp_toOld_eq hl)).symm)
  have P1 : ∀ t x, F (castUp n t) (castUp_ne_univ t) x = φ t x := by
    intro t x
    dsimp only [F]
    rw [dite_eq_right_of_eq_false (eq_false (last_not_mem_castUp n t))]
    have ht' : t ⊆ toOld n (castUp n t) := (toOld_castUp t).ge
    change Z'.le _ (φ _ (Z.le _ x)) = _
    rw [show Z.le _ x = Z.le (castUp_mono ht') x from rfl, hφ ht' x,
      infra_11_5_le_le Z' _ _ (Finset.Subset.refl _), Z'.le_refl]
    rfl
  have P2 : ∀ t (ht : t ≠ Finset.univ) x,
      F (withLast n t) (withLast_ne_univ ht) x = ψ t ht x := by
    intro t ht x
    dsimp only [F]
    rw [dite_eq_left_of_eq_true (eq_true (last_mem_withLast n t))]
    have ht' : t ⊆ toOld n (withLast n t) := (toOld_withLast t).ge
    change Z'.le _ (ψ _ _ (Z.le _ x)) = _
    rw [show Z.le _ x = Z.le (withLast_mono ht') x from rfl, hψ ht _ ht' x,
      infra_11_5_le_le Z' _ _ (Finset.Subset.refl _), Z'.le_refl]
    rfl
  have hwne : ∀ t, withLast n t ≠ Finset.univ → t ≠ Finset.univ := fun t hu h =>
    hu (by rw [h, withLast_univ_eq])
  have hcases : ∀ u : Finset (Fin (n + 1)), (∃ t, u = castUp n t) ∨ ∃ t, u = withLast n t := by
    intro u
    by_cases hl : Fin.last n ∈ u
    · exact Or.inr ⟨_, (withLast_toOld_eq hl).symm⟩
    · exact Or.inl ⟨_, (castUp_toOld_eq hl).symm⟩
  refine ⟨{ onFace := F
            onFace_strong := fun u hu => strong_of_equiv K _ (Z.inK u)
            comm := ?_ }, ?_, P1, P2⟩
  · intro u v hu hv huv
    ext z
    change F v hv (Z.le huv z) = Z'.le huv (F u hu z)
    rcases hcases u with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rcases hcases v with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · have h' : t ⊆ t' := castUp_subset_castUp_iff.mp huv
      rw [P1, P1]
      exact hφ h' z
    · have h' : t ⊆ t' := castUp_subset_withLast_iff.mp huv
      have ht' := hwne t' hv
      rw [P1, P2 t' ht',
        ← infra_11_5_le_le Z (castUp_mono h') (castUp_subset_withLast t') huv, hφψ, hφ h' z]
      exact infra_11_5_le_le Z' _ _ _ _
    · exact absurd huv (withLast_not_subset_castUp t t')
    · have h' : t ⊆ t' := withLast_subset_withLast_iff.mp huv
      have ht := hwne t hu
      have ht' := hwne t' hv
      rw [P2 t' ht', P2 t ht]
      exact hψ ht ht' h' z
  · intro u hu c
    change F u hu (PZ.copy u c) = PZ'.copy u c
    rcases hcases u with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [P1, hφp]
    · have ht := hwne t hu
      rw [P2 t ht, hψp]

end
end AEC
