/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem
public import LeanPool.AbstractElementaryCategoricity.Section10.Results

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:9-11
- step: the root of a pointed system uniform at a level above the threshold of Corollary 10.10 has
  size the level.
- excerpt: aec.tex 4316 "All model sizes exceed the threshold of Corollary 10.10. ... At an
  eligible uniform level µ, all vertices have size µ."; 4146 "for every pointed model M with ‖M‖ >
  λ, |P(M)| = rk(P(M)) = ‖M‖".
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_sc_root_iso` (Dec 15). The root piece
  `H_∅` is a basis of `P(X_∅)` (Definition 11.1, equation (12) at t = ∅), of size µ, so the rank
  clause of Corollary 10.10 gives `‖X_∅‖ = µ` (the `n = 0` case is `infra_11_10_zero_card`). Proved
  Dec 15.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_9_sc_root_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
        ∀ (X : GeometricSystem K n L) (_PX : X.IsPointed D), X.UniformAt μ →
          Model.card (X.vertex ∅) = μ := by
  classical
  obtain ⟨lam, hlam0, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨lam, hlam0, ?_⟩
  intro n L μ hlamμ X PX hX
  have hL0 : (∅ : Finset (Fin n)) ∈ L := X.admissible.empty_mem
  have hle0 : ∀ (h : (∅ : Finset (Fin n)) ⊆ ∅) (z : (X.vertex ∅).carrier), X.le h z = z := by
    intro h z
    rw [show X.le h = Language.Embedding.refl K.τ _ from X.le_refl _]
    rfl
  let Mp : PointedModel K D := ⟨X.vertex ∅, PX.copy ∅, PX.copy_strong _, PX.copy_delta _⟩
  have hpc : #(X.piece ∅ hL0) = μ := (X.piece_card _ hL0).trans (hX.2 _ hL0)
  have hge : μ ≤ Model.card Mp.M := hpc ▸ Cardinal.mk_set_le _
  have hcard0 : D.lam0 ≤ Model.card (X.vertex ∅) := by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy ∅).injective
  have hind : ∀ F : Set Mp.M.carrier, F.Finite → F ⊆ X.piece ∅ hL0 →
      pointIndep D Mp.M Mp.copy F := by
    intro F hF hFs
    refine (pointIndep_map_iff K D hD _ _ _ _ (X.le (Finset.empty_subset Finset.univ)) (X.inK _)
      (X.inK _) (PX.copy_strong _) (X.le_strong _) (PX.copy_comm _) hcard0 hls0 F).2 ?_
    refine PX.piece_indep _ (hF.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨∅, hL0, y, hFs hy, rfl⟩
  have hlow : {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ ∅, ∃ z, z ∈ X.piece s hs ∧ X.le hst z = y} =
      X.piece ∅ hL0 := by
    ext y
    constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      obtain rfl : s = ∅ := Finset.subset_empty.mp hst
      rw [hle0]
      exact hz
    · intro hy
      exact ⟨∅, hL0, subset_refl _, y, hy, hle0 _ y⟩
  have hspan : {x | InPointSet D Mp.M Mp.copy x} =
      PointClosureOf (pointIndep D Mp.M Mp.copy) (X.piece ∅ hL0) := by
    have h := X.span ∅
    rw [PX.inP_eq, hlow] at h
    have hI : X.indep ∅ = pointIndep D Mp.M Mp.copy :=
      funext fun S => propext (PX.indep_eq _ S)
    rw [hI] at h
    exact h
  exact (hrank Mp (X.inK _) (lt_of_lt_of_le hlamμ hge) _ hind hspan).symm.trans hpc

end
end AEC
