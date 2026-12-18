/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3Remaining
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part4Zero

/-!
# Hole tip `infra_14_4_remaining`

On no axes the boundary is empty. Theorem 14.3, applied to the one-piece systems of two
pointed models, is a pointed isomorphism.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem no_proper_zero (s : Finset (Fin 0)) (hs : s ≠ Finset.univ) : False :=
  hs (Subsingleton.elim s _)

theorem infra_14_4_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, ∀ κ, γ ≤ κ →
      ∀ M N : PointedModel K D, D.HasDiagram M.M M.copy → D.HasDiagram N.M N.copy →
        Model.card M.M = κ → Model.card N.M = κ →
        ∃ e : M.M.carrier ≃[K.τ] N.M.carrier,
          K.Strong e.toEmbedding ∧ e.toEmbedding.comp M.copy = N.copy := by
  obtain ⟨γ₀, _, hlift⟩ := infra_14_3_remaining K D hD hD0 hls0
  -- Cor 14.4 uses Cor 10.10 for the basis size, so the tail starts above its threshold.
  obtain ⟨lam, hzero⟩ := infra_14_4_zero K D hD hD0 hls0
  refine ⟨max γ₀ (Order.succ lam), ?_⟩
  intro κ hκ' M N hMd hNd hM hN
  have hκ : γ₀ ≤ κ := (le_max_left _ _).trans hκ'
  have hlamκ : lam < κ := (Order.lt_succ lam).trans_le ((le_max_right _ _).trans hκ')
  obtain ⟨X, PX, hXv, hXc, hXrank⟩ := hzero M hMd (hM ▸ hlamκ)
  obtain ⟨Y, PY, hYv, hYc, hYrank⟩ := hzero N hNd (hN ▸ hlamκ)
  let A : CardinalAssignment 0 ({∅} : Set (Finset (Fin 0))) γ₀ :=
    { kappa := fun _ => κ
      lower := fun _ _ => hκ
      mono := fun _ _ _ _ _ => le_rfl }
  let hbound : PrescribedBoundaryIso K X Y :=
    { onFace := fun s hs => (no_proper_zero s hs).elim
      onFace_strong := fun s hs => (no_proper_zero s hs).elim
      comm := fun s _ hs _ _ => (no_proper_zero s hs).elim }
  have hpt : hbound.IsPointed PX PY := fun s hs _ => (no_proper_zero s hs).elim
  have hassign : ∀ s (hs : s ∈ ({∅} : Set (Finset (Fin 0)))),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s := by
    intro s hs
    have hse : s = ∅ := by simpa using hs
    subst hse
    rw [hXrank hs, hYrank hs, hM, hN]
    exact ⟨rfl, rfl⟩
  obtain ⟨e, he, hcopy, _⟩ :=
    hlift Admissible.nil A X Y PX PY hassign hbound hpt
  have transport (V W : Model K.τ) (hV : V = M.M) (hW : W = N.M)
      (cV : D.M0.carrier ↪[K.τ] V.carrier) (cW : D.M0.carrier ↪[K.τ] W.carrier)
      (hcV : HEq cV M.copy) (hcW : HEq cW N.copy)
      (e' : V.carrier ≃[K.τ] W.carrier) (he' : K.Strong e'.toEmbedding)
      (hcopy' : ∀ a, e' (cV a) = cW a) :
      ∃ f : M.M.carrier ≃[K.τ] N.M.carrier,
        K.Strong f.toEmbedding ∧ f.toEmbedding.comp M.copy = N.copy := by
    cases hV
    cases hW
    obtain rfl := eq_of_heq hcV
    obtain rfl := eq_of_heq hcW
    refine ⟨e', he', ?_⟩
    ext a
    simp only [Language.Embedding.comp_apply]
    exact hcopy' a
  exact transport (X.vertex Finset.univ) (Y.vertex Finset.univ) hXv hYv
    (PX.copy Finset.univ) (PY.copy Finset.univ) hXc hYc e he hcopy

end
end AEC
