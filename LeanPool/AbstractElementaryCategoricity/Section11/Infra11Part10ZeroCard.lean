/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110
public import LeanPool.AbstractElementaryCategoricity.Section10.Results

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: source/openai-tex/build/sections/11-geometric-systems.tex:9-11
- step: on zero axes a pointed system uniform at a level above the threshold of Corollary 10.10
  has its vertex of size the level.
- excerpt: aec.tex 4316 "All model sizes exceed the threshold of Corollary 10.10. ... At an
  eligible uniform level µ, all vertices have size µ."; 4146 "for every pointed model M with
  ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖".
- reading: the single piece is a basis of the point set of the root (Definition 11.1, zero axes),
  of size `µ`, so the rank clause of Corollary 10.10 gives `‖X_∅‖ = µ`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_10_zero_card (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
        ∀ (Y : GeometricSystem K n L) (_PY : Y.IsPointed D), Y.UniformAt μ → n = 0 →
          ∀ t, Model.card (Y.vertex t) = μ := by
  classical
  obtain ⟨lam, hlam0, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨lam, hlam0, ?_⟩
  intro n L μ hlamμ Y PY hY hn t
  subst hn
  have hsub : ∀ s t : Finset (Fin 0), s = t := fun s t => Subsingleton.elim s t
  obtain rfl : t = Finset.univ := hsub _ _
  have hL0 : (Finset.univ : Finset (Fin 0)) ∈ L := by
    rw [hsub Finset.univ ∅]
    exact Y.admissible.empty_mem
  have hle : ∀ (h : (Finset.univ : Finset (Fin 0)) ⊆ Finset.univ)
      (z : (Y.vertex Finset.univ).carrier), Y.le h z = z := by
    intro h z
    rw [show Y.le h = Language.Embedding.refl K.τ _ from Y.le_refl _]
    rfl
  let M : PointedModel K D :=
    ⟨Y.vertex Finset.univ, PY.copy Finset.univ, PY.copy_strong _, PY.copy_delta _⟩
  have hpc : #(Y.piece Finset.univ hL0) = μ := (Y.piece_card _ hL0).trans (hY.2 _ hL0)
  have hge : μ ≤ Model.card M.M := hpc ▸ Cardinal.mk_set_le _
  have hind : ∀ F : Set M.M.carrier, F.Finite → F ⊆ Y.piece Finset.univ hL0 →
      pointIndep D M.M M.copy F := by
    intro F hF hFs
    refine PY.piece_indep F hF fun y hy => ⟨Finset.univ, hL0, y, hFs hy, hle _ y⟩
  have hlow : {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ Finset.univ, ∃ z, z ∈ Y.piece s hs ∧
      Y.le hst z = y} = Y.piece Finset.univ hL0 := by
    ext y
    constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      obtain rfl : s = Finset.univ := hsub _ _
      rw [hle]
      exact hz
    · intro hy
      exact ⟨Finset.univ, hL0, subset_refl _, y, hy, hle _ y⟩
  have hspan : {x | InPointSet D M.M M.copy x} =
      PointClosureOf (pointIndep D M.M M.copy) (Y.piece Finset.univ hL0) := by
    have h := Y.span Finset.univ
    rw [PY.inP_eq, hlow] at h
    have hI : Y.indep Finset.univ = pointIndep D M.M M.copy :=
      funext fun S => propext (PY.indep_eq _ S)
    rw [hI] at h
    exact h
  have := hrank M (Y.inK _) (lt_of_lt_of_le hlamμ hge) _ hind hspan
  exact this.symm.trans hpc

end
end AEC
