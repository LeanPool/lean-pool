/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10Chain

/-!
# Hole tip `infra_10_10_hull`

Intermediate hull of a small point set for Corollary 10.10.
`λ` is at least `LS(K)`, and the stabilized diagram passes to strong submodels.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal Function

/-- Intermediate hull. If `|P(M)| < ‖M‖` and `‖M‖ > λ`, some strong pointed submodel `N ≤ M`
satisfies `λ ≤ ‖N‖ < ‖M‖` and already contains every point of `M`. -/
theorem infra_10_10_hull {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam) (hls : ls K ≤ lam) (hΔ : DiagramRestricts D)
    (M : PointedModel K D) (hM : lam < Model.card M.M)
    (hSmall : #{x | InPointSet D M.M M.copy x} < Model.card M.M) :
    ∃ (N : PointedModel K D) (f : Language.Embedding K.τ N.M.carrier M.M.carrier),
      K.Strong f ∧ f.comp N.copy = M.copy ∧ lam ≤ Model.card N.M ∧
        Model.card N.M < Model.card M.M ∧
          ∀ y, InPointSet D M.M M.copy y → ∃ x, f x = y := by
  classical
  have hinf0 : ℵ₀ ≤ D.lam0 := by
    obtain ⟨N, g, a, _, _, hN, _, hmiss⟩ :=
      D.exists_ext D.M0 (Language.Embedding.refl K.τ D.M0.carrier) D.inM0
        (K.strong_refl _ D.inM0) D.card_eq
    have hns : ¬ Surjective (⇑g) := fun hs => by
      obtain ⟨b, hb⟩ := hs a
      exact hmiss b hb
    by_contra hsmall
    have hlt : #D.M0.carrier < ℵ₀ := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      rw [hmk]
      exact lt_of_not_ge hsmall
    have hltN : #N.carrier < ℵ₀ := by
      have hmk : #N.carrier = D.lam0 := by simpa [Model.card] using hN
      rw [hmk]
      exact lt_of_not_ge hsmall
    have : Finite D.M0.carrier := mk_lt_aleph0_iff.mp hlt
    have : Finite N.carrier := mk_lt_aleph0_iff.mp hltN
    have heq : #D.M0.carrier = #N.carrier := by
      have h1 : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      have h2 : #N.carrier = D.lam0 := by simpa [Model.card] using hN
      exact h1.trans h2.symm
    have eeqv : D.M0.carrier ≃ N.carrier := Classical.choice (Cardinal.eq.mp heq)
    have : Fintype D.M0.carrier := Fintype.ofFinite _
    have : Fintype N.carrier := Fintype.ofFinite _
    exact hns ((Finite.injective_iff_surjective_of_equiv eeqv).mp g.injective)
  have hinf : ℵ₀ ≤ lam := hinf0.trans (le_of_lt hlam)
  let Pset : Set M.M.carrier := {x | InPointSet D M.M M.copy x}
  have hPcard : #Pset < Model.card M.M := hSmall
  let κ : Cardinal.{u} := max lam #Pset
  have hκlam : lam ≤ κ := le_max_left _ _
  have hκP : #Pset ≤ κ := le_max_right _ _
  have hκlt : κ < Model.card M.M := max_lt hM hPcard
  have hκinf : ℵ₀ ≤ κ := hinf.trans hκlam
  have hlsκ : ls K ≤ κ := hls.trans hκlam
  let gen : Set M.M.carrier := Set.range M.copy ∪ Pset
  have hgen : #gen ≤ κ := by
    have hrange : #(Set.range M.copy) ≤ κ := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      exact ((mk_range_le.trans (le_of_eq hmk)).trans (le_of_lt hlam)).trans hκlam
    calc #gen ≤ #(Set.range M.copy) + #Pset := mk_union_le _ _
      _ ≤ κ + κ := add_le_add hrange hκP
      _ = κ := add_eq_self hκinf
  have hMem : K.Mem M.M := K.strong_mem_cod M.copy M.copy_strong
  obtain ⟨N, f, _, hf, hcard, hcov⟩ :=
    exists_strong_hull_exact_card K κ hlsκ hκinf M.M hMem (le_of_lt hκlt) gen hgen
  have hcopyimg : ∀ x, ∃ y, f y = M.copy x :=
    fun x => hcov (M.copy x) (Set.mem_union_left Pset (Set.mem_range_self x))
  let copyN := factorEmbedding M.copy f hcopyimg
  have hcopyS : K.Strong copyN :=
    strong_factorEmbedding M.copy f M.copy_strong hf hcopyimg
  have hΔN : D.Delta N copyN := hΔ N M.M M.copy f M.hasDiagram hf hcopyimg
  let Np : PointedModel K D :=
    { M := N, copy := copyN, copy_strong := hcopyS, hasDiagram := hΔN }
  refine ⟨Np, f, hf, factorEmbedding_comp M.copy f hcopyimg, ?_, ?_, ?_⟩
  · rw [show Model.card Np.M = κ from hcard]
    exact hκlam
  · rw [show Model.card Np.M = κ from hcard]
    exact hκlt
  · intro y hy
    have hyP : y ∈ Pset := by simpa [Pset, Set.mem_ofPred] using hy
    exact hcov y (Set.mem_union_right (Set.range M.copy) hyP)

end
end AEC
