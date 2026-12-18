/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-! # Chain lift -/

@[expose] public section

namespace AEC

universe u

open FirstOrder

/-- **Lift out of a componentwise union** (Lemma 2.1, `directLimit_in_class`). A model covered
by a compatible strong cocone over a chain of strong embeddings has the universal property
for strong cocones. -/
theorem chain_lift (K : AbstractElementaryClass.{u}) {I : Type u} [LinearOrder I] [Nonempty I]
    (M : I → Model K.τ)
    (m : ∀ {i j : I}, i ≤ j → Language.Embedding K.τ (M i).carrier (M j).carrier)
    (hrefl : ∀ i x, m (le_refl i) x = x)
    (htrans : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k), m (hij.trans hjk) = (m hjk).comp (m hij))
    (hmem : ∀ i, K.Mem (M i)) (hstrong : ∀ {i j : I} (hij : i ≤ j), K.Strong (m hij))
    (U : Model K.τ) (hU : K.Mem U) (g : ∀ i, Language.Embedding K.τ (M i).carrier U.carrier)
    (hg : ∀ i, K.Strong (g i)) (hgc : ∀ {i j : I} (hij : i ≤ j), (g j).comp (m hij) = g i)
    (hcov : ∀ y, ∃ i x, g i x = y)
    (N : Model K.τ) (hN : K.Mem N) (h : ∀ i, Language.Embedding K.τ (M i).carrier N.carrier)
    (hh : ∀ i, K.Strong (h i)) (hhc : ∀ {i j : I} (hij : i ≤ j), (h j).comp (m hij) = h i) :
    ∃ v : Language.Embedding K.τ U.carrier N.carrier, K.Strong v ∧ ∀ i, v.comp (g i) = h i := by
  let S : DirectedSystem K.τ :=
    { ι := I, nonempty := inferInstance, rel := (· ≤ ·), refl := le_refl,
      trans := fun hij hjk => le_trans hij hjk,
      directed := fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩, obj := M,
      map := fun hij => m hij,
      map_refl := fun i => Language.Embedding.ext fun x => hrefl i x,
      map_trans := fun hij hjk => htrans hij hjk }
  obtain ⟨Lm, -, -, huniv⟩ := directLimit_in_class K S hmem (fun hij => hstrong hij)
  obtain ⟨φ, -, hφ⟩ := huniv U g hU hg (fun hij => hgc hij)
  obtain ⟨ψ, hψs, hψ⟩ := huniv N h hN hh (fun hij => hhc hij)
  have hφx : ∀ i x, φ (Lm.canon i x) = g i x := fun i x => DFunLike.congr_fun (hφ i) x
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨i, x, rfl⟩ := hcov y
    exact ⟨Lm.canon i x, hφx i x⟩
  let e := embeddingEquivOfSurjective φ hsurj
  refine ⟨ψ.comp e.symm.toEmbedding, K.strong_trans _ _ (strong_of_equiv K e.symm hU) hψs,
    fun i => Language.Embedding.ext fun x => ?_⟩
  have he : e.symm (g i x) = Lm.canon i x := by
    apply e.injective
    rw [Language.Equiv.apply_symm_apply]
    exact (hφx i x).symm
  change ψ (e.symm (g i x)) = h i x
  rw [he]
  exact DFunLike.congr_fun (hψ i) x

end AEC
