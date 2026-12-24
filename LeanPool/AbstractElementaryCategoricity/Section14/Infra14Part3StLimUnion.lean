/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2SuUnion
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: The component unions are strong submodels of the actual ambient vertices by the AEC
  common-upper-bound axiom.
- excerpt: The component unions are strong submodels of the actual ambient vertices by the AEC
  common-upper-bound axiom.

Union of an increasing family of strong submodels of a model of K, indexed by a nonempty linear
order (aec.tex 5274): it is a model of K, strong in the ambient model, with range the union of the
ranges. Generalizes `infra_14_2_su_union` (indexed by ℕ) to the limit stages i < δ. REPAIR OF STUB
DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_lim_union (K : AbstractElementaryClass.{u}) (M : Model K.τ) (hM : K.Mem M)
    (I : Type u) [LinearOrder I] [Nonempty I]
    (N : I → Model K.τ) (f : ∀ i, Language.Embedding K.τ (N i).carrier M.carrier)
    (hf : ∀ i, K.Strong (f i))
    (hmono : ∀ i j, i ≤ j → Set.range (f i) ⊆ Set.range (f j)) :
    ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier M.carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ i, Set.range (f i) := by
  classical
  have hNmem : ∀ i, K.Mem (N i) := fun i => K.strong_mem_dom (f i) (hf i)
  have himg : ∀ {i j : I}, i ≤ j → ∀ x, ∃ y, f j y = f i x := fun hij x =>
    hmono _ _ hij ⟨x, rfl⟩
  let m : ∀ {i j : I}, i ≤ j → Language.Embedding K.τ (N i).carrier (N j).carrier :=
    fun hij => factorEmbedding (f _) (f _) (himg hij)
  have hm : ∀ {i j : I} (hij : i ≤ j) x, f j (m hij x) = f i x := fun hij x =>
    factorEmbedding_apply _ _ _ x
  let S : DirectedSystem K.τ :=
    { ι := I, nonempty := inferInstance, rel := (· ≤ ·), refl := le_refl,
      trans := fun hij hjk => le_trans hij hjk,
      directed := fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩, obj := N,
      map := fun hij => m hij,
      map_refl := fun i => Language.Embedding.ext fun x => (f i).injective (hm (le_refl i) x),
      map_trans := fun {i j k} hij hjk => Language.Embedding.ext fun x => by
        simp only [Language.Embedding.comp_apply]
        exact (f k).injective ((hm (le_trans hij hjk) x).trans ((hm hjk _).trans (hm hij x)).symm) }
  obtain ⟨Lm, hLmem, -, huniv⟩ :=
    directLimit_in_class K S hNmem (fun hij => strong_factorEmbedding _ _ (hf _) (hf _) _)
  obtain ⟨φ, hφs, hφ⟩ := huniv M f hM hf (fun hij => Language.Embedding.ext fun x => hm hij x)
  refine ⟨Lm.obj, φ, hLmem, hφs, ?_⟩
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨i, x, rfl⟩ := Lm.joint u
    exact Set.mem_iUnion.2 ⟨i, x, (DFunLike.congr_fun (hφ i) x).symm⟩
  · intro hy
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨Lm.canon i x, DFunLike.congr_fun (hφ i) x⟩

end
end AEC
