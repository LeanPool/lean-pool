/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StDefs

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:332-336
- step: To make the successor choice, include in the bounded match the entire enumeration of M₀,
  Z, and all earlier copies. ... Saturation realizes its joint diagram inside B. Diagram equality
  is witnessed by an isomorphism ... The total parameters at every choice are bounded at the level
  of B.
- note: one successor choice. `B` sits strongly in `N` and has size `μ`, a level of the
  single-model scheme; for any parameter set `Par ⊆ B` of size `< μ`, a strong hull of size `μ`
  in `N` through `B` and the list `xs` is isomorphic to `B` over `Par` (Proposition 4.3:
  "Diagram equality is witnessed by an isomorphism"), so pulling `xs` back realizes its joint
  diagram with `Par` inside `B`. The result is stated with the map `k : B → N` (strong, equal to
  `g` on `Par`, carrying the copy `y` to `xs`), which carries every finite comparison over `Par`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem exists_list_map_eq {α β : Type u} (f : α → β) :
    ∀ xs : List β, (∀ a ∈ xs, ∃ b, f b = a) → ∃ l : List α, l.map f = xs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨l, hl⟩ := exists_list_map_eq f as (fun c hc => h c (List.mem_cons_of_mem a hc))
    exact ⟨b :: l, by simp [hb, hl]⟩

/-- One successor choice by saturation (aec.tex 4080): inside `M` (of size `μ`, a level of the
single-model scheme) a copy `y` of the list `xs` of `N` over a parameter set `Par` of size `< μ`,
witnessed by a strong `k : M → N` agreeing with `g` on `Par` and carrying `y` onto `xs`. -/
theorem infra_10_7_st_copies_step (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {μ : Cardinal.{u}} (hμ : μ ∈ (singleModelDataOfCategorical K).eligible)
    (M N : Model K.τ) (hM : K.Mem M) (hN : K.Mem N) (hcM : Model.card M = μ)
    (g : Language.Embedding K.τ M.carrier N.carrier) (hg : K.Strong g)
    (xs : List N.carrier) (Par : Set M.carrier) (hPar : #Par < μ) :
    ∃ (y : List M.carrier) (k : Language.Embedding K.τ M.carrier N.carrier),
      K.Strong k ∧ (∀ p ∈ Par, k p = g p) ∧ y.map k = xs := by
  classical
  set P := singleModelDataOfCategorical K
  have hinf : ℵ₀ ≤ μ := P.aleph0_le hμ
  let A : Set N.carrier := Set.range g ∪ {a | a ∈ xs}
  have hA : #A ≤ μ := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    have h1 : #(Set.range g) ≤ μ := Cardinal.mk_range_le.trans (by rw [← hcM]; rfl)
    have h2 : #({a | a ∈ xs} : Set N.carrier) ≤ μ :=
      ((Set.Finite.mk_lt_aleph0 (xs.finite_toSet)).le).trans hinf
    exact (add_le_add h1 h2).trans (by rw [Cardinal.add_eq_self hinf])
  have hNc : μ ≤ Model.card N := by
    rw [← hcM]; exact Cardinal.mk_le_of_injective g.injective
  obtain ⟨N', f', hN', hf', hN'c, hcov⟩ :=
    exists_strong_hull_exact_card K μ (P.ls_lt hμ).le hinf N hN hNc A hA
  have himg : ∀ a, ∃ b, f' b = g a := fun a => hcov _ (Or.inl ⟨a, rfl⟩)
  let g' := factorEmbedding g f' himg
  have hg' : K.Strong g' := strongFactorEmbedding g f' hg hf' himg
  have hg'c : ∀ a, f' (g' a) = g a := fun a => congrArg (fun e =>
    e a) (factorEmbedding_comp g f' himg)
  have hsd := P.sameD_of_strong hμ hμ hcM hN'c g' hg' (fun p : Par => p.val)
    (fun p : Par => g' p.val) (fun _ => rfl) hPar hPar
  obtain ⟨e, he⟩ := P.sameD_equiv hμ hcM hN'c hsd hPar
  obtain ⟨xs', hxs'⟩ := exists_list_map_eq f' xs (fun a ha => hcov a (Or.inr ha))
  refine ⟨xs'.map e.symm, f'.comp e.toEmbedding,
    K.strong_trans _ _ (strong_of_equiv K e hM) hf', ?_, ?_⟩
  · intro p hp
    change f' (e p) = g p
    rw [show e p = g' p from he ⟨p, hp⟩, hg'c]
  · rw [List.map_map, ← hxs']
    congr 1
    funext b
    change f' (e (e.symm b)) = f' b
    rw [FirstOrder.Language.Equiv.apply_symm_apply]

end
end AEC
