/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pivot

/-!
# Embedding a presentation in an acyclic one

Extend the injections of relators and letters by their complementary
ranges. Pulling the remaining relators back along the resulting alphabet
equivalence expresses the large presentation in the form required by
`Ambient`. No finiteness of the ambient presentation is needed.
-/

@[expose] public section

open CyclicTowers.Presentation
namespace WhiteheadDirect.Ambient
universe u

private noncomputable def equivSumComplRange {J : Type} {T : Type u}
    (f : J → T) (hf : Function.Injective f) : J ⊕ ↥(Set.range f)ᶜ ≃ T := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range f))

theorem of_embedding {J L : Type} {T A : Type u}
    (r : J → FreeGroup L) (s : T → FreeGroup A) (f : J → T) (g : L → A)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (eq : ∀ j, FreeGroup.map g (r j) = s (f j))
    (inj : Function.Injective (boundary ℤ s)) (triv : Subsingleton (Old s)) :
    Ambient.{u} r := by
  let e := equivSumComplRange f hf
  let a := equivSumComplRange g hg
  let b : FreeGroup (L ⊕ ↥(Set.range g)ᶜ) ≃* FreeGroup A :=
    MonoidHom.toMulEquiv (FreeGroup.map a) (FreeGroup.map a.symm)
      (by ext x; simp) (by ext x; simp)
  let w := fun i : ↥(Set.range f)ᶜ => b.symm (s (e (.inr i)))
  have compat : ∀ j, FreeGroup.map a (combined r w j) = s (e j) := by
    rintro (j|i)
    · have h : (FreeGroup.map a).comp (FreeGroup.map Sum.inl) = FreeGroup.map g := by
        refine FreeGroup.ext_hom _ _ fun l => ?_
        rw [MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.map.of,FreeGroup.map.of]
        rfl
      exact (DFunLike.congr_fun h (r j)).trans (eq j)
    · exact b.apply_symm_apply _
  have hs : Subsingleton (Old (s ∘ e)) := by
    unfold Old
    rw [e.surjective.range_comp]
    exact triv
  let c := Pivot.groupEquiv (r := combined r w) (s := s ∘ e) b
    (fun j => (compat j : b (combined r w j) = s (e j)) ▸ IsConj.refl _)
  exact ⟨_,_,w,restricted_injective ℤ s _ e a e.injective compat inj,
    ⟨fun x y => c.injective (hs.elim _ _)⟩⟩

end WhiteheadDirect.Ambient
