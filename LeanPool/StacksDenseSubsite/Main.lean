/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.StacksDenseSubsite.Comparison
public import LeanPool.StacksDenseSubsite.Equivalence

/-!
# Stacks over a site and over a dense subsite

Let `C` be a dense subsite of `S`, with a fully faithful functor `i : C ⥤ S`. The restriction gives
an equivalence between the stacks over `S` and the stacks over `C`: it sends the stacks to stacks,
it is an equivalence on the categories of the cartesian functors between two stacks, and every stack
over `C` is equivalent to the restriction of a stack over `S`.

## Main results

* `exists_restr_isEquivOver`: every stack over `C` is equivalent to the restriction of a stack;
* `exists_restr_isEquivOver_of_isStack`: the same for a stack of Mathlib;
* `stack_restriction_dense`: the equivalence, when `C` is small.
-/

@[expose] public section

universe v v' v₁ v₂ u u' u₁ u₂ w

open CategoryTheory Opposite

namespace LeanPool.StacksDenseSubsite

section Extension

variable {C : Type u} [Category.{v} C] {S : Type u₁} [Category.{v₁} S] (i : C ⥤ S) [i.Full]
  [i.Faithful] (J : GrothendieckTopology C) (K : GrothendieckTopology S) [i.IsDenseSubsite J K]

/-- Every stack over a dense subsite is equivalent to the restriction of a stack. -/
theorem exists_restr_isEquivOver (Z : BasedCategory.{v₂, u₂} C) (hZ : IsDescentStack Z.p J) :
    ∃ X : BasedCategory.{max u v₁ v₂, max u u₁ v v₁ v₂ u₂} S, IsDescentStack X.p K ∧
      ∃ Θ : CartHom (restrBased i X) Z, IsEquivOver Θ.obj := by
  have := hZ.isFibered
  exact ⟨BasedCategory.ofFunctor (Extension.proj Z.p i), Extension.isDescentStack (J := J) hZ,
    ⟨Extension.evalBased Z.p i, fun _ _ _ _ _ _ h => Extension.eval_cart h⟩,
    Extension.evalBased_isEquivOver⟩

/-- The Grothendieck construction of a stack of Mathlib over a dense subsite is equivalent to the
restriction of a stack. -/
theorem exists_restr_isEquivOver_of_isStack (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
    [hG : G.IsStack J] :
    ∃ X : BasedCategory.{max u v v₁ v', max u u₁ v v₁ v' u'} S, IsDescentStack X.p K ∧
      ∃ Θ : CartHom (restrBased i X)
        (BasedCategory.ofFunctor (Pseudofunctor.CoGrothendieck.forget G)), IsEquivOver Θ.obj :=
  exists_restr_isEquivOver i J K _ (isStack_iff_isDescentStack.1 hG)

end Extension

/-- The restriction gives an equivalence between the stacks over `S` and the stacks over a dense
subsite `C`: it sends the stacks to stacks, it is an equivalence on the categories of the cartesian
functors between two stacks, and every stack over `C` is equivalent to the restriction of a stack
over `S`. -/
theorem stack_restriction_dense {C : Type w} [SmallCategory C] {S : Type (w + 1)} [LargeCategory S]
    (i : C ⥤ S) [i.Full] [i.Faithful] (J : GrothendieckTopology C) (K : GrothendieckTopology S)
    [i.IsDenseSubsite J K] :
    (∀ X : BasedCategory.{w, w + 1} S, IsDescentStack X.p K →
      IsDescentStack (restrBased i X).p J) ∧
    (∀ (X Y : BasedCategory.{w, w + 1} S) [X.p.IsFibered] [Y.p.IsFibered],
      IsDescentStack X.p K → IsDescentStack Y.p K →
      (restrHom i : CartHom X Y ⥤ CartHom (restrBased i X) (restrBased i Y)).IsEquivalence) ∧
    (∀ Z : BasedCategory.{w, w + 1} C, IsDescentStack Z.p J →
      ∃ X : BasedCategory.{w, w + 1} S, IsDescentStack X.p K ∧
        ∃ Θ : CartHom (restrBased i X) Z, IsEquivOver Θ.obj) := by
  have := Functor.IsDenseSubsite.isCoverDense J K i
  exact ⟨fun X hX => hX.restr, fun X Y _ _ _ hY => restrHom_isEquivalence hY,
    fun Z hZ => exists_restr_isEquivOver i J K Z hZ⟩

end LeanPool.StacksDenseSubsite
