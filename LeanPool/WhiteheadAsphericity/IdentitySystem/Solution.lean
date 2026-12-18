/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem

/-!
# Solving a system in its universal quotient

For any number of rows and variables, the images of the free generators
give a simultaneous solution as soon as the coefficient group embeds.
-/
@[expose] public section

namespace IdentitySystem
universe u

theorem solution_of_injective {G : Type u} [Group G] {m n : ℕ}
    (w : Fin m → Word G n)
    (inj : Function.Injective
      ((QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))).comp
        (Monoid.Coprod.inl : G →* Word G n))) :
    ∃ (H : Type u) (_ : Group H) (ι : G →* H) (x : Fin n → H),
      Function.Injective ι ∧ ∀ i, Monoid.Coprod.lift ι (FreeGroup.lift x) (w i) = 1 := by
  let N := Subgroup.normalClosure (Set.range w)
  let q := QuotientGroup.mk' N
  let ι := q.comp (Monoid.Coprod.inl : G →* Word G n)
  let x (j : Fin n) := q (Monoid.Coprod.inr (FreeGroup.of j))
  refine ⟨Word G n ⧸ N, inferInstance, ι, x, inj, ?_⟩
  have he : q = Monoid.Coprod.lift ι (FreeGroup.lift x) := by
    refine Monoid.Coprod.lift_unique rfl ?_
    apply FreeGroup.ext_hom
    intro j
    rw [FreeGroup.lift_apply_of]
    rfl
  intro i
  rw [← he]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,rfl⟩)

end IdentitySystem
