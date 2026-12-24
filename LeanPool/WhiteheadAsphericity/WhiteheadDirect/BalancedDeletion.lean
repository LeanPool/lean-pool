/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BalanceCollapse

/-!
# The ambient presentation after a balanced deletion

Only the ambient group needs to stay trivial. Its map to the erased
presentation is onto, independently of the group of the deleted part.
Rational spanning on the removed letters supplies integral dual
coordinates on all surviving relators. Thus the geometric rule itself
does not require the coefficient theorem.
-/
@[expose] public section

open CyclicTowers.Counting CyclicTowers.Presentation
namespace WhiteheadDirect
universe u

namespace Deletion
variable {F L I U : Type*}

theorem forward_onto (s : F → FreeGroup L) (w : I → FreeGroup (L ⊕ U)) :
    Function.Surjective (forward s w) := by
  intro y
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective _ y
  refine ⟨PresentedGroup.mk _ (FreeGroup.map Sum.inr x),?_⟩
  exact congrArg (PresentedGroup.mk _) (erase_right (L := L) x)

theorem erased_independent (s : F → FreeGroup L) (w : I → FreeGroup (L ⊕ U))
    (surj : Function.Surjective (boundary ℚ s))
    (inj : Function.Injective (boundary ℤ (combined s w)))
    (hg : Subsingleton (Old (combined s w))) :
    Function.Injective (boundary ℤ (erase ∘ w)) := by
  have span := LinearMap.range_eq_top.mpr surj
  rw [boundary,Finsupp.range_linearCombination] at span
  obtain ⟨c,hc⟩ := new_duals s w span (integralBasis_of_bijective s w
    ⟨inj,boundary_surjective_of_trivial ℤ _ hg⟩)
  apply injective_of_coordinates _ c
  intro i j
  rw [Function.comp_apply,erased_weight]
  exact hc i j

theorem ambient_of_span {J A : Type} (q : J → FreeGroup A) (F : Finset J) (L : Finset A)
    (s : F → FreeGroup L)
    (compat : ∀ j, FreeGroup.map (Subtype.val : L → A) (s j) = q j.val)
    (surj : Function.Surjective (boundary ℚ s)) (H : Ambient.{u} q) :
    Ambient.{u} (deleted q F L) := by
  obtain ⟨I,U,w,hi,hg⟩ := H.restrict_data F L s compat
  have hm := erased_independent s _ surj hi hg
  have hs : Subsingleton (Old (erase ∘ Ambient.rest q w F L)) := by
    let := hg
    exact (forward_onto s (Ambient.rest q w F L)).subsingleton
  rw [rest_erase] at hm hs
  exact ⟨I,U,_,hm,hs⟩

end Deletion

theorem Presented.ambient_deleted {D A V E J P : Type} {X : Diagram D A V E J P}
    (Y : Presented.{u} X) (F : Finset J) (L : Finset A) (hs : Supported X F L)
    (eq : F.card = L.card) :
    Ambient.{u} (Deletion.deleted (readWord X ∘ Y.words) F L) := by
  obtain ⟨r,hr,h⟩ := Y.restrict F L hs
  have rank : Module.finrank ℚ (F →₀ ℚ) = Module.finrank ℚ (L →₀ ℚ) := by
    simpa only [Module.finrank_finsupp_self,Fintype.card_coe] using eq
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp h.inj
  exact Deletion.ambient_of_span _ _ _ r hr surj Y.ambient

end WhiteheadDirect
