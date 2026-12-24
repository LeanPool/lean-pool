/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCells

/-!
# Fibrewise contraction of a family of bigons

In a bigon, increase the transverse coordinate to at least the homotopy
time. The moving points are disjoint from the section and have unique
bigon coordinates. All identifications take place on the fixed part, so
the tracks descend to a continuous homotopy on the whole space.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

theorem bigonDeform {X Y J : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [Finite J]
    (p : C(X, Y)) (s : C(Y, X)) (sec : ∀ y, p (s y) = y) (b : J → C(I × I, X))
    (cover : ∀ x, (∃ y, s y = x) ∨ ∃ j t r, b j (t, r) = x)
    (proj : ∀ j t r, p (b j (t, r)) = p (b j (t, 1)))
    (right : ∀ j t, s (p (b j (t, 1))) = b j (t, 1))
    (ends : ∀ j t r, t = 0 ∨ t = 1 → b j (t, r) = b j (t, 1))
    (away : ∀ j t r, t ≠ 0 → t ≠ 1 → r ≠ 1 → ∀ y, b j (t, r) ≠ s y)
    (inj : ∀ j k t r u v, t ≠ 0 → t ≠ 1 → r ≠ 1 →
      b j (t, r) = b k (u, v) → j = k ∧ t = u ∧ r = v) :
    ∃ H : C(I × X,X), (∀ x, H (0,x) = x) ∧ (∀ t x, p (H (t,x)) = p x) ∧
      ∀ x y, p x = p y → H (1,x) = H (1,y) := by
  let W := Y ⊕ (Σ _ : J, I × I)
  let q : C(W,X) := ⟨Sum.elim s (fun z => b z.1 z.2),
    continuous_sum_dom.mpr ⟨s.continuous,continuous_sigma fun j => (b j).continuous⟩⟩
  have onto : Function.Surjective q := by
    intro x
    rcases cover x with ⟨y,h⟩|⟨j,t,r,h⟩
    · exact ⟨.inl y,h⟩
    · exact ⟨.inr ⟨j,t,r⟩,h⟩
  have quot := IsQuotientMap.of_surjective_continuous onto q.continuous
  let f : C(Y,C(I,X)) := (s.comp (ContinuousMap.fst : C(Y × I,Y))).curry
  let d (j : J) : C(I × I,C(I,X)) :=
    (⟨fun z => b j (z.1.1,max z.2 z.1.2),by fun_prop⟩ : C((I × I) × I,X)).curry
  let w : C(W,C(I,X)) := ⟨Sum.elim f (fun z => d z.1 z.2),
    continuous_sum_dom.mpr ⟨f.continuous,continuous_sigma fun j => (d j).continuous⟩⟩
  have fixed (z : W) (u : I) (y : Y) (hz : q z = s y) : w z u = q z := by
    rcases z with y'|⟨j,t,r⟩
    · rfl
    change b j (t,max u r) = b j (t,r)
    by_cases ht : t = 0 ∨ t = 1
    · exact (ends j t _ ht).trans (ends j t _ ht).symm
    by_cases hr : r = 1
    · rw [hr,max_eq_right (show u ≤ (1 : I) from le_top)]
    exact (away j t r (fun h => ht (.inl h)) (fun h => ht (.inr h)) hr y hz).elim
  have factor : Function.FactorsThrough w q := by
    intro z z' h
    by_cases hz : ∃ y, q z = s y
    · obtain ⟨y,hy⟩ := hz
      exact ContinuousMap.ext fun u => (fixed z u y hy).trans
        (h.trans (fixed z' u y (h.symm.trans hy)).symm)
    rcases z with y|⟨j,t,r⟩
    · exact (hz ⟨y,rfl⟩).elim
    rcases z' with y|⟨k,u,v⟩
    · exact (hz ⟨y,h⟩).elim
    have ht : ¬ (t = 0 ∨ t = 1) := fun he =>
      hz ⟨_,(ends j t r he).trans (right j t).symm⟩
    have hr : r ≠ 1 := by
      rintro rfl
      exact hz ⟨_,(right j t).symm⟩
    obtain ⟨rfl,rfl,rfl⟩ := inj j k t r u v (fun h => ht (.inl h)) (fun h => ht (.inr h)) hr h
    rfl
  let H := (quot.lift w factor).uncurry.comp ContinuousMap.prodSwap
  have val (u : I) (z : W) : H (u,q z) = w z u :=
    DFunLike.congr_fun (DFunLike.congr_fun (quot.lift_comp w factor) z) u
  have last (x : X) : H (1,x) = s (p x) := by
    obtain ⟨z,rfl⟩ := onto x
    rw [val]
    rcases z with y|⟨j,t,r⟩
    · exact congrArg s (sec y).symm
    change b j (t,max 1 r) = s (p (b j (t,r)))
    rw [max_eq_left (show r ≤ (1 : I) from le_top),proj,right]
  refine ⟨H,?_,?_,fun x y h => (last x).trans ((congrArg s h).trans (last y).symm)⟩
  · intro x
    obtain ⟨z,rfl⟩ := onto x
    rw [val]
    rcases z with y|⟨j,t,r⟩
    · rfl
    change b j (t,max 0 r) = b j (t,r)
    rw [max_eq_right (show (0 : I) ≤ r from bot_le)]
  · intro u x
    obtain ⟨z,rfl⟩ := onto x
    rw [val]
    rcases z with y|⟨j,t,r⟩
    · rfl
    exact (proj j t (max u r)).trans (proj j t r).symm

end WhiteheadDirect
