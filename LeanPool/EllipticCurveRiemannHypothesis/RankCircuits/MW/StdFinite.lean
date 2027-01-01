/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSum

/-!
# NSA: standard finite types
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.StdFinite

open NSA

variable {I : Type*}

open scoped Classical in
private def send (s : Finset I) : HFinset (fixed I) := ★(s)

open scoped Classical in
private theorem empty : send (∅ : Finset I) = ∅ := by unfold send; standardize; rfl

open scoped Classical in
private theorem insert_send (s : Finset I) (i : I) :
    send (insert i s) = insert (std i) (send s) := by unfold send; standardize; rfl

open scoped Classical in
private theorem mem_send (s : Finset I) (i : fixed I) :
    i ∈ send s ↔ ∃ j ∈ s, std j = i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    standardize; simp
  | @insert x s _ ih => simp [insert_send,ih,eq_comm]

variable [Fintype I]

open scoped Classical in
private theorem univ : send (Finset.univ : Finset I) = HFinset.univ _ := by
  unfold send
  standardize
  congr 1
  exact Subsingleton.elim _ _

omit [Fintype I] in
open scoped Classical in
theorem surj [Finite I] : Function.Surjective (@std I) := by
  cases nonempty_fintype I
  intro i
  simpa using (mem_send Finset.univ i).1 (by simp [univ])

open scoped Classical in
/-- A section of the surjection from the standard finite type onto `I`, chosen via
`Function.surjInv`. -/
def back : fixed I → I := Function.surjInv surj
open scoped Classical in
@[simp] theorem std_back (i : fixed I) : std (back i) = i := Function.surjInv_eq surj i
open scoped Classical in
@[simp] theorem back_std (i : I) : back (std i) = i := std_inj.mp (std_back _)

omit [Fintype I] in
open scoped Classical in
theorem legal_fin [Finite I] [Nonempty I] {α : Type*} {S : NSA.Space} [Law α S]
    (f : fixed I → α) (h : ∀ i, Legal (f i) := by intro i; legal) :
    Legal f := by
  cases nonempty_fintype I
  obtain ⟨a⟩ := ‹Nonempty I›
  have core (s : Finset I) :
      ∃ g : fixed I → α, Legal g ∧ ∀ i ∈ s, g (std i) = f (std i) := by
    induction s using Finset.induction_on with
    | empty =>
      have := h (std a)
      exact ⟨fun _ => f (std a), by legal, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,l,e⟩ := ih
      have := h (std i)
      refine ⟨fun j => if j = std i then f (std i) else g j, by legal, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with (rfl|hj)
      · simp
      by_cases a : j = i
      · simp [a]
      · simp [a,e j hj]
  obtain ⟨g,l,e⟩ := core Finset.univ
  have gf : g = f := funext fun i => by simpa using e (back i) (Finset.mem_univ _)
  rwa [← gf]

open scoped Classical in
theorem sum [Nonempty I] {G : Scale} (f : fixed I → G.R) :
    Scale.sum f = ∑ i, f (std i) := by
  have l := legal_fin f
  have core (s : Finset I) :
      Scale.sumOn (send s) f = ∑ i ∈ s, f (std i) := by
    induction s using Finset.induction_on with
    | empty => simp [empty, Scale.sumOn_empty l]
    | @insert i s h ih =>
      simp [insert_send, Finset.sum_insert h,
        Scale.sumOn_insert _ (show std i ∉ send s from by simp [mem_send,h]) l, ih]
  simpa [univ] using core Finset.univ

end OAI.NumberTheory.RankCircuits.MW.StdFinite
