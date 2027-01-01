/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Particle.Observe

/-! # Winning, losing and escaping events -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset

namespace Run
open ShelfModel Oracle

open scoped Classical in
/-- The event that the value at `f` does not lie strictly between `1` and the clock's `M`. -/
@[internal] def lost (f : Read) : Event :=
  ★[c := dial](fun x => ¬ (1 < x f ∧ x f < c.M))

open scoped Classical in
/-- The event that the value at `a` is at most `(1+e)` times that at `f`. -/
@[internal] def won (a f : Read) : Event :=
  ★[c := dial](fun x => x a ≤ (1+c.e)*x f)

namespace Trail

variable {r} {t : Trail r} {a f : Read}

open scoped Classical in
theorem loses (h : t.Knows (lost f)) : ¬Box (t.observer.eval f) := by
  obtain ⟨x,e,b⟩ := consistent (t.exactCost f) h
  unfold lost dial at b
  unfold Box ceiling
  rw [show precision - t.observer.eval f = t.residual f from sub_sub_cancel ..]
  standardize with e b
  rw [←e]; exact b

open scoped Classical in
theorem wins (h : t.Knows (won a f)) : Wins (t.observer.eval a) (t.observer.eval f) := by
  obtain ⟨x,e,g,b⟩ := consistent3 (t.exactCost a) (t.exactCost f) h
  unfold won dial at b
  have eq (x) : precision - t.observer.eval x = t.residual x := sub_sub_cancel ..
  unfold Wins
  rw [eq,eq]
  standardize with e g b
  rw [←e,←g]; exact b

end Trail

open scoped Classical in
/-- `a` is in the menu and the book deduces that it beats every `f` there. -/
@[internal] def Won (A : Book) (m : Menu) (a : Read) :=
  a ∈ m ∧ ∀ f ∈ m, ded A (won a f)

open scoped Classical in
/-- A viable extension of the origin book pins the vector `v` and shows that some menu item is lost.
-/
@[internal] def Escape (r : ℕˢ) (s : Anchor) (v : Vector) (m : Menu) :=
  ∃ B : Book, incl origin B ∧ viable B (cost r) ∧ ded B (pin s v) ∧
    ∃ f ∈ m, ded B (lost f)

open scoped Classical in
theorem reply {s : Anchor} {q : Calls} {A : Book} {r}
    (h : response A r (★((s, q)))) :
    ∃ v, ded A (pin s v) ∧
      ∀ m : Menu, ★(m ∈ q) → (∃ f, f ∈ m) →
        (∃ a, Won A m a) ∨ Escape r s v m := by
  standardize with h; exact h

open scoped Classical in
theorem witness {s v m} (e : Escape capacity s v m) :
    ∃ u : Observer True, (∀ f : Read, ★(f ∈ s) → u.eval f = precision - v f) ∧
      ∃ a ∈ m, ¬Box (u.eval a) := by
  obtain ⟨B,b,g,p,f,hf,l⟩ := e
  obtain ⟨t,lift⟩ := trail 0 B b (by simpa)
  refine ⟨_,?_,f,hf,Trail.loses (Trail.learns lift l)⟩
  intro a ha
  exact congrArg (precision - ·) (t.at_pin (Trail.learns lift p) a ha)

open scoped Classical in
theorem Trail.spec (t : Trail capacity) : Spec t.observer where
  opt q hq h := by
    obtain ⟨s,hs,guard⟩ := h
    obtain ⟨i,g⟩ := t.query hs hq
    obtain ⟨v,p,b⟩ := reply g
    have all (m : Menu) (hm : ★(m ∈ q)) : ∃ a, Won (t.stage i) m a := by
      apply (b m hm (guard t.observer (fun _ _ => rfl) m hm).1).resolve_right
      intro e
      obtain ⟨u,r,a,ha,no⟩ := witness e
      refine no ((guard u ?_ m hm).2 a ha)
      intro f hf
      rw [r f hf, ← t.at_pin ⟨i,p⟩ f hf]; rfl
    obtain ⟨pick,w⟩ : ∃ pick : Menu ⟶ᵢ Read,
        ∀ m : Menu, ★(m ∈ q) → Won (t.stage i) m (pick m) := by
      standardize with all
      choose! f hf using all; exact ⟨f,hf⟩
    exact ⟨pick,fun m hm => ⟨(w m hm).1,fun f hf =>
      Trail.wins ⟨i,(w m hm).2 f hf⟩⟩⟩

open scoped Classical in
/-- Sparse particle oracle. -/
theorem _root_.OAI.NumberTheory.RankCircuits.NSA.Oracle.ready : Ready :=
  let ⟨t⟩ := Run.first; ⟨t.observer,t.spec⟩

end Run
end OAI.NumberTheory.EllipticRank.Particle
