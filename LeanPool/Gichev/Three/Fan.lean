/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Cochain
public import Mathlib.Algebra.Group.Defs

/-!
# A parity argument for antipodal labels
-/

@[expose] public section

noncomputable section
namespace OddZero
variable {X : Type} [InvolutiveNeg X]
/-- The antipodal image of an ordered list of vertices. -/
def flipL (l : List X) := l.map Neg.neg
@[simp] lemma flip_cons (x : X) (l) : flipL (x::l) = -x :: flipL l := rfl
@[simp] lemma flip_flip (l : List X) : flipL (flipL l) = l := by simp [flipL]

/-- A sequence of cochains starting at one on the empty list, whose antipodal sums on admissible
simplices are the preceding coboundaries. -/
structure Tower (Good : List X → Prop) (f : ℕ → Co X) : Prop where
  start : f 0 [] = 1
  descend (n : ℕ) (l : List X) : l.length = n + 1 → Good l →
    f (n + 1) l + f (n + 1) (flipL l) = δ (f n) l

/-- The second list comes from choosing a sign independently for each entry of the first. -/
inductive Signed : List X → List X → Prop
  | nil : Signed [] []
  | cons {l s : List X} {x y : X} : Signed l s → (y = x ∨ y= -x) → Signed (x::l) (y::s)

lemma Signed.size {l s : List X} (h : Signed l s) : s.length = l.length := by
  induction h <;> simp_all

/-- The sum modulo two of a cochain over all sign choices on the given list. -/
def cross : List X → Co X → B
  | [], f => f []
  | x::l, f => cross l (fun s => f (x::s)) + cross l (fun s => f (-x::s))

lemma crossadd (l : List X) (f g : Co X) :
    cross l (fun s => f s + g s) = cross l f + cross l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    simp only [cross]
    rw [ih (fun s => f (x::s)) (fun s => g (x::s)),
      ih (fun s => f (-x::s)) (fun s => g (-x::s))]
    abel

lemma crossflip (l : List X) (f : Co X) :
    cross l (fun s => f (flipL s)) = cross l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [cross, flip_cons, neg_neg]
    rw [ih (fun s => f (-x::s)), ih (fun s => f (x::s)), add_comm]

lemma crossδ (l : List X) (f : Co X) : cross l (δ f) = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [cross, step, crossadd, ih, add_zero, twice]

lemma crosslocal {l : List X} {f g : Co X} (h : ∀ s, Signed l s → f s = g s) :
    cross l f = cross l g := by
  induction l generalizing f g with
  | nil => exact h [] .nil
  | cons x l ih =>
    rw [cross, cross]
    exact congrArg₂ (·+·) (ih (fun s hs => h (x::s) (.cons hs (Or.inl rfl))))
      (ih (fun s hs => h (-x::s) (.cons hs (Or.inr rfl))))

theorem parity {Good : List X → Prop} {f : ℕ → Co X} (hf : Tower Good f)
    (l : List X) (h : ∀ s, Signed l s → Good s)
    (mono : ∀ {s t : List X}, Good s → t ⊆ s → Good t) :
    cross l (f l.length) = 1 := by
  induction l with
  | nil => exact hf.start
  | cons x l ih =>
    have H (s : List X) (hs : Signed l s) := h (x::s) (.cons hs (.inl rfl))
    have recH := ih (fun s hs => mono (H s hs) (List.sublist_cons_self _ _).subset)
    let p : Co X := fun s => f (l.length + 1) (x::s)
    let q : Co X := fun s => f (l.length + 1) (-x::s)
    calc
      _ = cross l p + cross l q := rfl
      _ = cross l (fun s => p s + q (flipL s)) := by rw [crossadd, crossflip]
      _ = cross l (fun s => f l.length s + δ (fun t => f l.length (x::t)) s) := by
        apply crosslocal
        intro s hs
        exact hf.descend l.length (x::s) (by simp [hs.size]) (H s hs)
      _ = 1 := by rw [crossadd, crossδ, add_zero, recH]

lemma extract {l : List X} {f : Co X} (h : cross l f ≠ 0) : ∃ s, Signed l s ∧ f s ≠ 0 := by
  induction l generalizing f with
  | nil => exact ⟨[],.nil, h⟩
  | cons x l ih =>
    rw [cross] at h
    by_cases h1 : cross l (fun s => f (x::s)) = 0
    · rw [h1, zero_add] at h
      obtain ⟨s, hs, hh⟩ := ih h
      exact ⟨_,.cons hs (.inr rfl), hh⟩
    obtain ⟨s, hs, hh⟩ := ih h1
    exact ⟨_,.cons hs (.inl rfl), hh⟩

end OddZero
