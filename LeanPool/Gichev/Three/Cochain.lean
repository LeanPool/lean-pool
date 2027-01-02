/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.List.Basic

/-!
# Simplicial cochains and barycentric subdivision
-/

@[expose] public section

/- A mod-two proof by cochains on ordered simplices, including the empty face. -/
noncomputable section
namespace OddZero
/-- The field with two elements used for parity counts. -/
abbrev B := ZMod 2
/-- A cochain assigning a value modulo two to each ordered list of vertices. -/
abbrev Co (X : Type) := List X → B
variable {X Y : Type}
lemma twice (a : B) : a + a = 0 := by revert a; decide

/-- The coboundary obtained by summing over all single-vertex deletions modulo two. -/
def δ (f : Co X) : Co X
  | [] => 0
  | x :: l => f l + δ (fun s => f (x :: s)) l

@[simp] lemma δ_nil (f : Co X) : δ f [] = 0 := rfl
lemma step (f : Co X) (x : X) (l : List X) :
    δ f (x::l) = f l + δ (fun s => f (x::s)) l := rfl

lemma δsum (f g : Co X) (l : List X) :
    δ (fun s => f s + g s) l = δ f l + δ g l := by
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [step, step f, step g, ih (fun s => f (x::s)) (fun s => g (x::s))]
    abel

lemma δδ (f : Co X) (l : List X) : δ (δ f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [step]
    change δ f l + δ (fun s => f s + δ (fun t => f (x::t)) s) l = _
    rw [δsum, ih, add_zero, twice]

lemma δmap (a : X → Y) (f : Co Y) (l : List X) :
    δ f (l.map a) = δ (fun s => f (s.map a)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, step, step, ih];rfl

lemma δlocal {f g : Co X} {l : List X}
    (h : ∀ s : List X, s ⊆ l → s.length + 1 = l.length → f s = g s) : δ f l = δ g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [step, step, h l (List.subset_cons_of_subset x (by exact fun _ a => a)) rfl]
    congr 1
    apply ih
    intro s hs he
    exact h (x::s) (List.cons_subset_cons x hs) (by simp [he])

lemma face {f : Co X} {l : List X} (h : δ f l ≠ 0) :
    ∃ s : List X, s ⊆ l ∧ s.length + 1 = l.length ∧ f s ≠ 0 := by
  by_contra! h'
  have hz : δ (fun _ : List X => 0) l = 0 := by
    clear h h'
    induction l with
    | nil => rfl
    | cons x l ih => rw [step, zero_add]; exact ih
  exact h ((δlocal h').trans hz)

/-- Barycentric subdivision on cochains. The depth only needs to reach
the length of the simplex. -/
def sd (c : List X → X) : ℕ → Co X → Co X
  | 0, f => f
  | k + 1, f => fun l => if l = [] then f [] else
      δ (sd c k (fun s => f (c l :: s))) l
  termination_by n => n

@[simp] lemma sdnil (c : List X → X) (k) (f : Co X) : sd c k f [] = f [] := by
  cases k <;> simp [sd]

lemma sdstep (c : List X → X) (k) (f : Co X) {l : List X} (h : l ≠ []) :
    sd c (k + 1) f l = δ (sd c k (fun s => f (c l :: s))) l := by
  simp only [sd, h,↓reduceIte]

lemma sdadd (c : List X → X) (n) (a b : Co X) : sd c n (fun s => a s + b s) =
    fun s => sd c n a s + sd c n b s := by
  induction n generalizing a b with
  | zero => simp only [sd]
  | succ n hb =>
    funext s
    by_cases h : s = []
    · subst s; simp
    rw [sdstep _ _ _ h, sdstep _ _ a h, sdstep _ _ b h,
      hb (fun t => a (c s :: t)) (fun t => b (c s :: t)), δsum]

lemma sdδ (c : List X → X) (k) (f : Co X) (l : List X) :
    sd c (k + 1) (δ f) l = δ (sd c k f) l := by
  induction k generalizing f l with
  | zero =>
    by_cases h : l = []
    · subst l; simp
    rw [sdstep _ _ _ h]
    simp only [sd]
    change δ (fun s => f s + δ (fun u => f (c l::u)) s) l = δ f l
    rw [δsum, δδ, add_zero]
  | succ k ih =>
    by_cases h : l = []
    · subst l; simp
    rw [sdstep _ _ _ h]
    change δ (sd c (k + 1) (fun s => f s + δ (fun u => f (c l::u)) s)) l = _
    rw [sdadd, δsum, show sd c (k + 1) (δ (fun u => f (c l::u))) =
      δ (sd c k (fun u => f (c l::u))) from funext (ih _), δδ, add_zero]

lemma sdmap (c : List X → X) (a : X → X) (hc : ∀ l, c (l.map a) = a (c l))
    (n) (f : Co X) (l : List X) :
    sd c n f (l.map a) = sd c n (fun s => f (s.map a)) l := by
  induction n generalizing f l with
  | zero => simp only [sd]
  | succ n ih =>
    by_cases h : l = []
    · subst l; simp
    rw [sdstep _ _ _ (by simpa using h : l.map a ≠ []), hc, δmap, sdstep _ _ _ h]
    congr 1
    funext s
    rw [ih];rfl
end OddZero
