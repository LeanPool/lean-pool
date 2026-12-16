/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity.Finset

/-! Finite laws and products of independent group-valued variables. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset
open scoped Pointwise

/-- An expectation on a finite support, positive on every point of that support. -/
structure Law (G : Type) where
  /-- The finite set supporting the law. -/
  dom : Finset G
  /-- The expectation operator of the law. -/
  avg : (G → ℝ) → ℝ
  const (c : ℝ) : avg (fun _ => c) = c
  add (f g : G → ℝ) : avg (fun x => f x + g x) = avg f + avg g
  mul (c : ℝ) (f : G → ℝ) : avg (fun x => c * f x) = c * avg f
  mono {f g : G → ℝ} : (∀ x ∈ dom, f x ≤ g x) → avg f ≤ avg g
  strict {f : G → ℝ} : (∀ x ∈ dom, 0 ≤ f x) → (∃ x ∈ dom, 0 < f x) → 0 < avg f

namespace Law
variable {G : Type} (P : Law G)
attribute [simp] const

theorem congr {f g : G → ℝ} (h : ∀ x ∈ P.dom, f x = g x) : P.avg f = P.avg g :=
  le_antisymm (P.mono fun x hx => (h x hx).le) (P.mono fun x hx => (h x hx).ge)

theorem le {f : G → ℝ} {a : ℝ} (h : ∀ x ∈ P.dom, f x ≤ a) : P.avg f ≤ a :=
  (P.mono (g := fun _ => a) h).trans_eq (P.const a)

theorem ge {f : G → ℝ} {a : ℝ} (h : ∀ x ∈ P.dom, a ≤ f x) : a ≤ P.avg f :=
  (P.const a).symm.le.trans (P.mono h)

theorem nonempty : P.dom.Nonempty := by
  by_contra h
  have bad : P.avg (fun _ => 1) ≤ 0 := P.le fun x hx => (h ⟨x, hx⟩).elim
  rw [P.const] at bad
  exact not_le_of_gt one_pos bad

theorem exists_ge (f : G → ℝ) : ∃ x ∈ P.dom, P.avg f ≤ f x := by
  obtain ⟨x, hx, m⟩ := P.dom.exists_max_image f P.nonempty
  exact ⟨x, hx, P.le m⟩

theorem rmul (f : G → ℝ) (c : ℝ) : P.avg (fun x => f x * c) = P.avg f * c := by
  simpa only [mul_comm c] using P.mul c f

theorem sub (f g : G → ℝ) : P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (P.add f (fun x => -1 * g x)).trans (congrArg (P.avg f + ·) (P.mul (-1) g))

theorem sum {ι : Type} (s : Finset ι) (f : G → ι → ℝ) :
    P.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, P.avg (fun x => f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [sum_insert ha, P.add, ih]

theorem sq_le (f : G → ℝ) : P.avg f ^ 2 ≤ P.avg (fun x => f x ^ 2) := by
  have h : P.avg (fun x => 2 * P.avg f * f x) ≤ P.avg (fun x => f x ^ 2 + P.avg f ^ 2) :=
    P.mono fun x _ => by nlinarith [sq_nonneg (f x - P.avg f)]
  rw [P.mul, P.add, P.const] at h
  linarith

variable [DecidableEq G]

/-- The law concentrated at a single point. -/
def point (x : G) : Law G where
  dom := {x}
  avg f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h _ (mem_singleton_self _)
  strict _ h := by simpa using h

/-- The uniform probability law on a nonempty finite set. -/
def uniform (S : Finset G) (ne : S.Nonempty) : Law G where
  dom := S
  avg f := (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x
  const c := by
    have pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  add f g := by rw [sum_add_distrib, mul_add]
  mul c f := by rw [← mul_sum, mul_left_comm]
  mono h := mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
  strict h p := by
    have pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
    exact mul_pos (by positivity) (sum_pos' h p)

omit [DecidableEq G] in
theorem uniform_le {S : Finset G} (ne : S.Nonempty) (f : G → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) {x : G} (hx : x ∈ S) :
    f x ≤ S.card * (uniform S ne).avg f := by
  have pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  unfold uniform
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
  exact single_le_sum hf hx

/-- Mass of a point. -/
def prob (x : G) := P.avg (fun y => if y = x then 1 else 0)

theorem prob_nonneg (x : G) : 0 ≤ P.prob x := P.ge fun _ _ => by split <;> norm_num

theorem prob_le (x : G) : P.prob x ≤ 1 := P.le fun _ _ => by split <;> norm_num

theorem prob_pos {x : G} (hx : x ∈ P.dom) : 0 < P.prob x := by
  apply P.strict
  · intro y _; split <;> norm_num
  exact ⟨x, hx, by simp⟩

theorem expand (f : G → ℝ) : P.avg f = ∑ x ∈ P.dom, P.prob x * f x := by
  unfold prob
  simp_rw [← P.rmul]
  rw [← P.sum]
  apply P.congr
  intro x hx
  simp [ite_mul, hx]

omit [DecidableEq G] in
theorem swap (Q : Law G) (f : G → G → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  classical
  simp_rw [P.expand, Q.sum, Q.mul]

variable [Group G]

/-- Invariance of the law under inversion. -/
def Symm : Prop := ∀ f : G → ℝ, P.avg (fun x => f x⁻¹) = P.avg f

omit [DecidableEq G] in
theorem uniform_symm {S : Finset G} (ne : S.Nonempty) (inv : ∀ s ∈ S, s⁻¹ ∈ S) :
    (uniform S ne).Symm := by
  intro f
  unfold uniform
  dsimp only
  congr 1
  refine sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) inv inv ?_ ?_ ?_
  · intros; simp
  · intros; simp
  · intros; rfl

/-- The order matters for products of different laws. -/
def times (Q : Law G) : Law G where
  dom := P.dom * Q.dom
  avg f := P.avg fun x => Q.avg fun y => f (x * y)
  const c := by simp
  add f g := by simp only [Q.add, P.add]
  mul c f := by simp only [Q.mul, P.mul]
  mono h := P.mono fun _ hx => Q.mono fun _ hy => h _ (mul_mem_mul hx hy)
  strict h p := by
    obtain ⟨z, hz, hp⟩ := p
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
    exact P.strict (fun _ ha => Q.ge fun _ hb => h _ (mul_mem_mul ha hb))
      ⟨x, hx, Q.strict (fun _ hb => h _ (mul_mem_mul hx hb)) ⟨y, hy, hp⟩⟩

theorem times_avg (Q : Law G) (f : G → ℝ) :
    (P.times Q).avg f = P.avg fun x => Q.avg fun y => f (x * y) := rfl

theorem times_assoc (Q D : Law G) (f : G → ℝ) :
    ((P.times Q).times D).avg f = (P.times (Q.times D)).avg f := by
  simp only [times_avg, mul_assoc]

/-- The law of the product of `n` independent steps, starting at the identity. -/
def walk : ℕ → Law G
  | 0 => point 1
  | n + 1 => P.times (walk n)

@[simp] theorem walk_dom (n : ℕ) : (P.walk n).dom = P.dom ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P.dom * (P.walk n).dom = _
    rw [ih, pow_succ']

@[simp] theorem walk_zero (f : G → ℝ) : (P.walk 0).avg f = f 1 := rfl

theorem walk_succ (n : ℕ) (f : G → ℝ) :
    (P.walk (n + 1)).avg f = P.avg fun s => (P.walk n).avg fun y => f (s * y) := rfl

theorem walk_add (m n : ℕ) (f : G → ℝ) :
    (P.walk (m + n)).avg f = (P.walk m).avg fun x => (P.walk n).avg fun y => f (x * y) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih => simp only [Nat.succ_add, walk_succ, ih, mul_assoc]

@[simp] theorem walk_one (f : G → ℝ) : (P.walk 1).avg f = P.avg f := by
  simp only [walk_succ, walk_zero, mul_one]

theorem walk_last (n : ℕ) (f : G → ℝ) :
    (P.walk (n + 1)).avg f = (P.walk n).avg fun x => P.avg fun s => f (x * s) := by
  simp only [walk_add, walk_one]

theorem walk_symm (sym : P.Symm) (n : ℕ) : (P.walk n).Symm := by
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [walk_succ, walk_last]
    simp only [mul_inv_rev]
    calc
      _ = P.avg (fun s => (P.walk n).avg (fun x => f (x * s⁻¹))) :=
        P.congr fun s _ => ih (fun x => f (x * s⁻¹))
      _ = _ := by
        rw [P.swap (P.walk n) (fun s x => f (x * s⁻¹))]
        exact (P.walk n).congr fun x _ => sym (fun s => f (x * s))

end Law
end BGT.Walks
