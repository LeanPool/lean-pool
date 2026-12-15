/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Resetting a finite cylinder code

A positive, extension-consistent code induces fair one-letter wagers.
A bounded word suffices to run the code on consecutive fresh windows.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo

open scoped BigOperators
noncomputable section

variable {A : Type*}

/-- The bounded memory of a reset word code. -/
def ResetMemory (A : Type*) (K : ℕ) := {w : List A // w.length < K}

/-- Bounded words are indexed by a length and that many letters. -/
def resetMemoryEquiv (K : ℕ) : ResetMemory A K ≃ (Σ j : Fin K, Fin j.val → A) where
  toFun w := ⟨⟨w.val.length, w.property⟩, w.val.get⟩
  invFun p := ⟨List.ofFn p.2, by rw [List.length_ofFn]; exact p.1.isLt⟩
  left_inv w := by
    apply Subtype.ext
    exact List.ofFn_get w.val
  right_inv p := by
    obtain ⟨⟨n, hn⟩, f⟩ := p
    have he : (⟨(List.ofFn f).length, by simpa using hn⟩ : Fin K) = ⟨n, hn⟩ :=
      Fin.ext (List.length_ofFn)
    refine Sigma.ext he ?_
    apply Function.hfunext (congrArg (fun z : Fin K => Fin z.val) he)
    intro a b hab
    change (List.ofFn f).get a ≍ f b
    rw [List.get_ofFn]
    have hc {u v : ℕ} (e : u = v) (z : Fin u) : Fin.cast e z ≍ z := by
      cases e
      rfl
    have hx : Fin.cast (List.length_ofFn (f := f)) a ≍ a := hc _ _
    exact heq_of_eq (congrArg f (eq_of_heq (hx.trans hab)))

/-- Bounded words over a finite alphabet form a finite reset-memory type. -/
instance resetMemoryFintype [Fintype A] (K : ℕ) :
    Fintype (ResetMemory A K) :=
  Fintype.ofEquiv _ (resetMemoryEquiv K).symm

/-- One step stores the extended prefix, unless it just ended a chunk. -/
def resetMemoryStep {K : ℕ} (hK : 0 < K) (q : ResetMemory A K) (a : A) :
    ResetMemory A K :=
  if h : (q.val ++ [a]).length < K then ⟨q.val ++ [a], h⟩ else ⟨[], hK⟩

/-- Betting a code's conditional probability telescopes the word likelihood. -/
def codeWager (mass : List A → ℝ) (q : List A) (a : A) : ℝ :=
  mass (q ++ [a]) / mass q

/-- Ratios of positive consecutive cylinder masses are positive. -/
theorem codeWager_pos (mass : List A → ℝ) (hp : ∀ w, 0 < mass w)
    (q : List A) (a : A) : 0 < codeWager mass q a :=
  div_pos (hp _) (hp _)

/-- Extension consistency makes the conditional cylinder wagers sum to one. -/
theorem sum_codeWager [Fintype A] (mass : List A → ℝ) (hp : ∀ w, 0 < mass w)
    (hs : ∀ q, (∑ a, mass (q ++ [a])) = mass q) (q : List A) :
    ∑ a, codeWager mass q a = 1 := by
  simp only [codeWager, div_eq_mul_inv, ← Finset.sum_mul, hs, mul_inv_cancel₀ (hp q).ne']

/-- Product of actual one-letter wagers for a word, from current memory. -/
def resetWagerProduct (mass : List A → ℝ) {K : ℕ} (hK : 0 < K) :
    ResetMemory A K → List A → ℝ
  | _, [] => 1
  | q, a::w => codeWager mass q.val a *
      resetWagerProduct mass hK (resetMemoryStep hK q a) w

/-- At most one terminating reset is possible within the supplied word; on
its final edge the new state cannot affect the word likelihood. -/
theorem resetWagerProduct_eq_div (mass : List A → ℝ) (hp : ∀ w, 0 < mass w)
    {K : ℕ} (hK : 0 < K) (q : ResetMemory A K) (w : List A)
    (h : q.val.length + w.length ≤ K) :
    resetWagerProduct mass hK q w = mass (q.val ++ w) / mass q.val := by
  induction w generalizing q with
  | nil => simp [resetWagerProduct, (hp q.val).ne']
  | cons a w ih =>
    cases w with
    | nil => simp [resetWagerProduct, codeWager]
    | cons b w =>
      have hstore : (q.val ++ [a]).length < K := by
        simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega
      have hstep : resetMemoryStep hK q a = ⟨q.val ++ [a], hstore⟩ := by
        exact dite_eq_left hstore
      rw [resetWagerProduct, hstep]
      rw [ih ⟨q.val ++ [a], hstore⟩ (by
        simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega)]
      simp only [codeWager, List.append_assoc, List.singleton_append]
      field_simp [(hp q.val).ne', (hp (q.val ++ [a])).ne']

end
end Agafonov.Algthermo
