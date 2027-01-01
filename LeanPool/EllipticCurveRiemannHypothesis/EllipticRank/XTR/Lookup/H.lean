/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lookup.Compile
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Tape

/-! # Internal lookup permutations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv

open NSA
variable {A S X Y : Obj.{0}} {m n : ℕˢ}

open scoped Classical in
/-- Word (highest index acts first). -/
@[internal] def hword (f : HFin n ⟶ᵢ HPerm X) : HPerm X :=
  ★(word f)

open scoped Classical in
/-- Word for address. -/
@[internal] def hproduct (f : HFin n ⟶ᵢ A ⟶ᵢ HPerm X) (a : A) : HPerm X :=
  ★(word fun i => f i a)

open scoped Classical in
/-- The internal permutation of `S ×ᵢ X` transferring `dirty p`. -/
@[internal] def hdirty (p : HPerm S) : HPerm (S ×ᵢ X) :=
  ★(dirty p)

open scoped Classical in
/-- The internal permutation of `S ×ᵢ X` transferring `ask p`, applying `p s` at address `s`. -/
@[internal] def hask (p : S ⟶ᵢ HPerm X) : HPerm (S ×ᵢ X) :=
  ★(ask p)

open scoped Classical in
/-- The internal permutation of `S ×ᵢ X` transferring `payload p`. -/
@[internal] def hpayload (p : HPerm X) : HPerm (S ×ᵢ X) :=
  ★(payload p)

open scoped Classical in
/-- The proposition that `p` respects the partition `k`: it preserves equality of `k`-values and,
when `strong`, fixes every `k`-value. -/
def HPres (k : X ⟶ᵢ Y) (strong : Bit) (p : HPerm X) :=
  (∀ x y, k (p x) = k (p y) ↔ k x = k y) ∧
    (strong = std true → ∀ x, k (p x) = k x)

open scoped Classical in
/-- The proposition that the family `f` consists of dirty permutations of a single `g`, or of an
addressed family `ask q` of partition-respecting permutations. -/
def HGate (k : X ⟶ᵢ Y) (strong : Bit) (f : A ⟶ᵢ HPerm (S ×ᵢ X)) :=
  (∃ g : HPerm S, ∀ a, f a = 1 ∨ f a = hdirty g) ∨
  (∃ q : S ⟶ᵢ HPerm X, (∀ s, HPres k strong (q s)) ∧ ∀ a, f a = hask q)

open scoped Classical in
/-- The hypernatural number `(4 * n) * ((m + 1) * (m + 1 + m))`. -/
abbrev hlength (m n : ℕˢ) := (4*n) * ((m+1) * (m+1+m))

open scoped Classical in
/-- Lift of compilation lemma. -/
theorem hlookup [ia : HFinite A] [is : HFinite S] [ix : HFinite X]
    (k : X ⟶ᵢ Y)
    (a : hcard A ≤ 2 ^ m) (s : 2 ^ (m * (m + 1)) ∣ hcard S)
    (x : hcard X ≤ 2 ^ n)
    (strong : Bit) (p : A ⟶ᵢ HPerm X) (ok : ∀ i, HPres k strong (p i)) :
    ∃ f : HFin (hlength m n) ⟶ᵢ A ⟶ᵢ HPerm (S ×ᵢ X),
      (∀ i, HGate k strong (f i)) ∧ ∀ i, hproduct f i = hpayload (p i) := by
  unfold HGate HPres
  unfold HPres at ok
  standardize with ia is ix a s x ok
  exact lookup k a s x strong p ok

open scoped Classical in
/-- Suffix products for telescoping; g(i) = f(i) * g(i+1). -/
@[internal] def hsuffix (f : HFin n ⟶ᵢ HPerm X) (i : ℕˢ) : HPerm X :=
  ★(((List.ofFn f).drop i).prod)

open scoped Classical in
lemma hsuffix_zero (f : HFin n ⟶ᵢ HPerm X) : hsuffix f 0 = hword f := by
  standardize; simp [word]

open scoped Classical in
lemma hsuffix_end (f : HFin n ⟶ᵢ HPerm X) : hsuffix f n = 1 := by
  standardize
  rw [List.drop_eq_nil_of_le (by simp)]
  rfl

open scoped Classical in
lemma hsuffix_mul (f : HFin n ⟶ᵢ HPerm X) (i) :
    hsuffix f (hval i) = f i * hsuffix f (hval i+1) := by
  standardize
  rw [List.drop_eq_getElem_cons (by simp)]
  rw [List.prod_cons,List.getElem_ofFn]; rfl

end OAI.NumberTheory.RankCircuits.XTR.Lookup
