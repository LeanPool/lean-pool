/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200FieldSearch
public import LeanPool.ConservedThermalRegister.C200FusedBinaryPrice

/-! # Metered finite-field search and inversion for the original binary word representation
Meters count base Boolean checks and component bit operations. Word storage, addressing and
the surrounding inner-code and likelihood-table work remain distinct from this primitive count. -/

@[expose] public section

namespace C200.Coding.Resource.Binary
/-- Short-circuiting finite search, retaining the bit-work charged by the predicates visited.
-/
def scan {α : Type*} (test : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let b := test x
    if b.1 then (some x, b.2 + 1)
    else
      let s := scan test xs;
      (s.1, b.2 + 1 + s.2)
theorem scan_spec {α : Type*} (test : α → Bool × ℕ) (xs : List α) (B : ℕ)
    (H : ∀ x ∈ xs, (test x).2 ≤ B) :
    (scan test xs).1 = xs.find? (fun a => (test a).1) ∧
      (scan test xs).2 ≤ xs.length * (B + 1) :=
  by
  induction xs with
  | nil => simp [scan]
  | cons a xs ih =>
    have ha := H a (by simp)
    obtain ⟨iv, ic⟩ := ih (fun x hx => H x (by simp [hx]))
    cases hb : (test a).1 <;> simp [scan, hb, iv, Nat.succ_mul] <;> omega
/-- Maximum bit checks for comparing two width-w words. -/
def same {w : ℕ} (a b : Word w) : Bool × ℕ :=
  (decide (a = b), w)
/-- Checked product comparison used by the inverse search. -/
def productTest {w : ℕ} (g a b : Word w) : Bool × ℕ :=
  let p := multiply g a b;
  let e := same p.1 (oneWord w);
  (e.1, p.2 + e.2)
/-- Search all potential inverse words, stopping on the first success. -/
def seekMeter {w : ℕ} (g a : Word w) :=
  scan (productTest g a) (alphabet w)
/-- Maximum cost to look up a possibly missing multiplicative inverse. -/
def lookupBudget (w : ℕ) :=
  C200.Protected.ArrayCore.binaryInversePrice w
theorem seekMeter_spec {w : ℕ} (g a : Word w) :
    (seekMeter g a).1 = seek g a ∧ (seekMeter g a).2 ≤ lookupBudget w :=
  by
  have h :=
    scan_spec (productTest g a) (alphabet w) (10 * w * w + w)
      (fun b _ => by
        change (multiply g a b).2 + w ≤ _
        exact Nat.add_le_add_right (multiply_spec g a b).2 _)
  simpa [seekMeter, productTest, same, seek, alphabet_length, lookupBudget,
    C200.Protected.ArrayCore.binaryInversePrice] using h
/-- True if the candidate modulus fails the test for this element. -/
def detectFailure {w : ℕ} (g a : Word w) : Bool × ℕ :=
  let z := same a (zeroWord w)
  if z.1 then (false, z.2 + 1)
  else
    let s := seekMeter g a;
    (!s.1.isSome, z.2 + 1 + s.2)
private theorem failure_spec {w : ℕ} (g a : Word w) :
    (detectFailure g a).1 = !(decide (a = zeroWord w) || (seek g a).isSome) ∧
      (detectFailure g a).2 ≤ w + 1 + lookupBudget w :=
  by
  obtain ⟨v, c⟩ := seekMeter_spec g a
  by_cases h : a = zeroWord w <;> simp [detectFailure, same, h, v]; omega
/-- Test a modulus and return actual charged work. -/
def checkMeter {w : ℕ} (g : Word w) : Bool × ℕ :=
  let s := scan (detectFailure g) (alphabet w)
  (!s.1.isSome, s.2 + 1)
/-- Worst case charged work per candidate modulus. -/
def checkBudget (w : ℕ) :=
  2 ^ w * (w + 1 + lookupBudget w + 1) + 1
theorem checkMeter_spec {w : ℕ} (g : Word w) :
    (checkMeter g).1 = accepted g ∧ (checkMeter g).2 ≤ checkBudget w :=
  by
  obtain ⟨v, c⟩ :=
    scan_spec (detectFailure g) (alphabet w) (w + 1 + lookupBudget w)
      (fun a _ => (failure_spec g a).2)
  simp only [alphabet_length] at c
  refine ⟨?_, by simpa [checkMeter, checkBudget] using Nat.add_le_add_right c 1⟩
  simp only [checkMeter, v, List.isSome_find?]
  simp [accepted, (failure_spec g _).1, List.all_eq_not_any_not]
/-- Meter all modulus candidates and the concrete inverse searches that test them. -/
def setupMeter (w : ℕ) :=
  scan checkMeter (alphabet w)
/-- The worst-case setup visits at most q moduli, q possible residues and q inverse words
per residue, with q = 2^w. This is polynomial in q rather than in w alone. -/
theorem setupMeter_spec (w : ℕ) :
    (setupMeter w).1 = fieldSearch w ∧ (setupMeter w).2 ≤ 2 ^ w * (checkBudget w + 1) :=
  by
  obtain ⟨v, c⟩ :=
    scan_spec (@checkMeter w) (alphabet w) (checkBudget w) (fun g _ => (checkMeter_spec g).2)
  simpa [setupMeter, fieldSearch, (checkMeter_spec _).1, alphabet_length] using And.intro v c
/-- Concrete inverse, including the zero-to-zero rule for a field. -/
def reciprocal {w : ℕ} (g a : Word w) : Word w × ℕ :=
  let b := same a (zeroWord w)
  if b.1 then (zeroWord w, b.2 + 1)
  else
    let s := seekMeter g a;
    (s.1.getD (zeroWord w), b.2 + 1 + s.2)
/-- The lookup realizes the mathematical inverse and has a uniform bit-work bound. -/
theorem reciprocal_spec {w : ℕ} (hw : 0 < w) (g a : Word w) (hg : accepted g = true) :
    letI := ((accepted_iff hw g).mp hg).toField
    val g (reciprocal g a).1 = (val g a)⁻¹ ∧ (reciprocal g a).2 ≤ w + 1 + lookupBudget w :=
  by
  let := ((accepted_iff hw g).mp hg).toField
  obtain ⟨v, c⟩ := seekMeter_spec g a
  by_cases h : a = zeroWord w
  · subst a; simp [reciprocal, same, val_zero]
  have has := List.all_eq_true.mp hg a (mem_alphabet a)
  have hs : (seek g a).isSome = true := by simpa [h] using has
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  have p := List.find?_some (show (alphabet w).find? _ = some b from hb)
  have hh : (multiply g a b).1 = oneWord w := of_decide_eq_true p
  have hmul : val g a * val g b = 1 :=
    ((multiply_spec g a b).1).symm.trans ((congrArg (val g) hh).trans (val_one hw g))
  simp only [reciprocal, same, h, decide_false, Bool.false_eq_true, ite_false, v, hb,
    Option.getD_some]
  exact ⟨eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hmul), Nat.add_le_add_left c _⟩
end C200.Coding.Resource.Binary
