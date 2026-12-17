/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200FieldMeter
public import LeanPool.ConservedThermalRegister.C200OuterObservable
public import Mathlib.Algebra.Field.MinimalAxioms

/-! # The actual bounded decoder over an executable binary-field instance
The implementation specializes the exact outer decoder to binary words with explicit
addition, multiplication and search-based inversion. -/

@[expose] public section

namespace C200.Coding.Resource.Binary
open Polynomial
/-- Negation of a polynomial-basis bit vector. -/
def negate {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun i => -a[i]
theorem val_neg {w : ℕ} (g a : Word w) : val g (negate a) = -val g a := by
  unfold val
  rw [← map_neg]; congr 1; ext i; by_cases hi : i < w <;> simp [negate, vector_coeff, hi]
/-- Native field operations. Algebraic identities transport through the verified bijection,
but no inverse transport or abstract finite-field datum occurs in executable code. -/
@[instance_reducible]
def fieldOfWords {w : ℕ} (hw : 0 < w) (g : Word w) (hg : accepted g = true) :
    Field (Word w) := by
  letI : Add (Word w) := ⟨plus⟩
  letI : Mul (Word w) := ⟨fun a b => (multiply g a b).1⟩
  letI : Neg (Word w) := ⟨negate⟩
  letI : Inv (Word w) := ⟨fun a => (reciprocal g a).1⟩
  letI : Zero (Word w) := ⟨zeroWord w⟩
  letI : One (Word w) := ⟨oneWord w⟩
  let hf := (accepted_iff hw g).mp hg
  letI := hf.toField
  have va (a b : Word w) : val g (a + b) = val g a + val g b := val_plus g a b
  have vm (a b : Word w) : val g (a * b) = val g a * val g b := (multiply_spec g a b).1
  have vn (a : Word w) : val g (-a) = -val g a := val_neg g a
  have vi (a : Word w) : val g (a⁻¹) = (val g a)⁻¹ := (reciprocal_spec hw g a hg).1
  have vz : val g 0 = 0 := val_zero g
  have vo : val g 1 = 1 := val_one hw g
  have inj := (word_bijective g).injective
  refine Field.ofMinimalAxioms _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b c; apply inj; simp only [va, add_assoc]
  · intro a; apply inj; simp [va, vz]
  · intro a; apply inj; simp [va, vn, vz]
  · intro a b c; apply inj; simp only [vm, mul_assoc]
  · intro a b; apply inj; simp only [vm, mul_comm]
  · intro a; apply inj; simp [vm, vo]
  · intro a ha; apply inj; rw [vm, vi, vo, mul_inv_cancel₀]; intro hz;
    exact ha (inj (hz.trans vz.symm))
  · apply inj; simp [vi, vz]
  · intro a b c; apply inj; simp only [vm, va, mul_add]
  · exact ⟨0, 1, fun h => zero_ne_one (vz.symm.trans ((congrArg (val g) h).trans vo))⟩
/-- Return the native monic modulus even at the degenerate width-zero boundary. -/
def selected (w : ℕ) :=
  (setupMeter w).1.getD (zeroWord w)
theorem selected_accepted {w : ℕ} (hw : 0 < w) : accepted (selected w) = true :=
  by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (fieldSearch_total hw)
  have hs := (setupMeter_spec w).1
  simp only [selected, hs, hg, Option.getD_some]
  exact List.find?_some hg
/-- Binary alphabet for the same efficient decoding interface used in the proof. -/
@[instance_reducible]
def wordField {w : ℕ} (hw : 0 < w) : Field (Word w) :=
  fieldOfWords hw (selected w) (selected_accepted hw)
/-- Every charged field primitive of the outer decoder fits in this many bit arithmetic/check
steps: division calls a finite inverse scan followed by one schoolbook multiplication. -/
def fieldOpBudget (w : ℕ) : ℕ :=
  w + 1 + lookupBudget w + 10 * w * w + w + 1
/-- Set up the field once and perform outer decoding with native binary primitive operations.
The meter uses the uniform worst-case cost for each field op; container access is separate. -/
def binaryDecode {w n : ℕ} (hw : 0 < w) (k t : ℕ) (nodes input : Fin n → Word w) :
    Vector (Word w) k × ℕ :=
  let setup := setupMeter w
  let g := setup.1.getD (zeroWord w)
  letI := fieldOfWords hw g (selected_accepted hw)
  let out := outerDecode k t nodes input
  (out.1, setup.2 + out.2 * fieldOpBudget w)
/-- Same output as the original Welch--Berlekamp receiver on all input words, including
outside the unique decoding radius. Polynomial in q=2^w, w, n, k and t. -/
theorem binaryDecode_spec {w n : ℕ} (hw : 0 < w) (k t : ℕ) (nodes input : Fin n → Word w) :
    letI := wordField hw
    (binaryDecode hw k t nodes input).1 = (wbMessage k t nodes input).1 ∧
      (binaryDecode hw k t nodes input).2 ≤
        2 ^ w * (checkBudget w + 1) +
          (n * (k + 4 * t + 1) + 2 * (n + 1) * (k + t + t) * (k + t + t + 1) + 2 * k * t) *
            fieldOpBudget w :=
  by
  let := wordField hw
  have h := outerDecode_spec k t nodes input
  exact ⟨h.1, Nat.add_le_add (setupMeter_spec w).2 (Nat.mul_le_mul_right _ h.2)⟩
end C200.Coding.Resource.Binary
