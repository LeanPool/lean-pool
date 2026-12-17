/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6OuterNativeReadback
public import LeanPool.ConservedThermalRegister.C200FieldMeter

/-! Exact binary specialization of the public fused-outer interface. -/

@[expose] public section

namespace C200.P6.Implementation
open C200.Coding.Resource.Binary

private theorem lowerRow_eq {k t : ℕ} (e : Word t) (v : Word ((k + 1) + t)) :
    Public.lowerRow e v = C200.Coding.Resource.lowerRow e v :=
  rfl

private theorem remain_eq {w : ℕ} (g : Word w) (n : ℕ) (v : Word (n + w)) :
    Public.remain g n v = remain g n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Public.remain, remain, lowerRow_eq, ih]

/-- The binary product has the same output and charged primitive count. -/
theorem binary_multiply_exact {w : ℕ} (g a b : Word w) :
    Public.multiply g a b = multiply g a b :=
  by
  have wide : Public.productWide a b = productWide a b := rfl
  simp only [Public.multiply, multiply, wide, remain_eq]

private theorem alphabet_eq (w : ℕ) : Public.alphabet w = alphabet w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [Public.alphabet, alphabet, ih]

private theorem scan_eq (test : X → Bool × ℕ) (xs : List X) :
    Public.scan test xs = scan test xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Public.scan, scan, ih]

private theorem productTest_eq {w : ℕ} (g a b : Word w) :
    Public.productTest g a b = productTest g a b :=
  by
  simp only [Public.productTest, productTest, binary_multiply_exact]
  rfl

private theorem seek_eq {w : ℕ} (g a : Word w) : Public.seekMeter g a = seekMeter g a := by
  simp only [Public.seekMeter, seekMeter, scan_eq, alphabet_eq, funext (productTest_eq g a)]

/-- The deterministic binary inverse search has the same output and fee,
including zero and every rejected modulus. -/
theorem binary_inverse_exact {w : ℕ} (g a : Word w) :
    Public.reciprocal g a = reciprocal g a :=
  by
  simp only [Public.reciprocal, reciprocal, seek_eq]
  rfl

private theorem failure_eq {w : ℕ} (g a : Word w) :
    Public.detectFailure g a = detectFailure g a :=
  by
  simp only [Public.detectFailure, detectFailure, seek_eq]
  rfl

private theorem check_eq {w : ℕ} (g : Word w) : Public.checkMeter g = checkMeter g := by
  simp only [Public.checkMeter, checkMeter, scan_eq, alphabet_eq, funext (failure_eq g)]

/-- The native modulus search and its separately billed setup coincide
with the public binary setup at every width. -/
theorem binary_setup_exact (w : ℕ) : Public.setupMeter w = setupMeter w := by
  simp only [Public.setupMeter, setupMeter, scan_eq, alphabet_eq, funext check_eq]

/-- Explicit binary operations implemented by the original native field-word
functions. It is meaningful even before a positive-width field proof. -/
def nativeWordOps {w : ℕ} (g : Word w) : C200.Protected.ArrayCore.Ops (Word w)
    where
  zero := zeroWord w
  one := oneWord w
  add := plus
  sub := fun a b => plus a (Vector.ofFn fun i => -b[i])
  mul := fun a b => (multiply g a b).1
  div := fun a b => (multiply g a (reciprocal g b).1).1
  nonzero := fun a => decide (a ≠ zeroWord w)

/-- One native binary setup call and one original fused execution give exactly
the same words and total metered fee as the stock-only public function. -/
theorem binary_outer_exact {w n : ℕ} (k t : ℕ) (nodes samples : Vector (Word w) n) :
    Public.fusedOuterReadout k t nodes samples =
      let setup := setupMeter w
      let g := setup.1.getD (zeroWord w)
      let r := C200.Protected.ArrayCore.outerBoth w (nativeWordOps g) k t nodes samples
      (r.data,
        C200.Protected.ArrayCore.paidRuntime setup.2
          (C200.Protected.ArrayCore.binaryPrimitivePrice w) r) :=
  by
  unfold Public.fusedOuterReadout
  rw [binary_setup_exact]
  dsimp only
  let g := (setupMeter w).1.getD (zeroWord w)
  have ho := outer_execution_exact w (nativeWordOps g) k t nodes samples
  have ops_eq :
    Public.wordOps g =
      ⟨(nativeWordOps g).zero, (nativeWordOps g).one, (nativeWordOps g).add,
        (nativeWordOps g).sub, (nativeWordOps g).mul, (nativeWordOps g).div,
        (nativeWordOps g).nonzero⟩ :=
    by
    simp only [Public.wordOps, nativeWordOps, binary_multiply_exact, binary_inverse_exact]
    rfl
  have h :=
    congrArg
      (fun out : Vector (Word w) k × ℕ × ℕ =>
        (out.1,
          out.2.1 + (setupMeter w).2 +
            out.2.2 * C200.Protected.ArrayCore.binaryPrimitivePrice w))
      ho.symm
  rw [show (setupMeter w).1.getD (Public.zeroWord w) = g from rfl, ops_eq]
  exact h

end C200.P6.Implementation
