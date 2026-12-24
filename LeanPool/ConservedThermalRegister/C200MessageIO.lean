/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdBinaryCode

/-! # Counted field-vector message IO on the actual chosen inner code -/

@[expose] public section

namespace C200.Coding
open C200.Coding.Resource C200.Coding.Resource.Binary C200.Coding.InnerBits
  C200.Coding.InnerScan
open Polynomial U3 Finset
variable {F : Type*} [Field F]

/-- Horner evaluation of a raw message coefficient vector, also recording the
number of field multiplications/additions (including leading zeros). -/
def hornerMsg : (m : ℕ) → (Fin m → F) → F → F × ℕ
  | 0, _, _ => (0, 0)
  | m + 1, a, x =>
    let v := hornerMsg m (fun i => a i.succ) x;
    (a 0 + x * v.1, v.2 + 2)

/-- The decoder's finite coefficients and the encoder's polynomial notation
refer to the same message, with exactly 2m field operations per point. -/
theorem hornerMsg_spec (m : ℕ) (a : Fin m → F) (x : F) :
    hornerMsg m a x = ((Resource.poly a).eval x, 2 * m) := by
  induction m with
  | zero => simp [hornerMsg, Resource.poly]
  | succ m ih =>
    rw [hornerMsg, ih]
    apply Prod.ext
    · simp only [Resource.poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [Fin.sum_univ_succ (fun i : Fin (m + 1) => a i * x ^ i.val)]
      simp [Fin.val_succ, pow_succ, Finset.mul_sum, mul_left_comm, mul_comm]
    · simp [Nat.mul_add]

/-- The stored command for an arbitrary raw binary-field coefficient message,
with concrete field arithmetic, retained-index assignment and native charge inversion. -/
def encodeMsg {L k m n b w : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w) (tab : Tables L k (2 ^ w))
    (room : 2 ^ w ≤ tab.kept.card) (msg : Fin m → Word w) : Fin (n * L + b) → Bool :=
  letI := wordField hw
  placeBuf b
    (fun i : Fin n => tab.centers[keptMap tab.kept room (hornerMsg m msg (nodes space i)).1])

/-- Read back the coefficient at each message coordinate using only observed
global charges, exact hard decisions and the verified binary field solver. -/
def decodeMsg {L k m n b w : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w) (tab : Tables L k (2 ^ w))
    (z : ℕ) (y : Fin (k + 1) → G (n * L + b)) : Fin m → Word w :=
  letI := wordField hw
  let ys := (observedBuf y).1
  let hard := fun i : Fin n => observedSymbol (b := b) tab (backMap tab.kept) ys i
  let arr := (binaryDecode hw m z (nodes space) hard).1
  fun i => arr[i]

/-- A finite theorem about the final message estimator: whenever the original
polynomial observer succeeds, every reported vector coefficient agrees exactly. -/
theorem message_succeeds {L k m n b w : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w)
    (tab : Tables L k (2 ^ w)) (z : ℕ) (msg : Fin m → Word w)
    (y : Fin (k + 1) → G (n * L + b)) :
    letI := wordField hw
    let hard := fun i : Fin n =>
      observedSymbol (b := b) tab (backMap tab.kept) (observedBuf y).1 i
    Resource.vpoly (binaryDecode hw m z (nodes space) hard).1 = Resource.poly msg →
      decodeMsg hw space tab z y = msg :=
  by
  intro hard eq; funext i
  let := wordField hw
  have coef := congrArg (fun f : (Word w)[X] => f.coeff i.val) eq
  simpa only [Resource.vpoly, poly_coeff, decodeMsg] using coef

end C200.Coding
