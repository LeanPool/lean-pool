/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.BaseExpr
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Iv

/-!
# C-B3: the kernel checker for the reduced base condition (core-only)

The generic base gap of `QStab/Cert/BaseExpr.lean` is evaluated in the outward-rounded interval arithmetic `Iv`
of `QStab/Stage2/Cont/Cert/Iv.lean` (scale `S = 2^64`; soundness `QStab/Stage2/Cont/Cert/IvSound.lean`):

* `ivArith : Arith Iv` (`ofRat n d` encloses `n/d` by `[⌊nS/d⌋, ⌈nS/d⌉]`; the other operations are those of `Iv`);
* `pieceOK coef mem a b`: the enclosure of the gap over `r ∈ [a/S, b/S]` is positive (`Iv.posB`);
* `chkCell coef idx R0 R1 (b₀ :: b₁ :: … :: bₙ)`: `b₀/S ≤ R0/10⁴`, every piece `[bᵢ/S, bᵢ₊₁/S]` passes, and
  `R1/10⁴ ≤ bₙ/S`. Hence the gap is positive on `[R0/10⁴, R1/10⁴]` (`QStab/Cert/BaseSound.lean`).

The breakpoints are found by an untrusted adaptive bisection (`scratch/cb3/gen.py`, an exact mirror of these
definitions) and re-checked by the kernel (`QStab/Cert/BaseData*.lean`, `decide +kernel`).
-/

@[expose] public section

namespace QStab.Sec9.CB3

open QStab.Sec9 QStab.Cont.Cert

/-- Enclosure of `n / d` at scale `S`: `[⌊nS/d⌋, ⌈nS/d⌉]` (`bad` if `d = 0`). -/
def ivOfRat (n : Int) (d : Nat) : Iv :=
  cond (Nat.beq d 0) Iv.bad ⟨fdN (Int.mul n (Int.ofNat S)) d, cdN (Int.mul n (Int.ofNat S)) d, true⟩

/-- The interval arithmetic `Iv` as an `Arith`. -/
def ivArith : Arith Iv where
  ofRat := ivOfRat
  add := Iv.add
  neg := Iv.neg
  mul := Iv.mul
  inv := Iv.inv
  sqrt := Iv.sqrt
  sq := Iv.sq

/-- The piece `[a/S, b/S]` passes: the interval enclosure of the gap over it is positive. -/
def pieceOK (coef : List Int) (mem : Nat → Bool) (a b : Nat) : Bool :=
  Iv.posB (baseGap ivArith coef mem (Iv.cst (Int.ofNat a) (Int.ofNat b)))

/-- All pieces `[a, b₁], [b₁, b₂], …` pass and the last breakpoint covers `R1/10⁴`. -/
def chkPieces (coef : List Int) (mem : Nat → Bool) (R1 : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | a, [b] => pieceOK coef mem a b && Nat.ble (Nat.mul R1 S) (Nat.mul b 10000)
  | a, b :: c :: rest => pieceOK coef mem a b && chkPieces coef mem R1 b (c :: rest)

/-- The checker for one cell `[R0/10⁴, R1/10⁴]` and one representative `idx`, with breakpoints `b₀ :: bs`. -/
def chkCell (coef : List Int) (idx R0 R1 : Nat) : List Nat → Bool
  | [] => false
  | b0 :: rest => Nat.ble (Nat.mul b0 10000) (Nat.mul R0 S) && chkPieces coef (memOf idx) R1 b0 rest

end QStab.Sec9.CB3
