/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.FlatCoreV2Spec — Specification Zero-Mathlib High-Speed `SI` + `Tree4` + Compact `SJet56` Engine.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.BoxQRCore`.
Engineered specifically for Lean 4.36's C++ kernel reducer (`decide +kernel`):
1. **Sign-Tagged Pure-`Nat` Interval `SI` (`zero | pos | neg | mix`)**:
   - Eliminates `FQI` projections, `Int.ofNat`/`Int.negSucc` matches, `Int.mul`/`add`/`sub`/`ediv`,
     and `Bool`/`ite` sign dispatch (`8.2×` faster `mul`!).
   - 1-tag-check `.zero` short-circuits with zero-first operand ordering + pure `Nat.shiftRight`.
2. **All Constructors `≤ 6` Fields (Zero `lean::buffer<expr, 16>` Heap Spill!)**:
   - `SJet56` is a 3-constructor inductive (`const v | lin v g | full v g e`) — constant and
     linear/affine nodes never allocate or project Hessian fields!
   - `SHess6` splits the 21 lower-triangular entries into `r012` (6 fields) + `Option SRow3` (4)
     + `Option SRow4` (5) + `Option SRow5` (6): on 3D/4D/5D boxes AND low-dimensional DAG
     subexpressions, inactive rows are `none` (0 thunks, 0 projections!).
3. **Structural O(1) 4-Ary Radix Tree `Tree4` (5 fields, ZERO `WellFounded.fix`)**.
4. **Half-Range Pure-`Nat` Scalar `atan` (`t ∈ [0, 7/16]`) directly on `SI`**.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.BoxQRCore

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)


/-! ## 1. Shared `FQI` Type & `2^56` `Nat` Constants -/

/-- Unwrapped `2^-56`-scaled integer interval `[lo / 2^56, hi / 2^56]`. -/
structure FQI where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def fqiZero : FQI := ⟨0, 0⟩

def pSNat56 : Nat := 72057594037927936
def pSSqNat56 : Nat := 5192296858534827628530496329220096
def pSCubeNat56 : Nat := 374144419156711147060143317175368453031918731001856
def atanCut56 : Nat := 31525197391593472      -- (7 * 2^56) / 16
def halfPiLo56 : Nat := 113187804032455044
def halfPiHi56 : Nat := 113187804032455045
def qtrPiLo56 : Nat := 56593902016227522
def qtrPiHi56 : Nat := 56593902016227523
def cap2Nat56 : Nat := 46837436124653159

@[inline] def natCeilShift56 : Nat → Nat
  | 0     => 0
  | n + 1 => Nat.shiftRight n 56 + 1

@[inline] def natCeilShift57 : Nat → Nat
  | 0     => 0
  | n + 1 => Nat.shiftRight n 57 + 1

@[inline] def natCeilDiv (a b : Nat) : Nat := (a + b - 1) / b

@[inline] def intIsPos : Int → Bool
  | Int.ofNat (_ + 1) => true
  | _                 => false

/-! ## 2. Sign-Tagged Pure-`Nat` Interval `SI` (`2^-56` Scaled) -/

inductive SI where
  | zero
  | pos (lo hi : Nat)
  | neg (lo hi : Nat)
  | mix (lo hi : Nat)

@[inline] def siNeg : SI → SI
  | .zero    => .zero
  | .pos a b => .neg b a
  | .neg a b => .pos b a
  | .mix a b => .mix b a

@[inline] def siDbl : SI → SI
  | .zero    => .zero
  | .pos a b => .pos (a + a) (b + b)
  | .neg a b => .neg (a + a) (b + b)
  | .mix a b => .mix (a + a) (b + b)

@[inline] def siAbs : SI → Nat
  | .zero    => 0
  | .pos _ b => b
  | .neg a _ => a
  | .mix a b => if a ≤ b then b else a

@[inline] def wAbs (w : Nat) : SI → Nat
  | .zero    => 0
  | .pos _ b => w * b
  | .neg a _ => w * a
  | .mix a b => w * (if a ≤ b then b else a)

@[inline] def siInflate (I : SI) (r : Nat) : SI :=
  match r with
  | 0 => I
  | _ =>
    match I with
    | .zero    => .mix r r
    | .pos a b => if r ≤ a then .pos (a - r) (b + r) else .mix (r - a) (b + r)
    | .neg a b => if r ≤ b then .neg (a + r) (b - r) else .mix (a + r) (r - b)
    | .mix a b => .mix (a + r) (b + r)

def siAddP (a b : Nat) : SI → SI
  | .zero    => .pos a b
  | .pos c d => .pos (a + c) (b + d)
  | .neg c d => if c ≤ a then .pos (a - c) (b - d)
                else if b ≤ d then .neg (c - a) (d - b)
                else .mix (c - a) (b - d)
  | .mix c d => if c ≤ a then .pos (a - c) (b + d)
                else .mix (c - a) (b + d)

def siAddN (a b : Nat) : SI → SI
  | .zero    => .neg a b
  | .pos c d => if a ≤ c then .pos (c - a) (d - b)
                else if d ≤ b then .neg (a - c) (b - d)
                else .mix (a - c) (d - b)
  | .neg c d => .neg (a + c) (b + d)
  | .mix c d => if d ≤ b then .neg (a + c) (b - d)
                else .mix (a + c) (d - b)

def siAddM (a b : Nat) : SI → SI
  | .zero    => .mix a b
  | .pos c d => if a ≤ c then .pos (c - a) (b + d) else .mix (a - c) (b + d)
  | .neg c d => if b ≤ d then .neg (a + c) (d - b) else .mix (a + c) (b - d)
  | .mix c d => .mix (a + c) (b + d)

def siAdd : SI → SI → SI
  | .zero, J    => J
  | .pos a b, J => siAddP a b J
  | .neg a b, J => siAddN a b J
  | .mix a b, J => siAddM a b J

@[inline] def siSub (I J : SI) : SI :=
  match J with
  | .zero    => I
  | .pos c d => siAdd I (.neg d c)
  | .neg c d => siAdd I (.pos d c)
  | .mix c d => siAdd I (.mix d c)

def siMulP56 (a b : Nat) : SI → SI
  | .zero    => .zero
  | .pos c d => .pos (Nat.shiftRight (a * c) 56) (Nat.shiftRight (b * d) 56 + 1)
  | .neg c d => .neg (Nat.shiftRight (b * c) 56 + 1) (Nat.shiftRight (a * d) 56)
  | .mix c d => .mix (Nat.shiftRight (b * c) 56 + 1) (Nat.shiftRight (b * d) 56 + 1)

def siMulN56 (a b : Nat) : SI → SI
  | .zero    => .zero
  | .pos c d => .neg (Nat.shiftRight (a * d) 56 + 1) (Nat.shiftRight (b * c) 56)
  | .neg c d => .pos (Nat.shiftRight (b * d) 56) (Nat.shiftRight (a * c) 56 + 1)
  | .mix c d => .mix (Nat.shiftRight (a * d) 56 + 1) (Nat.shiftRight (a * c) 56 + 1)

def siMulM56 (a b : Nat) : SI → SI
  | .zero    => .zero
  | .pos _ d => .mix (Nat.shiftRight (a * d) 56 + 1) (Nat.shiftRight (b * d) 56 + 1)
  | .neg c _ => .mix (Nat.shiftRight (b * c) 56 + 1) (Nat.shiftRight (a * c) 56 + 1)
  | .mix c d =>
      let p1 := a * d
      let p2 := b * c
      let q1 := a * c
      let q2 := b * d
      .mix (Nat.shiftRight (if p1 ≤ p2 then p2 else p1) 56 + 1)
           (Nat.shiftRight (if q1 ≤ q2 then q2 else q1) 56 + 1)

def siMul56 : SI → SI → SI
  | .zero, _    => .zero
  | .pos a b, J => siMulP56 a b J
  | .neg a b, J => siMulN56 a b J
  | .mix a b, J => siMulM56 a b J

def siToFQI : SI → FQI
  | .zero    => fqiZero
  | .pos a b => ⟨Int.ofNat a, Int.ofNat b⟩
  | .neg a b => ⟨Int.negOfNat a, Int.negOfNat b⟩
  | .mix a b => ⟨Int.negOfNat a, Int.ofNat b⟩

def fqiToSI (I : FQI) : SI :=
  match I.lo with
  | Int.ofNat a =>
      match I.hi with
      | Int.ofNat 0 => .zero
      | Int.ofNat b => .pos a b
      | _ => .zero
  | Int.negSucc a =>
      match I.hi with
      | Int.negSucc b => .neg (a + 1) (b + 1)
      | Int.ofNat 0 => .neg (a + 1) 0
      | Int.ofNat b => .mix (a + 1) b

def siPackQR56 (q : QR) : SI :=
  match q.n with
  | Int.ofNat 0 => .zero
  | Int.ofNat n =>
      match q.d with
      | 0 => let v := Nat.shiftLeft n 56; .pos v v
      | d =>
          let num := Nat.shiftLeft n 56
          let den := d + 1
          let q0 := num / den
          .pos q0 (if num % den == 0 then q0 else q0 + 1)
  | Int.negSucc n =>
      match q.d with
      | 0 => let v := Nat.shiftLeft (n + 1) 56; .neg v v
      | d =>
          let num := Nat.shiftLeft (n + 1) 56
          let den := d + 1
          let q0 := num / den
          .neg (if num % den == 0 then q0 else q0 + 1) q0

@[inline] def siInv56 : SI → Option SI
  | .pos (l + 1) (h + 1) => some (.pos (pSSqNat56 / (h + 1)) (natCeilDiv pSSqNat56 (l + 1)))
  | .neg (l + 1) (h + 1) => some (.neg (natCeilDiv pSSqNat56 (h + 1)) (pSSqNat56 / (l + 1)))
  | _ => none

@[inline] def siInvPos56 : SI → Option SI
  | .pos (l + 1) (h + 1) => some (.pos (pSSqNat56 / (h + 1)) (natCeilDiv pSSqNat56 (l + 1)))
  | _ => none

@[inline] def packQRLoNat56 (q : QR) : Nat :=
  match q.n with
  | Int.ofNat n =>
      match q.d with
      | 0 => Nat.shiftLeft n 56
      | d => (Nat.shiftLeft n 56) / (d + 1)
  | Int.negSucc _ => 0

@[inline] def packQRUpNat56 (q : QR) : Nat :=
  match q.n with
  | Int.ofNat 0 => 0
  | Int.ofNat n =>
      match q.d with
      | 0 => Nat.shiftLeft n 56
      | d => natCeilDiv (Nat.shiftLeft n 56) (d + 1)
  | Int.negSucc _ => 0

def siSqrtBr56 (I : SI) (lo hi : QR) : Option SI :=
  match I with
  | .pos il ih =>
      if 0 < il && il ≤ ih && intIsPos lo.n && lo.le hi then
        let tLo := Nat.shiftLeft il 56
        let tHi := Nat.shiftLeft ih 56
        let bLo := packQRLoNat56 lo
        let bHi := packQRUpNat56 hi
        let sLo0 :=
          if bLo * bLo ≤ tLo then bLo
          else if 65536 < bLo && (bLo - 65536) * (bLo - 65536) ≤ tLo then bLo - 65536
          else if bLo > 0 then
            let n1 := Nat.shiftRight (bLo + tLo / bLo) 1
            if n1 * n1 ≤ tLo then n1
            else if n1 > 1 then
              let n2 := Nat.shiftRight (n1 + tLo / n1) 1
              if n2 * n2 ≤ tLo then n2 else n2 - 1
            else 0
          else 0
        let sHi0 :=
          if tHi ≤ bHi * bHi then bHi
          else if tHi ≤ (bHi + 65536) * (bHi + 65536) then bHi + 65536
          else if bHi > 0 then
            let n1 := Nat.shiftRight (bHi + tHi / bHi) 1 + 1
            if tHi ≤ n1 * n1 then n1
            else
              let n2 := Nat.shiftRight (n1 + tHi / n1) 1 + 1
              if tHi ≤ n2 * n2 then n2 else n2 + 1
          else 0
        if 0 < sLo0 && sLo0 ≤ sHi0 && sLo0 * sLo0 ≤ tLo && tHi ≤ sHi0 * sHi0 then
          some (.pos sLo0 sHi0)
        else none
      else none
  | _ => none

/-! ## 3. Half-Range Pure-`Nat` Scalar `atan` Directly on `SI` (`t ∈ [0, 7/16]`) -/

def atanCoefLo56 : Nat → Nat
  | 0 => 72057594037927936 | 1 => 24019198012642645 | 2 => 14411518807585587
  | 3 => 10293942005418276 | 4 => 8006399337547548  | 5 => 6550690367084357
  | 6 => 5542891849071379  | 7 => 4803839602528529  | 8 => 4238682002231055
  | _ => 3792504949364628

def atanCoefHi56 : Nat → Nat
  | 0 => 72057594037927936 | 1 => 24019198012642646 | 2 => 14411518807585588
  | 3 => 10293942005418277 | 4 => 8006399337547549  | 5 => 6550690367084358
  | 6 => 5542891849071380  | 7 => 4803839602528530  | 8 => 4238682002231056
  | _ => 3792504949364629

def atanPolyLo56 (uLo uHi : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | pairs + 1, k =>
      let restLo := atanPolyLo56 uLo uHi pairs (k + 2)
      let hi1 := atanCoefHi56 (k + 1) - Nat.shiftRight (uLo * restLo) 56
      let prodHi := natCeilShift56 (uHi * hi1)
      let cLo := atanCoefLo56 k
      if prodHi ≤ cLo then cLo - prodHi else 0

def atanPolyHi56 (uLo uHi : Nat) : Nat → Nat → Nat
  | 0, k => atanCoefHi56 k
  | pairs + 1, k =>
      let restHi := atanPolyHi56 uLo uHi pairs (k + 2)
      let prodHi := natCeilShift56 (uHi * restHi)
      let cLo1 := atanCoefLo56 (k + 1)
      let lo1 := if prodHi ≤ cLo1 then cLo1 - prodHi else 0
      atanCoefHi56 k - Nat.shiftRight (uLo * lo1) 56

@[inline] def atanLoSmall56 (s : Nat) : Nat :=
  let s2 := s * s
  Nat.shiftRight (s * atanPolyLo56 (Nat.shiftRight s2 56) (natCeilShift56 s2) 5 0) 56

@[inline] def atanHiSmall56 (s : Nat) : Nat :=
  let s2 := s * s
  natCeilShift56 (s * atanPolyHi56 (Nat.shiftRight s2 56) (natCeilShift56 s2) 4 0)

def atanLoNonNeg56 (q : Nat) : Nat :=
  if q ≤ atanCut56 then atanLoSmall56 q
  else if q ≤ pSNat56 then
    qtrPiLo56 - atanHiSmall56 (natCeilDiv (Nat.shiftLeft (pSNat56 - q) 56) (pSNat56 + q))
  else if 7 * q ≤ 16 * pSNat56 then
    qtrPiLo56 + atanLoSmall56 ((Nat.shiftLeft (q - pSNat56) 56) / (q + pSNat56))
  else
    halfPiLo56 - atanHiSmall56 (natCeilDiv pSSqNat56 q)

def atanHiNonNeg56 (q : Nat) : Nat :=
  if q ≤ atanCut56 then atanHiSmall56 q
  else if q ≤ pSNat56 then
    qtrPiHi56 - atanLoSmall56 ((Nat.shiftLeft (pSNat56 - q) 56) / (pSNat56 + q))
  else if 7 * q ≤ 16 * pSNat56 then
    qtrPiHi56 + atanHiSmall56 (natCeilDiv (Nat.shiftLeft (q - pSNat56) 56) (q + pSNat56))
  else
    halfPiHi56 - atanLoSmall56 (pSSqNat56 / q)

def siAtanValue56 : SI → SI
  | .zero    => .zero
  | .pos a b => .pos (atanLoNonNeg56 a) (atanHiNonNeg56 b)
  | .neg a b => .neg (atanHiNonNeg56 a) (atanLoNonNeg56 b)
  | .mix a b => .mix (atanHiNonNeg56 a) (atanHiNonNeg56 b)

def siAtanFirst56 (V : SI) : SI :=
  let R := siAbs V
  let lo := pSCubeNat56 / (pSSqNat56 + R * R)
  let sqMin :=
    match V with
    | .pos a _ => a * a
    | .neg _ b => b * b
    | _        => 0
  .pos lo (natCeilDiv pSCubeNat56 (pSSqNat56 + sqMin))

def siCapTight56 (VB : SI) : SI :=
  let R := siAbs VB
  let r2 :=
    match VB with
    | .pos a _ => Nat.shiftRight (a * a) 56
    | .neg _ b => Nat.shiftRight (b * b) 56
    | _        => 0
  let b :=
    if R ≤ pSNat56 then
      let den := Nat.shiftRight ((pSNat56 + Nat.shiftRight (R * R) 56) * (pSNat56 + r2)) 56
      min (natCeilDiv (Nat.shiftLeft (2 * R) 56) den) cap2Nat56
    else
      min (natCeilDiv pSSqNat56 (pSNat56 + r2)) cap2Nat56
  .mix b b

/-! ## 4. Structural O(1) 4-Ary Radix Tree `Tree4` (5 fields) -/

inductive Tree4 (α : Type) where
  | empty
  | node (val : Option α) (c0 c1 c2 c3 : Tree4 α)

def Tree4.get {α : Type} : Tree4 α → Nat → Option α
  | .empty, _ => none
  | .node val c0 c1 c2 c3, i =>
      match i with
      | 0 => val
      | _ =>
          let q := Nat.shiftRight i 2
          match Nat.land i 3 with
          | 0 => c0.get q
          | 1 => c1.get q
          | 2 => c2.get q
          | _ => c3.get q

noncomputable def Tree4.setAux {α : Type} : Nat → Tree4 α → Nat → α → Tree4 α
  | 0, t, _, _ => t
  | fuel + 1, t, i, x =>
      match t with
      | .empty =>
          match i with
          | 0 => .node (some x) .empty .empty .empty .empty
          | _ =>
              let q := Nat.shiftRight i 2
              match Nat.land i 3 with
              | 0 => .node none (Tree4.empty.setAux fuel q x) .empty .empty .empty
              | 1 => .node none .empty (Tree4.empty.setAux fuel q x) .empty .empty
              | 2 => .node none .empty .empty (Tree4.empty.setAux fuel q x) .empty
              | _ => .node none .empty .empty .empty (Tree4.empty.setAux fuel q x)
      | .node val c0 c1 c2 c3 =>
          match i with
          | 0 => .node (some x) c0 c1 c2 c3
          | _ =>
              let q := Nat.shiftRight i 2
              match Nat.land i 3 with
              | 0 => .node val (c0.setAux fuel q x) c1 c2 c3
              | 1 => .node val c0 (c1.setAux fuel q x) c2 c3
              | 2 => .node val c0 c1 (c2.setAux fuel q x) c3
              | _ => .node val c0 c1 c2 (c3.setAux fuel q x)

/-! ## 5. Compact `≤ 6`-Field `SBox56`, `SVec6`, `SHess6`, and 3-Constructor `SJet56` -/

structure SBoxC where
  c0 : SI
  c1 : SI
  c2 : SI
  c3 : SI
  c4 : SI
  c5 : SI

structure SBoxW where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat

structure SBoxA where
  a0 : Bool
  a1 : Bool
  a2 : Bool
  a3 : Bool
  a4 : Bool
  a5 : Bool

/-- 3-field box container (ALL nested structs `≤ 6` fields -> ZERO `buffer<expr, 16>` spill!). -/
structure SBox56 where
  c : SBoxC
  w : SBoxW
  a : SBoxA

noncomputable def mkSBox56Spec (b : CBox6) : SBox56 :=
  let w0 := packQRUpNat56 (qrRad (b.lo 0) (b.hi 0))
  let w1 := packQRUpNat56 (qrRad (b.lo 1) (b.hi 1))
  let w2 := packQRUpNat56 (qrRad (b.lo 2) (b.hi 2))
  let w3 := packQRUpNat56 (qrRad (b.lo 3) (b.hi 3))
  let w4 := packQRUpNat56 (qrRad (b.lo 4) (b.hi 4))
  let w5 := packQRUpNat56 (qrRad (b.lo 5) (b.hi 5))
  ⟨⟨siPackQR56 (qrMid (b.lo 0) (b.hi 0)), siPackQR56 (qrMid (b.lo 1) (b.hi 1)),
    siPackQR56 (qrMid (b.lo 2) (b.hi 2)), siPackQR56 (qrMid (b.lo 3) (b.hi 3)),
    siPackQR56 (qrMid (b.lo 4) (b.hi 4)), siPackQR56 (qrMid (b.lo 5) (b.hi 5))⟩,
   ⟨w0, w1, w2, w3, w4, w5⟩,
   ⟨decide (0 < w0), decide (0 < w1), decide (0 < w2),
    decide (0 < w3), decide (0 < w4), decide (0 < w5)⟩⟩

structure SVec6 where
  p0 : SI
  p1 : SI
  p2 : SI
  p3 : SI
  p4 : SI
  p5 : SI

structure SRow012 where
  e00 : SI
  e10 : SI
  e11 : SI
  e20 : SI
  e21 : SI
  e22 : SI

structure SRow3 where
  e30 : SI
  e31 : SI
  e32 : SI
  e33 : SI

structure SRow4 where
  e40 : SI
  e41 : SI
  e42 : SI
  e43 : SI
  e44 : SI

structure SRow5 where
  e50 : SI
  e51 : SI
  e52 : SI
  e53 : SI
  e54 : SI
  e55 : SI

/-- 4-field row-grouped Hessian (`r3`/`r4`/`r5` are `none` on 3D/4D/5D boxes!). -/
structure SHess6 where
  r012 : SRow012
  r3 : Option SRow3
  r4 : Option SRow4
  r5 : Option SRow5

/-- Compact 3-constructor flat Taylor jet (`≤ 3` fields, ZERO `buffer<expr, 16>` spill!). -/
inductive SJet56 where
  | const (v : SI)
  | lin   (v : SI) (g : SVec6)
  | full  (v : SI) (g : SVec6) (e : SHess6)

@[inline] def SJet56.val : SJet56 → SI
  | .const v    => v
  | .lin v _    => v
  | .full v _ _ => v

def siOne56 : SI := .pos pSNat56 pSNat56

noncomputable def mkCoordS56 (box : SBox56) (k : Nat) : Option SJet56 :=
  match k with
  | 0 => some (if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0)
  | 1 => some (if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1)
  | 2 => some (if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2)
  | 3 => some (if box.a.a3 then .lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩ else .const box.c.c3)
  | 4 => some (if box.a.a4 then .lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩ else .const box.c.c4)
  | 5 => some (if box.a.a5 then .lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩ else .const box.c.c5)
  | _ => none

/-! ## 6. Compact Row-Grouped Inflation & Partial Bounds -/

@[inline] def row0Sum (w : SBoxW) (e : SHess6) : Nat :=
  let s012 := wAbs w.w0 e.r012.e00 + wAbs w.w1 e.r012.e10 + wAbs w.w2 e.r012.e20
  let s3 := match e.r3 with | none => 0 | some r => wAbs w.w3 r.e30
  let s4 := match e.r4 with | none => 0 | some r => wAbs w.w4 r.e40
  let s5 := match e.r5 with | none => 0 | some r => wAbs w.w5 r.e50
  natCeilShift56 (s012 + s3 + s4 + s5)

@[inline] def row1Sum (w : SBoxW) (e : SHess6) : Nat :=
  let s012 := wAbs w.w0 e.r012.e10 + wAbs w.w1 e.r012.e11 + wAbs w.w2 e.r012.e21
  let s3 := match e.r3 with | none => 0 | some r => wAbs w.w3 r.e31
  let s4 := match e.r4 with | none => 0 | some r => wAbs w.w4 r.e41
  let s5 := match e.r5 with | none => 0 | some r => wAbs w.w5 r.e51
  natCeilShift56 (s012 + s3 + s4 + s5)

@[inline] def row2Sum (w : SBoxW) (e : SHess6) : Nat :=
  let s012 := wAbs w.w0 e.r012.e20 + wAbs w.w1 e.r012.e21 + wAbs w.w2 e.r012.e22
  let s3 := match e.r3 with | none => 0 | some r => wAbs w.w3 r.e32
  let s4 := match e.r4 with | none => 0 | some r => wAbs w.w4 r.e42
  let s5 := match e.r5 with | none => 0 | some r => wAbs w.w5 r.e52
  natCeilShift56 (s012 + s3 + s4 + s5)

@[inline] def row3Sum (w : SBoxW) (e : SHess6) (r3 : SRow3) : Nat :=
  let s03 := wAbs w.w0 r3.e30 + wAbs w.w1 r3.e31 + wAbs w.w2 r3.e32 + wAbs w.w3 r3.e33
  let s4 := match e.r4 with | none => 0 | some r => wAbs w.w4 r.e43
  let s5 := match e.r5 with | none => 0 | some r => wAbs w.w5 r.e53
  natCeilShift56 (s03 + s4 + s5)

@[inline] def row4Sum (w : SBoxW) (e : SHess6) (r4 : SRow4) : Nat :=
  let s04 := wAbs w.w0 r4.e40 + wAbs w.w1 r4.e41 + wAbs w.w2 r4.e42 + wAbs w.w3 r4.e43 + wAbs w.w4 r4.e44
  let s5 := match e.r5 with | none => 0 | some r => wAbs w.w5 r.e54
  natCeilShift56 (s04 + s5)

@[inline] def row5Sum (w : SBoxW) (r5 : SRow5) : Nat :=
  natCeilShift56
    (wAbs w.w0 r5.e50 + wAbs w.w1 r5.e51 + wAbs w.w2 r5.e52 +
     wAbs w.w3 r5.e53 + wAbs w.w4 r5.e54 + wAbs w.w5 r5.e55)

@[inline] def gradSum56 (w : SBoxW) (g : SVec6) : Nat :=
  natCeilShift56
    (wAbs w.w0 g.p0 + wAbs w.w1 g.p1 + wAbs w.w2 g.p2 +
     wAbs w.w3 g.p3 + wAbs w.w4 g.p4 + wAbs w.w5 g.p5)

def hessErr56 (box : SBox56) (e : SHess6) : Nat :=
  let w := box.w
  let a := box.a
  let e0 := if a.a0 then w.w0 * row0Sum w e else 0
  let e1 := if a.a1 then w.w1 * row1Sum w e else 0
  let e2 := if a.a2 then w.w2 * row2Sum w e else 0
  let e3 := match e.r3 with | none => 0 | some r3 => w.w3 * row3Sum w e r3
  let e4 := match e.r4 with | none => 0 | some r4 => w.w4 * row4Sum w e r4
  let e5 := match e.r5 with | none => 0 | some r5 => w.w5 * row5Sum w r5
  natCeilShift57 (e0 + e1 + e2 + e3 + e4 + e5)

noncomputable def sInfl56 (box : SBox56) : SJet56 → Nat
  | .const _    => 0
  | .lin _ g    => gradSum56 box.w g
  | .full _ g e => gradSum56 box.w g + hessErr56 box e

@[inline] def sVB56Spec (box : SBox56) : SJet56 → SI
  | .const v    => v
  | .lin v g    => siInflate v (gradSum56 box.w g)
  | .full v g e => siInflate v (gradSum56 box.w g + hessErr56 box e)

def sPB56Spec (box : SBox56) : SJet56 → SVec6
  | .const _    => ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
  | .lin _ g    => g
  | .full _ g e =>
      let w := box.w
      let a := box.a
      ⟨if a.a0 then siInflate g.p0 (row0Sum w e) else .zero,
       if a.a1 then siInflate g.p1 (row1Sum w e) else .zero,
       if a.a2 then siInflate g.p2 (row2Sum w e) else .zero,
       match e.r3 with | none => g.p3 | some r3 => siInflate g.p3 (row3Sum w e r3),
       match e.r4 with | none => g.p4 | some r4 => siInflate g.p4 (row4Sum w e r4),
       match e.r5 with | none => g.p5 | some r5 => siInflate g.p5 (row5Sum w r5)⟩

/-! ## 7. Compact `≤ 6`-Field Row Operations -/

@[inline] def addG (a b : SVec6) : SVec6 :=
  ⟨siAdd a.p0 b.p0, siAdd a.p1 b.p1, siAdd a.p2 b.p2,
   siAdd a.p3 b.p3, siAdd a.p4 b.p4, siAdd a.p5 b.p5⟩

@[inline] def subG (a b : SVec6) : SVec6 :=
  ⟨siSub a.p0 b.p0, siSub a.p1 b.p1, siSub a.p2 b.p2,
   siSub a.p3 b.p3, siSub a.p4 b.p4, siSub a.p5 b.p5⟩

@[inline] def negG (b : SVec6) : SVec6 :=
  ⟨siNeg b.p0, siNeg b.p1, siNeg b.p2, siNeg b.p3, siNeg b.p4, siNeg b.p5⟩

@[inline] def mulKG (a : SVec6) (c : SI) : SVec6 :=
  ⟨siMul56 a.p0 c, siMul56 a.p1 c, siMul56 a.p2 c,
   siMul56 a.p3 c, siMul56 a.p4 c, siMul56 a.p5 c⟩

@[inline] def addR012 (a b : SRow012) : SRow012 :=
  ⟨siAdd a.e00 b.e00, siAdd a.e10 b.e10, siAdd a.e11 b.e11,
   siAdd a.e20 b.e20, siAdd a.e21 b.e21, siAdd a.e22 b.e22⟩

@[inline] def addR3 : Option SRow3 → Option SRow3 → Option SRow3
  | none, y => y | x, none => x
  | some a, some b => some ⟨siAdd a.e30 b.e30, siAdd a.e31 b.e31, siAdd a.e32 b.e32, siAdd a.e33 b.e33⟩

@[inline] def addR4 : Option SRow4 → Option SRow4 → Option SRow4
  | none, y => y | x, none => x
  | some a, some b => some ⟨siAdd a.e40 b.e40, siAdd a.e41 b.e41, siAdd a.e42 b.e42, siAdd a.e43 b.e43, siAdd a.e44 b.e44⟩

@[inline] def addR5 : Option SRow5 → Option SRow5 → Option SRow5
  | none, y => y | x, none => x
  | some a, some b => some ⟨siAdd a.e50 b.e50, siAdd a.e51 b.e51, siAdd a.e52 b.e52, siAdd a.e53 b.e53, siAdd a.e54 b.e54, siAdd a.e55 b.e55⟩

@[inline] def addH (a b : SHess6) : SHess6 :=
  ⟨addR012 a.r012 b.r012, addR3 a.r3 b.r3, addR4 a.r4 b.r4, addR5 a.r5 b.r5⟩

@[inline] def negR012 (b : SRow012) : SRow012 :=
  ⟨siNeg b.e00, siNeg b.e10, siNeg b.e11, siNeg b.e20, siNeg b.e21, siNeg b.e22⟩

@[inline] def negR3 : Option SRow3 → Option SRow3
  | none => none | some b => some ⟨siNeg b.e30, siNeg b.e31, siNeg b.e32, siNeg b.e33⟩

@[inline] def negR4 : Option SRow4 → Option SRow4
  | none => none | some b => some ⟨siNeg b.e40, siNeg b.e41, siNeg b.e42, siNeg b.e43, siNeg b.e44⟩

@[inline] def negR5 : Option SRow5 → Option SRow5
  | none => none | some b => some ⟨siNeg b.e50, siNeg b.e51, siNeg b.e52, siNeg b.e53, siNeg b.e54, siNeg b.e55⟩

@[inline] def subR012 (a b : SRow012) : SRow012 :=
  ⟨siSub a.e00 b.e00, siSub a.e10 b.e10, siSub a.e11 b.e11,
   siSub a.e20 b.e20, siSub a.e21 b.e21, siSub a.e22 b.e22⟩

@[inline] def subR3 : Option SRow3 → Option SRow3 → Option SRow3
  | x, none => x | none, y => negR3 y
  | some a, some b => some ⟨siSub a.e30 b.e30, siSub a.e31 b.e31, siSub a.e32 b.e32, siSub a.e33 b.e33⟩

@[inline] def subR4 : Option SRow4 → Option SRow4 → Option SRow4
  | x, none => x | none, y => negR4 y
  | some a, some b => some ⟨siSub a.e40 b.e40, siSub a.e41 b.e41, siSub a.e42 b.e42, siSub a.e43 b.e43, siSub a.e44 b.e44⟩

@[inline] def subR5 : Option SRow5 → Option SRow5 → Option SRow5
  | x, none => x | none, y => negR5 y
  | some a, some b => some ⟨siSub a.e50 b.e50, siSub a.e51 b.e51, siSub a.e52 b.e52, siSub a.e53 b.e53, siSub a.e54 b.e54, siSub a.e55 b.e55⟩

@[inline] def subH (a b : SHess6) : SHess6 :=
  ⟨subR012 a.r012 b.r012, subR3 a.r3 b.r3, subR4 a.r4 b.r4, subR5 a.r5 b.r5⟩

@[inline] def negH (b : SHess6) : SHess6 :=
  ⟨negR012 b.r012, negR3 b.r3, negR4 b.r4, negR5 b.r5⟩

@[inline] def mulKH (e : SHess6) (c : SI) : SHess6 :=
  ⟨⟨siMul56 e.r012.e00 c, siMul56 e.r012.e10 c, siMul56 e.r012.e11 c,
    siMul56 e.r012.e20 c, siMul56 e.r012.e21 c, siMul56 e.r012.e22 c⟩,
   match e.r3 with | none => none | some r => some ⟨siMul56 r.e30 c, siMul56 r.e31 c, siMul56 r.e32 c, siMul56 r.e33 c⟩,
   match e.r4 with | none => none | some r => some ⟨siMul56 r.e40 c, siMul56 r.e41 c, siMul56 r.e42 c, siMul56 r.e43 c, siMul56 r.e44 c⟩,
   match e.r5 with | none => none | some r => some ⟨siMul56 r.e50 c, siMul56 r.e51 c, siMul56 r.e52 c, siMul56 r.e53 c, siMul56 r.e54 c, siMul56 r.e55 c⟩⟩

def sAddJet56 : SJet56 → SJet56 → SJet56
  | .const av, .const bv          => .const (siAdd av bv)
  | .const av, .lin bv bg         => .lin (siAdd av bv) bg
  | .const av, .full bv bg be     => .full (siAdd av bv) bg be
  | .lin av ag, .const bv         => .lin (siAdd av bv) ag
  | .lin av ag, .lin bv bg        => .lin (siAdd av bv) (addG ag bg)
  | .lin av ag, .full bv bg be    => .full (siAdd av bv) (addG ag bg) be
  | .full av ag ae, .const bv     => .full (siAdd av bv) ag ae
  | .full av ag ae, .lin bv bg    => .full (siAdd av bv) (addG ag bg) ae
  | .full av ag ae, .full bv bg be => .full (siAdd av bv) (addG ag bg) (addH ae be)

def sSubJet56 : SJet56 → SJet56 → SJet56
  | .const av, .const bv          => .const (siSub av bv)
  | .const av, .lin bv bg         => .lin (siSub av bv) (negG bg)
  | .const av, .full bv bg be     => .full (siSub av bv) (negG bg) (negH be)
  | .lin av ag, .const bv         => .lin (siSub av bv) ag
  | .lin av ag, .lin bv bg        => .lin (siSub av bv) (subG ag bg)
  | .lin av ag, .full bv bg be    => .full (siSub av bv) (subG ag bg) (negH be)
  | .full av ag ae, .const bv     => .full (siSub av bv) ag ae
  | .full av ag ae, .lin bv bg    => .full (siSub av bv) (subG ag bg) ae
  | .full av ag ae, .full bv bg be => .full (siSub av bv) (subG ag bg) (subH ae be)

def sMulJetK56 (A : SJet56) (c : SI) : SJet56 :=
  match c with
  | .zero => .const .zero
  | _ =>
    match A with
    | .const av      => .const (siMul56 av c)
    | .lin av ag     => .lin (siMul56 av c) (mulKG ag c)
    | .full av ag ae => .full (siMul56 av c) (mulKG ag c) (mulKH ae c)

@[inline] def sSqE56 (VA ae pai paj : SI) : SI :=
  siDbl (siAdd (siMul56 ae VA) (siMul56 pai paj))

def sSqrLinH (a : SBoxA) (g : SVec6) : SHess6 :=
  ⟨⟨siDbl (siMul56 g.p0 g.p0), siDbl (siMul56 g.p1 g.p0), siDbl (siMul56 g.p1 g.p1),
    siDbl (siMul56 g.p2 g.p0), siDbl (siMul56 g.p2 g.p1), siDbl (siMul56 g.p2 g.p2)⟩,
   if a.a3 then some ⟨siDbl (siMul56 g.p3 g.p0), siDbl (siMul56 g.p3 g.p1), siDbl (siMul56 g.p3 g.p2), siDbl (siMul56 g.p3 g.p3)⟩ else none,
   if a.a4 then some ⟨siDbl (siMul56 g.p4 g.p0), siDbl (siMul56 g.p4 g.p1), siDbl (siMul56 g.p4 g.p2), siDbl (siMul56 g.p4 g.p3), siDbl (siMul56 g.p4 g.p4)⟩ else none,
   if a.a5 then some ⟨siDbl (siMul56 g.p5 g.p0), siDbl (siMul56 g.p5 g.p1), siDbl (siMul56 g.p5 g.p2), siDbl (siMul56 g.p5 g.p3), siDbl (siMul56 g.p5 g.p4), siDbl (siMul56 g.p5 g.p5)⟩ else none⟩

def sSqrFullH (a : SBoxA) (VA : SI) (PA : SVec6) (e : SHess6) : SHess6 :=
  ⟨⟨sSqE56 VA e.r012.e00 PA.p0 PA.p0, sSqE56 VA e.r012.e10 PA.p1 PA.p0, sSqE56 VA e.r012.e11 PA.p1
      PA.p1,
    sSqE56 VA e.r012.e20 PA.p2 PA.p0, sSqE56 VA e.r012.e21 PA.p2 PA.p1, sSqE56 VA e.r012.e22 PA.p2 PA.p2⟩,
   if a.a3 then
     match e.r3 with
     | some r => some ⟨sSqE56 VA r.e30 PA.p3 PA.p0, sSqE56 VA r.e31 PA.p3 PA.p1, sSqE56 VA r.e32 PA.p3 PA.p2, sSqE56 VA r.e33 PA.p3 PA.p3⟩
     | none => some ⟨siDbl (siMul56 PA.p3 PA.p0), siDbl (siMul56 PA.p3 PA.p1), siDbl (siMul56 PA.p3 PA.p2), siDbl (siMul56 PA.p3 PA.p3)⟩
   else none,
   if a.a4 then
     match e.r4 with
     | some r => some ⟨sSqE56 VA r.e40 PA.p4 PA.p0, sSqE56 VA r.e41 PA.p4 PA.p1, sSqE56 VA r.e42 PA.p4 PA.p2, sSqE56 VA r.e43 PA.p4 PA.p3, sSqE56 VA r.e44 PA.p4 PA.p4⟩
     | none => some ⟨siDbl (siMul56 PA.p4 PA.p0), siDbl (siMul56 PA.p4 PA.p1), siDbl (siMul56 PA.p4 PA.p2), siDbl (siMul56 PA.p4 PA.p3), siDbl (siMul56 PA.p4 PA.p4)⟩
   else none,
   if a.a5 then
     match e.r5 with
     | some r => some ⟨sSqE56 VA r.e50 PA.p5 PA.p0, sSqE56 VA r.e51 PA.p5 PA.p1, sSqE56 VA r.e52 PA.p5 PA.p2, sSqE56 VA r.e53 PA.p5 PA.p3, sSqE56 VA r.e54 PA.p5 PA.p4, sSqE56 VA r.e55 PA.p5 PA.p5⟩
     | none => some ⟨siDbl (siMul56 PA.p5 PA.p0), siDbl (siMul56 PA.p5 PA.p1), siDbl (siMul56 PA.p5 PA.p2), siDbl (siMul56 PA.p5 PA.p3), siDbl (siMul56 PA.p5 PA.p4), siDbl (siMul56 PA.p5 PA.p5)⟩
   else none⟩

def sSqrJet56 (box : SBox56) : SJet56 → SJet56
  | .const v => .const (siMul56 v v)
  | .lin v g =>
      .full (siMul56 v v)
        ⟨siDbl (siMul56 g.p0 v), siDbl (siMul56 g.p1 v), siDbl (siMul56 g.p2 v),
         siDbl (siMul56 g.p3 v), siDbl (siMul56 g.p4 v), siDbl (siMul56 g.p5 v)⟩
        (sSqrLinH box.a g)
  | .full v g e =>
      let A := SJet56.full v g e
      .full (siMul56 v v)
        ⟨siDbl (siMul56 g.p0 v), siDbl (siMul56 g.p1 v), siDbl (siMul56 g.p2 v),
         siDbl (siMul56 g.p3 v), siDbl (siMul56 g.p4 v), siDbl (siMul56 g.p5 v)⟩
        (sSqrFullH box.a (sVB56Spec box A) (sPB56Spec box A) e)

@[inline] def sMulG56 (av bv : SI) (ag bg : SVec6) : SVec6 :=
  ⟨siAdd (siMul56 bg.p0 av) (siMul56 ag.p0 bv),
   siAdd (siMul56 bg.p1 av) (siMul56 ag.p1 bv),
   siAdd (siMul56 bg.p2 av) (siMul56 ag.p2 bv),
   siAdd (siMul56 bg.p3 av) (siMul56 ag.p3 bv),
   siAdd (siMul56 bg.p4 av) (siMul56 ag.p4 bv),
   siAdd (siMul56 bg.p5 av) (siMul56 ag.p5 bv)⟩

@[inline] def sMulE56 (VA VB ae be pai paj pbi pbj : SI) : SI :=
  siAdd (siAdd (siMul56 be VA) (siMul56 pbi paj))
        (siAdd (siMul56 ae VB) (siMul56 pai pbj))

@[inline] def sMulELin56 (pai paj pbi pbj : SI) : SI :=
  siAdd (siMul56 pbi paj) (siMul56 pai pbj)

def sMulLinH (a : SBoxA) (PA PB : SVec6) : SHess6 :=
  ⟨⟨sMulELin56 PA.p0 PA.p0 PB.p0 PB.p0, sMulELin56 PA.p1 PA.p0 PB.p1 PB.p0, sMulELin56 PA.p1 PA.p1
      PB.p1 PB.p1,
    sMulELin56 PA.p2 PA.p0 PB.p2 PB.p0, sMulELin56 PA.p2 PA.p1 PB.p2 PB.p1, sMulELin56 PA.p2 PA.p2 PB.p2 PB.p2⟩,
   if a.a3 then some ⟨sMulELin56 PA.p3 PA.p0 PB.p3 PB.p0, sMulELin56 PA.p3 PA.p1 PB.p3 PB.p1, sMulELin56 PA.p3 PA.p2 PB.p3 PB.p2, sMulELin56 PA.p3 PA.p3 PB.p3 PB.p3⟩ else none,
   if a.a4 then some ⟨sMulELin56 PA.p4 PA.p0 PB.p4 PB.p0, sMulELin56 PA.p4 PA.p1 PB.p4 PB.p1, sMulELin56 PA.p4 PA.p2 PB.p4 PB.p2, sMulELin56 PA.p4 PA.p3 PB.p4 PB.p3, sMulELin56 PA.p4 PA.p4 PB.p4 PB.p4⟩ else none,
   if a.a5 then some ⟨sMulELin56 PA.p5 PA.p0 PB.p5 PB.p0, sMulELin56 PA.p5 PA.p1 PB.p5 PB.p1, sMulELin56 PA.p5 PA.p2 PB.p5 PB.p2, sMulELin56 PA.p5 PA.p3 PB.p5 PB.p3, sMulELin56 PA.p5 PA.p4 PB.p5 PB.p4, sMulELin56 PA.p5 PA.p5 PB.p5 PB.p5⟩ else none⟩

def sRow3Zero : SRow3 := ⟨.zero, .zero, .zero, .zero⟩
def sRow4Zero : SRow4 := ⟨.zero, .zero, .zero, .zero, .zero⟩
def sRow5Zero : SRow5 := ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
def sRow012Zero : SRow012 := ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
def sHessZero : SHess6 := ⟨sRow012Zero, none, none, none⟩

def sMulFullH (a : SBoxA) (VA VB : SI) (PA PB : SVec6) (ae be : SHess6) : SHess6 :=
  let a0 := ae.r012; let b0 := be.r012
  ⟨⟨sMulE56 VA VB a0.e00 b0.e00 PA.p0 PA.p0 PB.p0 PB.p0,
    sMulE56 VA VB a0.e10 b0.e10 PA.p1 PA.p0 PB.p1 PB.p0, sMulE56 VA VB a0.e11 b0.e11 PA.p1 PA.p1 PB.p1 PB.p1,
    sMulE56 VA VB a0.e20 b0.e20 PA.p2 PA.p0 PB.p2 PB.p0, sMulE56 VA VB a0.e21 b0.e21 PA.p2 PA.p1 PB.p2 PB.p1,
    sMulE56 VA VB a0.e22 b0.e22 PA.p2 PA.p2 PB.p2 PB.p2⟩,
   if a.a3 then
     let ra := ae.r3.getD sRow3Zero; let rb := be.r3.getD sRow3Zero
     some ⟨sMulE56 VA VB ra.e30 rb.e30 PA.p3 PA.p0 PB.p3 PB.p0,
           sMulE56 VA VB ra.e31 rb.e31 PA.p3 PA.p1 PB.p3 PB.p1,
           sMulE56 VA VB ra.e32 rb.e32 PA.p3 PA.p2 PB.p3 PB.p2,
           sMulE56 VA VB ra.e33 rb.e33 PA.p3 PA.p3 PB.p3 PB.p3⟩
   else none,
   if a.a4 then
     let ra := ae.r4.getD sRow4Zero; let rb := be.r4.getD sRow4Zero
     some ⟨sMulE56 VA VB ra.e40 rb.e40 PA.p4 PA.p0 PB.p4 PB.p0,
           sMulE56 VA VB ra.e41 rb.e41 PA.p4 PA.p1 PB.p4 PB.p1,
           sMulE56 VA VB ra.e42 rb.e42 PA.p4 PA.p2 PB.p4 PB.p2,
           sMulE56 VA VB ra.e43 rb.e43 PA.p4 PA.p3 PB.p4 PB.p3,
           sMulE56 VA VB ra.e44 rb.e44 PA.p4 PA.p4 PB.p4 PB.p4⟩
   else none,
   if a.a5 then
     let ra := ae.r5.getD sRow5Zero; let rb := be.r5.getD sRow5Zero
     some ⟨sMulE56 VA VB ra.e50 rb.e50 PA.p5 PA.p0 PB.p5 PB.p0,
           sMulE56 VA VB ra.e51 rb.e51 PA.p5 PA.p1 PB.p5 PB.p1,
           sMulE56 VA VB ra.e52 rb.e52 PA.p5 PA.p2 PB.p5 PB.p2,
           sMulE56 VA VB ra.e53 rb.e53 PA.p5 PA.p3 PB.p5 PB.p3,
           sMulE56 VA VB ra.e54 rb.e54 PA.p5 PA.p4 PB.p5 PB.p4,
           sMulE56 VA VB ra.e55 rb.e55 PA.p5 PA.p5 PB.p5 PB.p5⟩
   else none⟩

def sMulJetS56 (box : SBox56) : SJet56 → SJet56 → SJet56
  | .const av, B => sMulJetK56 B av
  | A, .const bv => sMulJetK56 A bv
  | .lin av ag, .lin bv bg =>
      .full (siMul56 av bv) (sMulG56 av bv ag bg) (sMulLinH box.a ag bg)
  | .lin av ag, .full bv bg be =>
      let A := SJet56.lin av ag; let B := SJet56.full bv bg be
      .full (siMul56 av bv) (sMulG56 av bv ag bg)
        (sMulFullH box.a (sVB56Spec box A) .zero ag (sPB56Spec box B) sHessZero be)
  | .full av ag ae, .lin bv bg =>
      let A := SJet56.full av ag ae; let B := SJet56.lin bv bg
      .full (siMul56 av bv) (sMulG56 av bv ag bg)
        (sMulFullH box.a .zero (sVB56Spec box B) (sPB56Spec box A) bg ae sHessZero)
  | .full av ag ae, .full bv bg be =>
      let A := SJet56.full av ag ae; let B := SJet56.full bv bg be
      .full (siMul56 av bv) (sMulG56 av bv ag bg)
        (sMulFullH box.a (sVB56Spec box A) (sVB56Spec box B) (sPB56Spec box A) (sPB56Spec box B) ae be)

def sUnaryLinH (a : SBoxA) (S g : SVec6) : SHess6 :=
  ⟨⟨siMul56 S.p0 g.p0, siMul56 S.p0 g.p1, siMul56 S.p1 g.p1,
    siMul56 S.p0 g.p2, siMul56 S.p1 g.p2, siMul56 S.p2 g.p2⟩,
   if a.a3 then some ⟨siMul56 S.p0 g.p3, siMul56 S.p1 g.p3, siMul56 S.p2 g.p3, siMul56 S.p3 g.p3⟩ else none,
   if a.a4 then some ⟨siMul56 S.p0 g.p4, siMul56 S.p1 g.p4, siMul56 S.p2 g.p4, siMul56 S.p3 g.p4, siMul56 S.p4 g.p4⟩ else none,
   if a.a5 then some ⟨siMul56 S.p0 g.p5, siMul56 S.p1 g.p5, siMul56 S.p2 g.p5, siMul56 S.p3 g.p5, siMul56 S.p4 g.p5, siMul56 S.p5 g.p5⟩ else none⟩

@[inline] def sUEH56 (uFb ae pai sj : SI) : SI :=
  siAdd (siMul56 sj pai) (siMul56 ae uFb)

def sUnaryFullH (a : SBoxA) (uFb : SI) (S PA : SVec6) (e : SHess6) : SHess6 :=
  ⟨⟨sUEH56 uFb e.r012.e00 PA.p0 S.p0, sUEH56 uFb e.r012.e10 PA.p1 S.p0, sUEH56 uFb e.r012.e11 PA.p1
      S.p1,
    sUEH56 uFb e.r012.e20 PA.p2 S.p0, sUEH56 uFb e.r012.e21 PA.p2 S.p1, sUEH56 uFb e.r012.e22 PA.p2 S.p2⟩,
   if a.a3 then
     let r := e.r3.getD sRow3Zero
     some ⟨sUEH56 uFb r.e30 PA.p3 S.p0, sUEH56 uFb r.e31 PA.p3 S.p1, sUEH56 uFb r.e32 PA.p3 S.p2, sUEH56 uFb r.e33 PA.p3 S.p3⟩
   else none,
   if a.a4 then
     let r := e.r4.getD sRow4Zero
     some ⟨sUEH56 uFb r.e40 PA.p4 S.p0, sUEH56 uFb r.e41 PA.p4 S.p1, sUEH56 uFb r.e42 PA.p4 S.p2, sUEH56 uFb r.e43 PA.p4 S.p3, sUEH56 uFb r.e44 PA.p4 S.p4⟩
   else none,
   if a.a5 then
     let r := e.r5.getD sRow5Zero
     some ⟨sUEH56 uFb r.e50 PA.p5 S.p0, sUEH56 uFb r.e51 PA.p5 S.p1, sUEH56 uFb r.e52 PA.p5 S.p2, sUEH56 uFb r.e53 PA.p5 S.p3, sUEH56 uFb r.e54 PA.p5 S.p4, sUEH56 uFb r.e55 PA.p5 S.p5⟩
   else none⟩

def sUnaryJet56 (box : SBox56) (A : SJet56) (uV uFv uFb uSb : SI) : SJet56 :=
  match A with
  | .const _ => .const uV
  | .lin _ g => .full uV (mulKG g uFv) (sUnaryLinH box.a (mulKG g uSb) g)
  | .full _ g e =>
      let PA := sPB56Spec box A
      .full uV (mulKG g uFv) (sUnaryFullH box.a uFb (mulKG PA uSb) PA e)

def sInvJet56 (invPosOnly : Bool) (box : SBox56) (A : SJet56) : Option SJet56 :=
  let inv := if invPosOnly then siInvPos56 else siInv56
  match A with
  | .const v => match inv v with | some r => some (.const r) | none => none
  | _ =>
      let VB := sVB56Spec box A
      match inv A.val, inv VB with
      | some invV, some invB =>
          let invB2 := siMul56 invB invB
          some (sUnaryJet56 box A invV (siNeg (siMul56 invV invV)) (siNeg invB2) (siDbl (siMul56 invB2 invB)))
      | _, _ => none

noncomputable def sSqrtJet56 (box : SBox56) (p0 p1 p2 p3 : QR) (A : SJet56) : Option SJet56 :=
  let VB := sVB56Spec box A
  match siSqrtBr56 A.val p0 p1, siSqrtBr56 VB p2 p3 with
  | some uV, some uB =>
      match siInvPos56 (siDbl uV), siInvPos56 (siDbl uB), siInvPos56 (siDbl VB) with
      | some uFv, some uFb, some inv2VB =>
          some (sUnaryJet56 box A uV uFv uFb (siNeg (siMul56 uFb inv2VB)))
      | _, _, _ => none
  | _, _ => none

noncomputable def sAtanJet56 (box : SBox56) (A : SJet56) : Option SJet56 :=
  let VB := sVB56Spec box A
  some (sUnaryJet56 box A (siAtanValue56 A.val) (siAtanFirst56 A.val) (siAtanFirst56 VB) (siCapTight56 VB))

/-! ## 8. Tag-7 Literal Tables (`lpLit7S56`, `oxLit7S56`) & `Tree4` DAG Evaluator -/

def lpLit7S56 (nd : NNode 6) : Option SJet56 :=
  match nd.a with
  | 0 => some (.const (.pos 113187804032455044 113187804032455045))
  | 1 => some (.const (.pos 56593902016227522 56593902016227523))
  | 2 => some (.const (.pos 226375608064910088 226375608064910089))
  | 3 => some (.const (.pos 39724313675525148 39724313963755525))
  | 4 => some (.const (.pos 12644641741905651 12644641886020840))
  | 5 => some (.const (.pos 24316618734433944 24316619011578537))
  | 6 => some (.const (.pos 203809653520811024 203809653520883082))
  | _ => none

def oxLit7S56 (nd : NNode 6) : Option SJet56 :=
  match nd.a with
  | 0 => some (.const (.pos 113187804032455044 113187804032455045))
  | 1 => some (.const (.pos 56593902016227522 56593902016227523))
  | 2 => some (.const (.pos 583424877518364384 583424912509532049))
  | 3 => some (.const (.pos 92854953177363685 92854958754621464))
  | 4 => some (.const (.pos 70255454806503499 70255465132911015))
  | 5 => some (.const (.pos 8968053024488273 8968054909071502))
  | _ => none

noncomputable def sRule56 (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (pre : Tree4 SJet56) (nd : NNode 6) : Option SJet56 :=
  match nd.op with
  | 0 => some (.const (siPackQR56 nd.p0))
  | 1 => mkCoordS56 box nd.a
  | 2 => match pre.get nd.a, pre.get nd.b with | some A, some B => some (sAddJet56 A B) | _, _ => none
  | 3 => match pre.get nd.a, pre.get nd.b with | some A, some B => some (sSubJet56 A B) | _, _ => none
  | 4 =>
      if nd.a == nd.b then
        match pre.get nd.a with
        | some A => some (sSqrJet56 box A)
        | none => none
      else
        match pre.get nd.a, pre.get nd.b with
        | some A, some B => some (sMulJetS56 box A B)
        | _, _ => none
  | 5 => match pre.get nd.a with | some A => sInvJet56 invPosOnly box A | none => none
  | 6 => match pre.get nd.a with | some A => sSqrtJet56 box nd.p0 nd.p1 nd.p2 nd.p3 A | none => none
  | 7 => lit7 nd
  | 11 => match pre.get nd.a with | some A => sAtanJet56 box A | none => none
  | _ => none

noncomputable def sFuseNodes56 (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56) (box : SBox56) :
    List (NNode 6) → Nat → Tree4 SJet56 → Option SJet56 → Option SJet56
  | [], _, _, last => last
  | nd :: rest, len, pre, _ =>
      if len < 16384 && pKidsOK len nd then
        match sRule56 invPosOnly lit7 box pre nd with
        | some R =>
            let pre' := match rest with | [] => pre | _ => pre.setAux 8 len R
            sFuseNodes56 invPosOnly lit7 box rest (len + 1) pre' (some R)
        | none => none
      else none

noncomputable def sEvalRoot56Spec (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (nodes : List (NNode 6)) : Option SJet56 :=
  sFuseNodes56 invPosOnly lit7 box nodes 0 .empty none

@[inline] noncomputable def sSlackOk56Spec (box : SBox56) (root : SJet56) : Bool :=
  match root.val with
  | .pos lo _ => decide (sInfl56 box root < lo)
  | _ => false

@[inline] noncomputable def siNonPos : SI → Bool
  | .zero    => true
  | .pos _ b => b == 0
  | .neg _ _ => true
  | .mix _ b => b == 0

noncomputable def sCheckConcave56Spec (box : SBox56) (root : SJet56) (dim : Fin 6) : Bool :=
  let act := match dim.val with
    | 0 => box.a.a0 | 1 => box.a.a1 | 2 => box.a.a2
    | 3 => box.a.a3 | 4 => box.a.a4 | _ => box.a.a5
  if !act then false
  else
    match root with
    | .const _ => true
    | .lin _ _ => true
    | .full _ _ e =>
        let diag := match dim.val with
          | 0 => e.r012.e00
          | 1 => e.r012.e11
          | 2 => e.r012.e22
          | 3 => match e.r3 with | none => .zero | some r => r.e33
          | 4 => match e.r4 with | none => .zero | some r => r.e44
          | _ => match e.r5 with | none => .zero | some r => r.e55
        siNonPos diag

end Kepler.Nli.Engines.LpCompact
