/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.FlatCoreV2Kernel — Kernel-Specialized Twin of `FlatCoreV2Spec` (v2).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCoreV2Spec`.
Engineered specifically for Lean 4.37's C++ kernel reducer (`decide +kernel`):
1. Direct `Nat.add`/`Nat.sub`/`Nat.mul`/`Nat.div`/`Nat.ble`/`Nat.beq` + `Bool.casesOn` /
   `SI.casesOn` / `Option.casesOn` / `SJet56.casesOn` / `Int.casesOn` / `Tree8.casesOn`
   (ZERO `*.match_*`, ZERO `HAdd`/`HMul`/`HSub`/`ite`/`dite` typeclass overhead).
2. `Nat.zero` / `Nat.succ Nat.zero` constants in hot paths (zero `OfNat.ofNat` unfolding).
3. `Block16` + `Tree8` with cached `curBlock` in `sFuseNodes56B16K` (0 `Tree8` hops for nodes 0..15,
   1 hop for 16..127, 2 hops for 128..1023; tree write only once per 16 nodes; zero `Option` wrap).
4. Single-pass `e.r3`/`e.r4`/`e.r5` unpack in `sVBPB56K`/`sPB56K`/`sVB56K`/`sSlackOk56K`.
5. Exact pointwise equality to `FlatCoreV2Spec` proved in `FlatCoreV2TwinEq.lean`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2Spec

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad)


def sVecZeroK : SVec6 := ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
def sJetZeroK : SJet56 := .const .zero

@[inline] def natCeilShift56K (n : Nat) : Nat :=
  Bool.casesOn (Nat.beq n Nat.zero)
    (Nat.add (Nat.shiftRight (Nat.sub n (Nat.succ Nat.zero)) 56) (Nat.succ Nat.zero))
    Nat.zero

@[inline] def natCeilShift57K (n : Nat) : Nat :=
  Bool.casesOn (Nat.beq n Nat.zero)
    (Nat.add (Nat.shiftRight (Nat.sub n (Nat.succ Nat.zero)) 57) (Nat.succ Nat.zero))
    Nat.zero

@[inline] def natCeilDivK (a b : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.add a b) (Nat.succ Nat.zero)) b

@[inline] def natMinK (a b : Nat) : Nat :=
  Bool.casesOn (Nat.ble a b) b a

@[inline] def siNegK (I : SI) : SI :=
  SI.casesOn I .zero (fun a b => .neg b a) (fun a b => .pos b a) (fun a b => .mix b a)

@[inline] def siDblK (I : SI) : SI :=
  SI.casesOn I .zero
    (fun a b => .pos (Nat.add a a) (Nat.add b b))
    (fun a b => .neg (Nat.add a a) (Nat.add b b))
    (fun a b => .mix (Nat.add a a) (Nat.add b b))

@[inline] def siAbsK (I : SI) : Nat :=
  SI.casesOn I Nat.zero (fun _ b => b) (fun a _ => a) (fun a b => Bool.casesOn (Nat.ble a b) a b)

@[inline] def wAbsK (w : Nat) (I : SI) : Nat :=
  SI.casesOn I Nat.zero
    (fun _ b => Nat.mul w b)
    (fun a _ => Nat.mul w a)
    (fun a b => Nat.mul w (Bool.casesOn (Nat.ble a b) a b))

@[inline] def siInflateK (I : SI) (r : Nat) : SI :=
  Bool.casesOn (Nat.beq r Nat.zero)
    (SI.casesOn I
      (.mix r r)
      (fun a b => Bool.casesOn (Nat.ble r a)
        (.mix (Nat.sub r a) (Nat.add b r))
        (.pos (Nat.sub a r) (Nat.add b r)))
      (fun a b => Bool.casesOn (Nat.ble r b)
        (.mix (Nat.add a r) (Nat.sub r b))
        (.neg (Nat.add a r) (Nat.sub b r)))
      (fun a b => .mix (Nat.add a r) (Nat.add b r)))
    I

def siAddPK (a b : Nat) (J : SI) : SI :=
  SI.casesOn J
    (.pos a b)
    (fun c d => .pos (Nat.add a c) (Nat.add b d))
    (fun c d =>
      Bool.casesOn (Nat.ble c a)
        (Bool.casesOn (Nat.ble b d)
          (.mix (Nat.sub c a) (Nat.sub b d))
          (.neg (Nat.sub c a) (Nat.sub d b)))
        (.pos (Nat.sub a c) (Nat.sub b d)))
    (fun c d =>
      Bool.casesOn (Nat.ble c a)
        (.mix (Nat.sub c a) (Nat.add b d))
        (.pos (Nat.sub a c) (Nat.add b d)))

def siAddNK (a b : Nat) (J : SI) : SI :=
  SI.casesOn J
    (.neg a b)
    (fun c d =>
      Bool.casesOn (Nat.ble a c)
        (Bool.casesOn (Nat.ble d b)
          (.mix (Nat.sub a c) (Nat.sub d b))
          (.neg (Nat.sub a c) (Nat.sub b d)))
        (.pos (Nat.sub c a) (Nat.sub d b)))
    (fun c d => .neg (Nat.add a c) (Nat.add b d))
    (fun c d =>
      Bool.casesOn (Nat.ble d b)
        (.mix (Nat.add a c) (Nat.sub d b))
        (.neg (Nat.add a c) (Nat.sub b d)))

def siAddMK (a b : Nat) (J : SI) : SI :=
  SI.casesOn J
    (.mix a b)
    (fun c d => Bool.casesOn (Nat.ble a c) (.mix (Nat.sub a c) (Nat.add b d)) (.pos (Nat.sub c a) (Nat.add b d)))
    (fun c d => Bool.casesOn (Nat.ble b d) (.mix (Nat.add a c) (Nat.sub b d)) (.neg (Nat.add a c) (Nat.sub d b)))
    (fun c d => .mix (Nat.add a c) (Nat.add b d))

@[inline] def siAddK (I J : SI) : SI :=
  SI.casesOn I J (fun a b => siAddPK a b J) (fun a b => siAddNK a b J) (fun a b => siAddMK a b J)

@[inline] def siSubK (I J : SI) : SI :=
  SI.casesOn J I
    (fun c d => siAddK I (.neg d c))
    (fun c d => siAddK I (.pos d c))
    (fun c d => siAddK I (.mix d c))

def siMulP56K (a b : Nat) (J : SI) : SI :=
  SI.casesOn J
    .zero
    (fun c d => .pos (Nat.shiftRight (Nat.mul a c) 56) (Nat.add (Nat.shiftRight (Nat.mul b d) 56) (Nat.succ Nat.zero)))
    (fun c d => .neg (Nat.add (Nat.shiftRight (Nat.mul b c) 56) (Nat.succ Nat.zero)) (Nat.shiftRight (Nat.mul a d) 56))
    (fun c d => .mix (Nat.add (Nat.shiftRight (Nat.mul b c) 56) (Nat.succ Nat.zero)) (Nat.add (Nat.shiftRight (Nat.mul b d) 56) (Nat.succ Nat.zero)))

def siMulN56K (a b : Nat) (J : SI) : SI :=
  SI.casesOn J
    .zero
    (fun c d => .neg (Nat.add (Nat.shiftRight (Nat.mul a d) 56) (Nat.succ Nat.zero)) (Nat.shiftRight (Nat.mul b c) 56))
    (fun c d => .pos (Nat.shiftRight (Nat.mul b d) 56) (Nat.add (Nat.shiftRight (Nat.mul a c) 56) (Nat.succ Nat.zero)))
    (fun c d => .mix (Nat.add (Nat.shiftRight (Nat.mul a d) 56) (Nat.succ Nat.zero)) (Nat.add (Nat.shiftRight (Nat.mul a c) 56) (Nat.succ Nat.zero)))

def siMulM56K (a b : Nat) (J : SI) : SI :=
  SI.casesOn J
    .zero
    (fun _ d => .mix (Nat.add (Nat.shiftRight (Nat.mul a d) 56) (Nat.succ Nat.zero)) (Nat.add (Nat.shiftRight (Nat.mul b d) 56) (Nat.succ Nat.zero)))
    (fun c _ => .mix (Nat.add (Nat.shiftRight (Nat.mul b c) 56) (Nat.succ Nat.zero)) (Nat.add (Nat.shiftRight (Nat.mul a c) 56) (Nat.succ Nat.zero)))
    (fun c d =>
      let p1 := Nat.mul a d
      let p2 := Nat.mul b c
      let q1 := Nat.mul a c
      let q2 := Nat.mul b d
      .mix (Nat.add (Nat.shiftRight (Bool.casesOn (Nat.ble p1 p2) p1 p2) 56) (Nat.succ Nat.zero))
           (Nat.add (Nat.shiftRight (Bool.casesOn (Nat.ble q1 q2) q1 q2) 56) (Nat.succ Nat.zero)))

@[inline] def siMul56K (I J : SI) : SI :=
  SI.casesOn I .zero (fun a b => siMulP56K a b J) (fun a b => siMulN56K a b J) (fun a b => siMulM56K a b J)

@[inline] def packQRPosK (num den : Nat) : SI :=
  let q0 := Nat.div num den
  .pos q0 (Bool.casesOn (Nat.beq (Nat.mod num den) Nat.zero) (Nat.add q0 (Nat.succ Nat.zero)) q0)

@[inline] def packQRNegK (num den : Nat) : SI :=
  let q0 := Nat.div num den
  .neg (Bool.casesOn (Nat.beq (Nat.mod num den) Nat.zero) (Nat.add q0 (Nat.succ Nat.zero)) q0) q0

def siPackQR56K (q : QR) : SI :=
  Int.casesOn q.n
    (fun n =>
      Bool.casesOn (Nat.beq n Nat.zero)
        (Bool.casesOn (Nat.beq q.d Nat.zero)
          (packQRPosK (Nat.shiftLeft n 56) (Nat.add q.d (Nat.succ Nat.zero)))
          (let v := Nat.shiftLeft n 56; .pos v v))
        .zero)
    (fun n =>
      let n1 := Nat.add n (Nat.succ Nat.zero)
      Bool.casesOn (Nat.beq q.d Nat.zero)
        (packQRNegK (Nat.shiftLeft n1 56) (Nat.add q.d (Nat.succ Nat.zero)))
        (let v := Nat.shiftLeft n1 56; .neg v v))

@[inline] def siInv56K (I : SI) : Option SI :=
  SI.casesOn I none
    (fun l h =>
      Bool.casesOn (Nat.beq l Nat.zero)
        (Bool.casesOn (Nat.beq h Nat.zero) (some (.pos (Nat.div pSSqNat56 h) (natCeilDivK pSSqNat56 l))) none)
        none)
    (fun l h =>
      Bool.casesOn (Nat.beq l Nat.zero)
        (Bool.casesOn (Nat.beq h Nat.zero) (some (.neg (natCeilDivK pSSqNat56 h) (Nat.div pSSqNat56 l))) none)
        none)
    (fun _ _ => none)

@[inline] def siInvPos56K (I : SI) : Option SI :=
  SI.casesOn I none
    (fun l h =>
      Bool.casesOn (Nat.beq l Nat.zero)
        (Bool.casesOn (Nat.beq h Nat.zero) (some (.pos (Nat.div pSSqNat56 h) (natCeilDivK pSSqNat56 l))) none)
        none)
    (fun _ _ => none)
    (fun _ _ => none)

@[inline] def packQRLoNat56K (q : QR) : Nat :=
  Int.casesOn q.n
    (fun n =>
      Bool.casesOn (Nat.beq q.d Nat.zero)
        (Nat.div (Nat.shiftLeft n 56) (Nat.add q.d (Nat.succ Nat.zero)))
        (Nat.shiftLeft n 56))
    (fun _ => Nat.zero)

@[inline] def packQRUpNat56K (q : QR) : Nat :=
  Int.casesOn q.n
    (fun n =>
      Bool.casesOn (Nat.beq n Nat.zero)
        (Bool.casesOn (Nat.beq q.d Nat.zero)
          (natCeilDivK (Nat.shiftLeft n 56) (Nat.add q.d (Nat.succ Nat.zero)))
          (Nat.shiftLeft n 56))
        Nat.zero)
    (fun _ => Nat.zero)

@[inline] def siSqrtBrBodyK (tLo tHi bLo bHi : Nat) : Option SI :=
  let sLo0 :=
    Bool.casesOn (Nat.ble (Nat.mul bLo bLo) tLo)
      (Bool.casesOn (Nat.ble 65537 bLo)
        (Bool.casesOn (Nat.ble 1 bLo) 0
          (let n1 := Nat.shiftRight (Nat.add bLo (Nat.div tLo bLo)) 1
           Bool.casesOn (Nat.ble (Nat.mul n1 n1) tLo)
             (Bool.casesOn (Nat.ble 2 n1) 0
               (let n2 := Nat.shiftRight (Nat.add n1 (Nat.div tLo n1)) 1
                Bool.casesOn (Nat.ble (Nat.mul n2 n2) tLo) (Nat.sub n2 1) n2))
             n1))
        (let b1 := Nat.sub bLo 65536
         Bool.casesOn (Nat.ble (Nat.mul b1 b1) tLo)
           (let n1 := Nat.shiftRight (Nat.add bLo (Nat.div tLo bLo)) 1
            Bool.casesOn (Nat.ble (Nat.mul n1 n1) tLo)
              (Bool.casesOn (Nat.ble 2 n1) 0
                (let n2 := Nat.shiftRight (Nat.add n1 (Nat.div tLo n1)) 1
                 Bool.casesOn (Nat.ble (Nat.mul n2 n2) tLo) (Nat.sub n2 1) n2))
              n1)
           b1))
      bLo
  let sHi0 :=
    Bool.casesOn (Nat.ble tHi (Nat.mul bHi bHi))
      (let b1 := Nat.add bHi 65536
       Bool.casesOn (Nat.ble tHi (Nat.mul b1 b1))
         (Bool.casesOn (Nat.ble 1 bHi) 0
           (let n1 := Nat.add (Nat.shiftRight (Nat.add bHi (Nat.div tHi bHi)) 1) 1
            Bool.casesOn (Nat.ble tHi (Nat.mul n1 n1))
              (let n2 := Nat.add (Nat.shiftRight (Nat.add n1 (Nat.div tHi n1)) 1) 1
               Bool.casesOn (Nat.ble tHi (Nat.mul n2 n2)) (Nat.add n2 1) n2)
              n1))
         b1)
      bHi
  Bool.casesOn (Nat.ble 1 sLo0) none
    (Bool.casesOn (Nat.ble sLo0 sHi0) none
      (Bool.casesOn (Nat.ble (Nat.mul sLo0 sLo0) tLo) none
        (Bool.casesOn (Nat.ble tHi (Nat.mul sHi0 sHi0)) none (some (.pos sLo0 sHi0)))))

def siSqrtBr56K (I : SI) (lo hi : QR) : Option SI :=
  SI.casesOn I none
    (fun il ih =>
      Bool.casesOn (Nat.ble 1 il) none
        (Bool.casesOn (Nat.ble il ih) none
          (Bool.casesOn (intIsPos lo.n) none
            (Bool.casesOn (lo.le hi) none
              (siSqrtBrBodyK (Nat.shiftLeft il 56) (Nat.shiftLeft ih 56)
                (packQRLoNat56K lo) (packQRUpNat56K hi))))))
    (fun _ _ => none)
    (fun _ _ => none)

/-! ## Pure-`Nat` Scalar `atan` (Kernel-Specialized, Unrolled, Zero-`brecOn`) -/

@[inline] def atanPolyLoStep (uLo uHi k restLo : Nat) : Nat :=
  let hi1 := Nat.sub (atanCoefHi56 (Nat.add k 1)) (Nat.shiftRight (Nat.mul uLo restLo) 56)
  let prodHi := natCeilShift56K (Nat.mul uHi hi1)
  let cLo := atanCoefLo56 k
  Bool.casesOn (Nat.ble prodHi cLo) 0 (Nat.sub cLo prodHi)

@[inline] def atanPolyHiStep (uLo uHi k restHi : Nat) : Nat :=
  let prodHi := natCeilShift56K (Nat.mul uHi restHi)
  let cLo1 := atanCoefLo56 (Nat.add k 1)
  let lo1 := Bool.casesOn (Nat.ble prodHi cLo1) 0 (Nat.sub cLo1 prodHi)
  Nat.sub (atanCoefHi56 k) (Nat.shiftRight (Nat.mul uLo lo1) 56)

@[inline] def atanLoSmall56K (s : Nat) : Nat :=
  let s2 := Nat.mul s s
  let uLo := Nat.shiftRight s2 56
  let uHi := natCeilShift56K s2
  let p := atanPolyLoStep uLo uHi 0 (atanPolyLoStep uLo uHi 2 (atanPolyLoStep uLo uHi 4
    (atanPolyLoStep uLo uHi 6 (atanPolyLoStep uLo uHi 8 0))))
  Nat.shiftRight (Nat.mul s p) 56

@[inline] def atanHiSmall56K (s : Nat) : Nat :=
  let s2 := Nat.mul s s
  let uLo := Nat.shiftRight s2 56
  let uHi := natCeilShift56K s2
  let p := atanPolyHiStep uLo uHi 0 (atanPolyHiStep uLo uHi 2 (atanPolyHiStep uLo uHi 4
    (atanPolyHiStep uLo uHi 6 (atanCoefHi56 8))))
  natCeilShift56K (Nat.mul s p)

def atanLoNonNeg56K (q : Nat) : Nat :=
  Bool.casesOn (Nat.ble q atanCut56)
    (Bool.casesOn (Nat.ble q pSNat56)
      (Bool.casesOn (Nat.ble (Nat.mul 7 q) (Nat.mul 16 pSNat56))
        (Nat.sub halfPiLo56 (atanHiSmall56K (natCeilDivK pSSqNat56 q)))
        (Nat.add qtrPiLo56 (atanLoSmall56K (Nat.div (Nat.shiftLeft (Nat.sub q pSNat56) 56) (Nat.add q pSNat56)))))
      (Nat.sub qtrPiLo56 (atanHiSmall56K (natCeilDivK (Nat.shiftLeft (Nat.sub pSNat56 q) 56) (Nat.add pSNat56 q)))))
    (atanLoSmall56K q)

def atanHiNonNeg56K (q : Nat) : Nat :=
  Bool.casesOn (Nat.ble q atanCut56)
    (Bool.casesOn (Nat.ble q pSNat56)
      (Bool.casesOn (Nat.ble (Nat.mul 7 q) (Nat.mul 16 pSNat56))
        (Nat.sub halfPiHi56 (atanLoSmall56K (Nat.div pSSqNat56 q)))
        (Nat.add qtrPiHi56 (atanHiSmall56K (natCeilDivK (Nat.shiftLeft (Nat.sub q pSNat56) 56) (Nat.add q pSNat56)))))
      (Nat.sub qtrPiHi56 (atanLoSmall56K (Nat.div (Nat.shiftLeft (Nat.sub pSNat56 q) 56) (Nat.add pSNat56 q)))))
    (atanHiSmall56K q)

def siAtanValue56K (I : SI) : SI :=
  SI.casesOn I .zero
    (fun a b => .pos (atanLoNonNeg56K a) (atanHiNonNeg56K b))
    (fun a b => .neg (atanHiNonNeg56K a) (atanLoNonNeg56K b))
    (fun a b => .mix (atanHiNonNeg56K a) (atanHiNonNeg56K b))

def siAtanFirst56K (V : SI) : SI :=
  let R := siAbsK V
  let lo := Nat.div pSCubeNat56 (Nat.add pSSqNat56 (Nat.mul R R))
  let sqMin :=
    SI.casesOn V Nat.zero (fun a _ => Nat.mul a a) (fun _ b => Nat.mul b b) (fun _ _ => Nat.zero)
  .pos lo (natCeilDivK pSCubeNat56 (Nat.add pSSqNat56 sqMin))

def siCapTight56K (VB : SI) : SI :=
  let R := siAbsK VB
  let r2 :=
    SI.casesOn VB Nat.zero
      (fun a _ => Nat.shiftRight (Nat.mul a a) 56)
      (fun _ b => Nat.shiftRight (Nat.mul b b) 56)
      (fun _ _ => Nat.zero)
  let b :=
    Bool.casesOn (Nat.ble R pSNat56)
      (natMinK (natCeilDivK pSSqNat56 (Nat.add pSNat56 r2)) cap2Nat56)
      (let den := Nat.shiftRight (Nat.mul (Nat.add pSNat56 (Nat.shiftRight (Nat.mul R R) 56)) (Nat.add pSNat56 r2)) 56
       natMinK (natCeilDivK (Nat.shiftLeft (Nat.add R R) 56) den) cap2Nat56)
  .mix b b

/-! ## Binary-Bit-Dispatched `Tree4` (Legacy Compat) & `Block16` + `Tree8` (Hot Path) -/

noncomputable def tree4GetStep {α : Type} (next : Tree4 α → Nat → Option α) (t : Tree4 α) (i : Nat) : Option α :=
  Tree4.casesOn t none fun val c0 c1 c2 c3 =>
    Bool.casesOn (Nat.beq i Nat.zero)
      (let q := Nat.shiftRight i 2
       Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
         (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) (next c3 q) (next c2 q))
         (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) (next c1 q) (next c0 q)))
      val

noncomputable def tree4GetK {α : Type} : Tree4 α → Nat → Option α :=
  tree4GetStep (tree4GetStep (tree4GetStep (tree4GetStep
    (tree4GetStep (tree4GetStep (tree4GetStep (tree4GetStep Tree4.get)))))))

noncomputable def tree4SetStep {α : Type} (next : Tree4 α → Nat → α → Tree4 α) (t : Tree4 α) (i : Nat) (x : α) : Tree4 α :=
  Tree4.casesOn t
    (Bool.casesOn (Nat.beq i Nat.zero)
      (let q := Nat.shiftRight i 2
       Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
         (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
           (.node none .empty .empty .empty (next .empty q x))
           (.node none .empty .empty (next .empty q x) .empty))
         (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
           (.node none .empty (next .empty q x) .empty .empty)
           (.node none (next .empty q x) .empty .empty .empty)))
      (.node (some x) .empty .empty .empty .empty))
    (fun val c0 c1 c2 c3 =>
      Bool.casesOn (Nat.beq i Nat.zero)
        (let q := Nat.shiftRight i 2
         Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
             (.node val c0 c1 c2 (next c3 q x))
             (.node val c0 c1 (next c2 q x) c3))
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
             (.node val c0 (next c1 q x) c2 c3)
             (.node val (next c0 q x) c1 c2 c3)))
        (.node (some x) c0 c1 c2 c3))

noncomputable def tree4Set8K {α : Type} : Tree4 α → Nat → α → Tree4 α :=
  tree4SetStep (tree4SetStep (tree4SetStep (tree4SetStep
    (tree4SetStep (tree4SetStep (tree4SetStep (tree4SetStep (fun t _ _ => t))))))))

structure Block16 (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  x5 : α
  x6 : α
  x7 : α
  x8 : α
  x9 : α
  x10 : α
  x11 : α
  x12 : α
  x13 : α
  x14 : α
  x15 : α

def block16ZeroJet : Block16 SJet56 :=
  ⟨sJetZeroK, sJetZeroK, sJetZeroK, sJetZeroK,
   sJetZeroK, sJetZeroK, sJetZeroK, sJetZeroK,
   sJetZeroK, sJetZeroK, sJetZeroK, sJetZeroK,
   sJetZeroK, sJetZeroK, sJetZeroK, sJetZeroK⟩

@[inline] def block16Get {α : Type} (b : Block16 α) (i : Nat) : α :=
  Bool.casesOn (Nat.beq (Nat.land i 8) Nat.zero)
    (Bool.casesOn (Nat.beq (Nat.land i 4) Nat.zero)
      (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) b.x15 b.x14)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) b.x13 b.x12))
      (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) b.x11 b.x10)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) b.x9 b.x8)))
    (Bool.casesOn (Nat.beq (Nat.land i 4) Nat.zero)
      (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) b.x7 b.x6)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) b.x5 b.x4))
      (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) b.x3 b.x2)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) b.x1 b.x0)))

@[inline] def block16Set {α : Type} (b : Block16 α) (i : Nat) (v : α) : Block16 α :=
  Bool.casesOn (Nat.beq (Nat.land i 8) Nat.zero)
    (Bool.casesOn (Nat.beq (Nat.land i 4) Nat.zero)
      (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, v⟩
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, v, b.x15⟩)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, v, b.x14, b.x15⟩
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, v, b.x13, b.x14, b.x15⟩))
      (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, v, b.x12, b.x13, b.x14, b.x15⟩
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, v, b.x11, b.x12, b.x13, b.x14, b.x15⟩)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, v, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, v, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩)))
    (Bool.casesOn (Nat.beq (Nat.land i 4) Nat.zero)
      (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, v, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, v, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
          ⟨b.x0, b.x1, b.x2, b.x3, b.x4, v, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩
          ⟨b.x0, b.x1, b.x2, b.x3, v, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩))
      (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
          ⟨b.x0, b.x1, b.x2, v, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩
          ⟨b.x0, b.x1, v, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩)
        (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
          ⟨b.x0, v, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩
          ⟨v, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, b.x8, b.x9, b.x10, b.x11, b.x12, b.x13, b.x14, b.x15⟩)))

inductive Tree8 (α : Type) where
  | empty
  | node (val : α) (c0 c1 c2 c3 c4 c5 c6 c7 : Tree8 α)

def tree8GetStep {α : Type} (d : α) (next : Tree8 α → Nat → α) (t : Tree8 α) (i : Nat) : α :=
  Tree8.casesOn t d fun val c0 c1 c2 c3 c4 c5 c6 c7 =>
    Bool.casesOn (Nat.beq i Nat.zero)
      (let q := Nat.shiftRight i 3
       Bool.casesOn (Nat.beq (Nat.land i 4) Nat.zero)
         (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) (next c7 q) (next c6 q))
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) (next c5 q) (next c4 q)))
         (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) (next c3 q) (next c2 q))
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero) (next c1 q) (next c0 q))))
      val

def tree8GetDef {α : Type} (d : α) : Tree8 α → Nat → α :=
  tree8GetStep d (tree8GetStep d (tree8GetStep d (tree8GetStep d (tree8GetStep d (fun _ _ => d)))))

def tree8SetStep {α : Type} (d : α) (next : Tree8 α → Nat → α → Tree8 α) (t : Tree8 α) (i : Nat) (x : α) : Tree8 α :=
  Tree8.casesOn t
    (Bool.casesOn (Nat.beq i Nat.zero)
      (let q := Nat.shiftRight i 3
       let sub := next .empty q x
       Bool.casesOn (Nat.beq (Nat.land i 4) Nat.zero)
         (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
             (.node d .empty .empty .empty .empty .empty .empty .empty sub)
             (.node d .empty .empty .empty .empty .empty .empty sub .empty))
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
             (.node d .empty .empty .empty .empty .empty sub .empty .empty)
             (.node d .empty .empty .empty .empty sub .empty .empty .empty)))
         (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
             (.node d .empty .empty .empty sub .empty .empty .empty .empty)
             (.node d .empty .empty sub .empty .empty .empty .empty .empty))
           (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
             (.node d .empty sub .empty .empty .empty .empty .empty .empty)
             (.node d sub .empty .empty .empty .empty .empty .empty .empty))))
      (.node x .empty .empty .empty .empty .empty .empty .empty .empty))
    (fun val c0 c1 c2 c3 c4 c5 c6 c7 =>
      Bool.casesOn (Nat.beq i Nat.zero)
        (let q := Nat.shiftRight i 3
         Bool.casesOn (Nat.beq (Nat.land i 4) Nat.zero)
           (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
             (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
               (.node val c0 c1 c2 c3 c4 c5 c6 (next c7 q x))
               (.node val c0 c1 c2 c3 c4 c5 (next c6 q x) c7))
             (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
               (.node val c0 c1 c2 c3 c4 (next c5 q x) c6 c7)
               (.node val c0 c1 c2 c3 (next c4 q x) c5 c6 c7)))
           (Bool.casesOn (Nat.beq (Nat.land i 2) Nat.zero)
             (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
               (.node val c0 c1 c2 (next c3 q x) c4 c5 c6 c7)
               (.node val c0 c1 (next c2 q x) c3 c4 c5 c6 c7))
             (Bool.casesOn (Nat.beq (Nat.land i 1) Nat.zero)
               (.node val c0 (next c1 q x) c2 c3 c4 c5 c6 c7)
               (.node val (next c0 q x) c1 c2 c3 c4 c5 c6 c7))))
        (.node x c0 c1 c2 c3 c4 c5 c6 c7))

def tree8Set5 {α : Type} (d : α) : Tree8 α → Nat → α → Tree8 α :=
  tree8SetStep d (tree8SetStep d (tree8SetStep d (tree8SetStep d (tree8SetStep d (fun t _ _ => t)))))

/-! ## Fused `sVBPB56K` (Computes `row0SumK..row5SumK` ONCE, Single Unpack of `r3/r4/r5`) -/

@[inline] def row0SumK (w : SBoxW) (e : SHess6) : Nat :=
  let s012 := Nat.add (Nat.add (wAbsK w.w0 e.r012.e00) (wAbsK w.w1 e.r012.e10)) (wAbsK w.w2 e.r012.e20)
  let s3 := Option.casesOn e.r3 Nat.zero (fun r => wAbsK w.w3 r.e30)
  let s4 := Option.casesOn e.r4 Nat.zero (fun r => wAbsK w.w4 r.e40)
  let s5 := Option.casesOn e.r5 Nat.zero (fun r => wAbsK w.w5 r.e50)
  natCeilShift56K (Nat.add (Nat.add (Nat.add s012 s3) s4) s5)

@[inline] def row1SumK (w : SBoxW) (e : SHess6) : Nat :=
  let s012 := Nat.add (Nat.add (wAbsK w.w0 e.r012.e10) (wAbsK w.w1 e.r012.e11)) (wAbsK w.w2 e.r012.e21)
  let s3 := Option.casesOn e.r3 Nat.zero (fun r => wAbsK w.w3 r.e31)
  let s4 := Option.casesOn e.r4 Nat.zero (fun r => wAbsK w.w4 r.e41)
  let s5 := Option.casesOn e.r5 Nat.zero (fun r => wAbsK w.w5 r.e51)
  natCeilShift56K (Nat.add (Nat.add (Nat.add s012 s3) s4) s5)

@[inline] def row2SumK (w : SBoxW) (e : SHess6) : Nat :=
  let s012 := Nat.add (Nat.add (wAbsK w.w0 e.r012.e20) (wAbsK w.w1 e.r012.e21)) (wAbsK w.w2 e.r012.e22)
  let s3 := Option.casesOn e.r3 Nat.zero (fun r => wAbsK w.w3 r.e32)
  let s4 := Option.casesOn e.r4 Nat.zero (fun r => wAbsK w.w4 r.e42)
  let s5 := Option.casesOn e.r5 Nat.zero (fun r => wAbsK w.w5 r.e52)
  natCeilShift56K (Nat.add (Nat.add (Nat.add s012 s3) s4) s5)

@[inline] def row3SumK (w : SBoxW) (e : SHess6) (r3 : SRow3) : Nat :=
  let s03 := Nat.add (Nat.add (Nat.add (wAbsK w.w0 r3.e30) (wAbsK w.w1 r3.e31)) (wAbsK w.w2 r3.e32)) (wAbsK w.w3 r3.e33)
  let s4 := Option.casesOn e.r4 Nat.zero (fun r => wAbsK w.w4 r.e43)
  let s5 := Option.casesOn e.r5 Nat.zero (fun r => wAbsK w.w5 r.e53)
  natCeilShift56K (Nat.add (Nat.add s03 s4) s5)

@[inline] def row4SumK (w : SBoxW) (e : SHess6) (r4 : SRow4) : Nat :=
  let s04 := Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 r4.e40) (wAbsK w.w1 r4.e41)) (wAbsK w.w2 r4.e42)) (wAbsK w.w3 r4.e43)) (wAbsK w.w4 r4.e44)
  let s5 := Option.casesOn e.r5 Nat.zero (fun r => wAbsK w.w5 r.e54)
  natCeilShift56K (Nat.add s04 s5)

@[inline] def row5SumK (w : SBoxW) (r5 : SRow5) : Nat :=
  natCeilShift56K
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 r5.e50) (wAbsK w.w1 r5.e51)) (wAbsK w.w2 r5.e52))
      (wAbsK w.w3 r5.e53)) (wAbsK w.w4 r5.e54)) (wAbsK w.w5 r5.e55))

@[inline] def gradSum56K (w : SBoxW) (g : SVec6) : Nat :=
  natCeilShift56K
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 g.p0) (wAbsK w.w1 g.p1)) (wAbsK w.w2 g.p2))
      (wAbsK w.w3 g.p3)) (wAbsK w.w4 g.p4)) (wAbsK w.w5 g.p5))

structure SFullSums where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  rs3 : Nat
  rs4 : Nat
  rs5 : Nat
  herr : Nat

@[inline] def sFullSumsK (w : SBoxW) (a : SBoxA) (e : SHess6) : SFullSums :=
  let r012 := e.r012
  let s0 := Nat.add (Nat.add (wAbsK w.w0 r012.e00) (wAbsK w.w1 r012.e10)) (wAbsK w.w2 r012.e20)
  let s1 := Nat.add (Nat.add (wAbsK w.w0 r012.e10) (wAbsK w.w1 r012.e11)) (wAbsK w.w2 r012.e21)
  let s2 := Nat.add (Nat.add (wAbsK w.w0 r012.e20) (wAbsK w.w1 r012.e21)) (wAbsK w.w2 r012.e22)
  Option.casesOn e.r3
    (Option.casesOn e.r4
      (Option.casesOn e.r5
        (let r0 := Bool.casesOn a.a0 Nat.zero (natCeilShift56K s0)
         let r1 := Bool.casesOn a.a1 Nat.zero (natCeilShift56K s1)
         let r2 := Bool.casesOn a.a2 Nat.zero (natCeilShift56K s2)
         let herr := natCeilShift57K (Nat.add (Nat.add (Bool.casesOn a.a0 Nat.zero (Nat.mul w.w0 r0)) (Bool.casesOn a.a1 Nat.zero (Nat.mul w.w1 r1))) (Bool.casesOn a.a2 Nat.zero (Nat.mul w.w2 r2)))
         ⟨r0, r1, r2, Nat.zero, Nat.zero, Nat.zero, herr⟩)
        (fun r5 =>
          let r0 := Bool.casesOn a.a0 Nat.zero (natCeilShift56K (Nat.add s0 (wAbsK w.w5 r5.e50)))
          let r1 := Bool.casesOn a.a1 Nat.zero (natCeilShift56K (Nat.add s1 (wAbsK w.w5 r5.e51)))
          let r2 := Bool.casesOn a.a2 Nat.zero (natCeilShift56K (Nat.add s2 (wAbsK w.w5 r5.e52)))
          let rs5 := row5SumK w r5
          let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Bool.casesOn a.a0 Nat.zero (Nat.mul w.w0 r0)) (Bool.casesOn a.a1 Nat.zero (Nat.mul w.w1 r1))) (Bool.casesOn a.a2 Nat.zero (Nat.mul w.w2 r2))) (Nat.mul w.w5 rs5))
          ⟨r0, r1, r2, Nat.zero, Nat.zero, rs5, herr⟩))
      (fun r4 =>
        let s04 := Nat.add s0 (wAbsK w.w4 r4.e40)
        let s14 := Nat.add s1 (wAbsK w.w4 r4.e41)
        let s24 := Nat.add s2 (wAbsK w.w4 r4.e42)
        let s4_04 := Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 r4.e40) (wAbsK w.w1 r4.e41)) (wAbsK w.w2 r4.e42)) (wAbsK w.w3 r4.e43)) (wAbsK w.w4 r4.e44)
        Option.casesOn e.r5
          (let r0 := Bool.casesOn a.a0 Nat.zero (natCeilShift56K s04)
           let r1 := Bool.casesOn a.a1 Nat.zero (natCeilShift56K s14)
           let r2 := Bool.casesOn a.a2 Nat.zero (natCeilShift56K s24)
           let rs4 := natCeilShift56K s4_04
           let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Bool.casesOn a.a0 Nat.zero (Nat.mul w.w0 r0)) (Bool.casesOn a.a1 Nat.zero (Nat.mul w.w1 r1))) (Bool.casesOn a.a2 Nat.zero (Nat.mul w.w2 r2))) (Nat.mul w.w4 rs4))
           ⟨r0, r1, r2, Nat.zero, rs4, Nat.zero, herr⟩)
          (fun r5 =>
            let r0 := Bool.casesOn a.a0 Nat.zero (natCeilShift56K (Nat.add s04 (wAbsK w.w5 r5.e50)))
            let r1 := Bool.casesOn a.a1 Nat.zero (natCeilShift56K (Nat.add s14 (wAbsK w.w5 r5.e51)))
            let r2 := Bool.casesOn a.a2 Nat.zero (natCeilShift56K (Nat.add s24 (wAbsK w.w5 r5.e52)))
            let rs4 := natCeilShift56K (Nat.add s4_04 (wAbsK w.w5 r5.e54))
            let rs5 := row5SumK w r5
            let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn a.a0 Nat.zero (Nat.mul w.w0 r0)) (Bool.casesOn a.a1 Nat.zero (Nat.mul w.w1 r1))) (Bool.casesOn a.a2 Nat.zero (Nat.mul w.w2 r2))) (Nat.mul w.w4 rs4)) (Nat.mul w.w5 rs5))
            ⟨r0, r1, r2, Nat.zero, rs4, rs5, herr⟩)))
    (fun r3 =>
      let s03 := Nat.add s0 (wAbsK w.w3 r3.e30)
      let s13 := Nat.add s1 (wAbsK w.w3 r3.e31)
      let s23 := Nat.add s2 (wAbsK w.w3 r3.e32)
      let s3_03 := Nat.add (Nat.add (Nat.add (wAbsK w.w0 r3.e30) (wAbsK w.w1 r3.e31)) (wAbsK w.w2 r3.e32)) (wAbsK w.w3 r3.e33)
      Option.casesOn e.r4
        (Option.casesOn e.r5
          (let r0 := Bool.casesOn a.a0 Nat.zero (natCeilShift56K s03)
           let r1 := Bool.casesOn a.a1 Nat.zero (natCeilShift56K s13)
           let r2 := Bool.casesOn a.a2 Nat.zero (natCeilShift56K s23)
           let rs3 := natCeilShift56K s3_03
           let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Bool.casesOn a.a0 Nat.zero (Nat.mul w.w0 r0)) (Bool.casesOn a.a1 Nat.zero (Nat.mul w.w1 r1))) (Bool.casesOn a.a2 Nat.zero (Nat.mul w.w2 r2))) (Nat.mul w.w3 rs3))
           ⟨r0, r1, r2, rs3, Nat.zero, Nat.zero, herr⟩)
          (fun r5 =>
            let r0 := Bool.casesOn a.a0 Nat.zero (natCeilShift56K (Nat.add s03 (wAbsK w.w5 r5.e50)))
            let r1 := Bool.casesOn a.a1 Nat.zero (natCeilShift56K (Nat.add s13 (wAbsK w.w5 r5.e51)))
            let r2 := Bool.casesOn a.a2 Nat.zero (natCeilShift56K (Nat.add s23 (wAbsK w.w5 r5.e52)))
            let rs3 := natCeilShift56K (Nat.add s3_03 (wAbsK w.w5 r5.e53))
            let rs5 := row5SumK w r5
            let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn a.a0 Nat.zero (Nat.mul w.w0 r0)) (Bool.casesOn a.a1 Nat.zero (Nat.mul w.w1 r1))) (Bool.casesOn a.a2 Nat.zero (Nat.mul w.w2 r2))) (Nat.mul w.w3 rs3)) (Nat.mul w.w5 rs5))
            ⟨r0, r1, r2, rs3, Nat.zero, rs5, herr⟩))
        (fun r4 =>
          let s04 := Nat.add s03 (wAbsK w.w4 r4.e40)
          let s14 := Nat.add s13 (wAbsK w.w4 r4.e41)
          let s24 := Nat.add s23 (wAbsK w.w4 r4.e42)
          let s34 := Nat.add s3_03 (wAbsK w.w4 r4.e43)
          let s4_04 := Nat.add (Nat.add (Nat.add (Nat.add (wAbsK w.w0 r4.e40) (wAbsK w.w1 r4.e41)) (wAbsK w.w2 r4.e42)) (wAbsK w.w3 r4.e43)) (wAbsK w.w4 r4.e44)
          Option.casesOn e.r5
            (let r0 := Bool.casesOn a.a0 Nat.zero (natCeilShift56K s04)
             let r1 := Bool.casesOn a.a1 Nat.zero (natCeilShift56K s14)
             let r2 := Bool.casesOn a.a2 Nat.zero (natCeilShift56K s24)
             let rs3 := natCeilShift56K s34
             let rs4 := natCeilShift56K s4_04
             let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn a.a0 Nat.zero (Nat.mul w.w0 r0)) (Bool.casesOn a.a1 Nat.zero (Nat.mul w.w1 r1))) (Bool.casesOn a.a2 Nat.zero (Nat.mul w.w2 r2))) (Nat.mul w.w3 rs3)) (Nat.mul w.w4 rs4))
             ⟨r0, r1, r2, rs3, rs4, Nat.zero, herr⟩)
            (fun r5 =>
              let r0 := Bool.casesOn a.a0 Nat.zero (natCeilShift56K (Nat.add s04 (wAbsK w.w5 r5.e50)))
              let r1 := Bool.casesOn a.a1 Nat.zero (natCeilShift56K (Nat.add s14 (wAbsK w.w5 r5.e51)))
              let r2 := Bool.casesOn a.a2 Nat.zero (natCeilShift56K (Nat.add s24 (wAbsK w.w5 r5.e52)))
              let rs3 := natCeilShift56K (Nat.add s34 (wAbsK w.w5 r5.e53))
              let rs4 := natCeilShift56K (Nat.add s4_04 (wAbsK w.w5 r5.e54))
              let rs5 := row5SumK w r5
              let herr := natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn a.a0 Nat.zero (Nat.mul w.w0 r0)) (Bool.casesOn a.a1 Nat.zero (Nat.mul w.w1 r1))) (Bool.casesOn a.a2 Nat.zero (Nat.mul w.w2 r2))) (Nat.mul w.w3 rs3)) (Nat.mul w.w4 rs4)) (Nat.mul w.w5 rs5))
              ⟨r0, r1, r2, rs3, rs4, rs5, herr⟩)))

/-- Computes `(sVB56Spec box A, sPB56Spec box A)` in a SINGLE pass over the Hessian. -/
def sVBPB56K (box : SBox56) (X : SJet56) : SI × SVec6 :=
  SJet56.casesOn X
    (fun v => (v, sVecZeroK))
    (fun v g => (siInflateK v (gradSum56K box.w g), g))
    (fun v g e =>
      let w := box.w
      let a := box.a
      let fs := sFullSumsK w a e
      let vb := siInflateK v (Nat.add (gradSum56K w g) fs.herr)
      let p3 := Option.casesOn e.r3 g.p3 (fun _ => siInflateK g.p3 fs.rs3)
      let p4 := Option.casesOn e.r4 g.p4 (fun _ => siInflateK g.p4 fs.rs4)
      let p5 := Option.casesOn e.r5 g.p5 (fun _ => siInflateK g.p5 fs.rs5)
      let pb : SVec6 :=
        ⟨Bool.casesOn a.a0 .zero (siInflateK g.p0 fs.r0),
         Bool.casesOn a.a1 .zero (siInflateK g.p1 fs.r1),
         Bool.casesOn a.a2 .zero (siInflateK g.p2 fs.r2),
         p3, p4, p5⟩
      (vb, pb))

def sPB56K (box : SBox56) (X : SJet56) : SVec6 :=
  SJet56.casesOn X
    (fun _ => sVecZeroK)
    (fun _ g => g)
    (fun _ g e =>
      let w := box.w; let a := box.a
      ⟨Bool.casesOn a.a0 .zero (siInflateK g.p0 (row0SumK w e)),
       Bool.casesOn a.a1 .zero (siInflateK g.p1 (row1SumK w e)),
       Bool.casesOn a.a2 .zero (siInflateK g.p2 (row2SumK w e)),
       Option.casesOn e.r3 g.p3 (fun r3 => siInflateK g.p3 (row3SumK w e r3)),
       Option.casesOn e.r4 g.p4 (fun r4 => siInflateK g.p4 (row4SumK w e r4)),
       Option.casesOn e.r5 g.p5 (fun r5 => siInflateK g.p5 (row5SumK w r5))⟩)

def sVB56K (box : SBox56) (X : SJet56) : SI :=
  SJet56.casesOn X
    (fun v => v)
    (fun v g => siInflateK v (gradSum56K box.w g))
    (fun v g e =>
      let fs := sFullSumsK box.w box.a e
      siInflateK v (Nat.add (gradSum56K box.w g) fs.herr))

def sSlackOk56K (box : SBox56) (root : SJet56) : Bool :=
  SI.casesOn root.val false
    (fun lo _ =>
      let infl := SJet56.casesOn root
        (fun _ => Nat.zero)
        (fun _ g => gradSum56K box.w g)
        (fun _ g e =>
          let fs := sFullSumsK box.w box.a e
          Nat.add (gradSum56K box.w g) fs.herr)
      Nat.ble (Nat.add infl (Nat.succ Nat.zero)) lo)
    (fun _ _ => false)
    (fun _ _ => false)

@[inline] def siNonPosK (I : SI) : Bool :=
  SI.casesOn I true (fun _ b => Nat.beq b Nat.zero) (fun _ _ => true) (fun _ b => Nat.beq b Nat.zero)

def sCheckConcave56K (box : SBox56) (root : SJet56) (dim : Fin 6) : Bool :=
  let d := dim.val
  let act :=
    Bool.casesOn (Nat.ble d 2)
      (Bool.casesOn (Nat.beq d 3)
        (Bool.casesOn (Nat.beq d 4) box.a.a5 box.a.a4)
        box.a.a3)
      (Bool.casesOn (Nat.beq d 0)
        (Bool.casesOn (Nat.beq d 1) box.a.a2 box.a.a1)
        box.a.a0)
  Bool.casesOn act false
    (SJet56.casesOn root
      (fun _ => true)
      (fun _ _ => true)
      (fun _ _ e =>
        let diag :=
          Bool.casesOn (Nat.ble d 2)
            (Bool.casesOn (Nat.beq d 3)
              (Bool.casesOn (Nat.beq d 4)
                (Option.casesOn e.r5 .zero (fun r => r.e55))
                (Option.casesOn e.r4 .zero (fun r => r.e44)))
              (Option.casesOn e.r3 .zero (fun r => r.e33)))
            (Bool.casesOn (Nat.beq d 0)
              (Bool.casesOn (Nat.beq d 1) e.r012.e22 e.r012.e11)
              e.r012.e00)
        siNonPosK diag))

/-! ## Jet Operations (`add`, `sub`, `mulK`, `sqr`, `mulS`, `unary`, `inv`, `sqrt`, `atan`) -/

@[inline] def addGK (a b : SVec6) : SVec6 :=
  ⟨siAddK a.p0 b.p0, siAddK a.p1 b.p1, siAddK a.p2 b.p2, siAddK a.p3 b.p3, siAddK a.p4 b.p4, siAddK a.p5 b.p5⟩
@[inline] def subGK (a b : SVec6) : SVec6 :=
  ⟨siSubK a.p0 b.p0, siSubK a.p1 b.p1, siSubK a.p2 b.p2, siSubK a.p3 b.p3, siSubK a.p4 b.p4, siSubK a.p5 b.p5⟩
@[inline] def negGK (b : SVec6) : SVec6 :=
  ⟨siNegK b.p0, siNegK b.p1, siNegK b.p2, siNegK b.p3, siNegK b.p4, siNegK b.p5⟩
@[inline] def mulKGK (a : SVec6) (c : SI) : SVec6 :=
  ⟨siMul56K a.p0 c, siMul56K a.p1 c, siMul56K a.p2 c, siMul56K a.p3 c, siMul56K a.p4 c, siMul56K a.p5 c⟩

@[inline] def addHK (a b : SHess6) : SHess6 :=
  ⟨⟨siAddK a.r012.e00 b.r012.e00, siAddK a.r012.e10 b.r012.e10, siAddK a.r012.e11 b.r012.e11,
    siAddK a.r012.e20 b.r012.e20, siAddK a.r012.e21 b.r012.e21, siAddK a.r012.e22 b.r012.e22⟩,
   Option.casesOn a.r3 b.r3 (fun x => Option.casesOn b.r3 (some x) (fun y => some ⟨siAddK x.e30 y.e30, siAddK x.e31 y.e31, siAddK x.e32 y.e32, siAddK x.e33 y.e33⟩)),
   Option.casesOn a.r4 b.r4 (fun x => Option.casesOn b.r4 (some x) (fun y => some ⟨siAddK x.e40 y.e40, siAddK x.e41 y.e41, siAddK x.e42 y.e42, siAddK x.e43 y.e43, siAddK x.e44 y.e44⟩)),
   Option.casesOn a.r5 b.r5 (fun x => Option.casesOn b.r5 (some x) (fun y => some ⟨siAddK x.e50 y.e50, siAddK x.e51 y.e51, siAddK x.e52 y.e52, siAddK x.e53 y.e53, siAddK x.e54 y.e54, siAddK x.e55 y.e55⟩))⟩

@[inline] def negHK (b : SHess6) : SHess6 :=
  ⟨⟨siNegK b.r012.e00, siNegK b.r012.e10, siNegK b.r012.e11, siNegK b.r012.e20, siNegK b.r012.e21,
      siNegK b.r012.e22⟩,
   Option.casesOn b.r3 none (fun x => some ⟨siNegK x.e30, siNegK x.e31, siNegK x.e32, siNegK x.e33⟩),
   Option.casesOn b.r4 none (fun x => some ⟨siNegK x.e40, siNegK x.e41, siNegK x.e42, siNegK x.e43, siNegK x.e44⟩),
   Option.casesOn b.r5 none (fun x => some ⟨siNegK x.e50, siNegK x.e51, siNegK x.e52, siNegK x.e53, siNegK x.e54, siNegK x.e55⟩)⟩

@[inline] def subHK (a b : SHess6) : SHess6 :=
  ⟨⟨siSubK a.r012.e00 b.r012.e00, siSubK a.r012.e10 b.r012.e10, siSubK a.r012.e11 b.r012.e11,
    siSubK a.r012.e20 b.r012.e20, siSubK a.r012.e21 b.r012.e21, siSubK a.r012.e22 b.r012.e22⟩,
   Option.casesOn b.r3 a.r3 (fun y => Option.casesOn a.r3 (some ⟨siNegK y.e30, siNegK y.e31, siNegK y.e32, siNegK y.e33⟩) (fun x => some ⟨siSubK x.e30 y.e30, siSubK x.e31 y.e31, siSubK x.e32 y.e32, siSubK x.e33 y.e33⟩)),
   Option.casesOn b.r4 a.r4 (fun y => Option.casesOn a.r4 (some ⟨siNegK y.e40, siNegK y.e41, siNegK y.e42, siNegK y.e43, siNegK y.e44⟩) (fun x => some ⟨siSubK x.e40 y.e40, siSubK x.e41 y.e41, siSubK x.e42 y.e42, siSubK x.e43 y.e43, siSubK x.e44 y.e44⟩)),
   Option.casesOn b.r5 a.r5 (fun y => Option.casesOn a.r5 (some ⟨siNegK y.e50, siNegK y.e51, siNegK y.e52, siNegK y.e53, siNegK y.e54, siNegK y.e55⟩) (fun x => some ⟨siSubK x.e50 y.e50, siSubK x.e51 y.e51, siSubK x.e52 y.e52, siSubK x.e53 y.e53, siSubK x.e54 y.e54, siSubK x.e55 y.e55⟩))⟩

@[inline] def mulKHK (e : SHess6) (c : SI) : SHess6 :=
  ⟨⟨siMul56K e.r012.e00 c, siMul56K e.r012.e10 c, siMul56K e.r012.e11 c,
    siMul56K e.r012.e20 c, siMul56K e.r012.e21 c, siMul56K e.r012.e22 c⟩,
   Option.casesOn e.r3 none (fun r => some ⟨siMul56K r.e30 c, siMul56K r.e31 c, siMul56K r.e32 c, siMul56K r.e33 c⟩),
   Option.casesOn e.r4 none (fun r => some ⟨siMul56K r.e40 c, siMul56K r.e41 c, siMul56K r.e42 c, siMul56K r.e43 c, siMul56K r.e44 c⟩),
   Option.casesOn e.r5 none (fun r => some ⟨siMul56K r.e50 c, siMul56K r.e51 c, siMul56K r.e52 c, siMul56K r.e53 c, siMul56K r.e54 c, siMul56K r.e55 c⟩)⟩

def sAddJet56K (A B : SJet56) : SJet56 :=
  SJet56.casesOn A
    (fun av => SJet56.casesOn B
      (fun bv => .const (siAddK av bv))
      (fun bv bg => .lin (siAddK av bv) bg)
      (fun bv bg be => .full (siAddK av bv) bg be))
    (fun av ag => SJet56.casesOn B
      (fun bv => .lin (siAddK av bv) ag)
      (fun bv bg => .lin (siAddK av bv) (addGK ag bg))
      (fun bv bg be => .full (siAddK av bv) (addGK ag bg) be))
    (fun av ag ae => SJet56.casesOn B
      (fun bv => .full (siAddK av bv) ag ae)
      (fun bv bg => .full (siAddK av bv) (addGK ag bg) ae)
      (fun bv bg be => .full (siAddK av bv) (addGK ag bg) (addHK ae be)))

def sSubJet56K (A B : SJet56) : SJet56 :=
  SJet56.casesOn A
    (fun av => SJet56.casesOn B
      (fun bv => .const (siSubK av bv))
      (fun bv bg => .lin (siSubK av bv) (negGK bg))
      (fun bv bg be => .full (siSubK av bv) (negGK bg) (negHK be)))
    (fun av ag => SJet56.casesOn B
      (fun bv => .lin (siSubK av bv) ag)
      (fun bv bg => .lin (siSubK av bv) (subGK ag bg))
      (fun bv bg be => .full (siSubK av bv) (subGK ag bg) (negHK be)))
    (fun av ag ae => SJet56.casesOn B
      (fun bv => .full (siSubK av bv) ag ae)
      (fun bv bg => .full (siSubK av bv) (subGK ag bg) ae)
      (fun bv bg be => .full (siSubK av bv) (subGK ag bg) (subHK ae be)))

def sMulJetK56K (A : SJet56) (c : SI) : SJet56 :=
  SI.casesOn c (.const .zero)
    (fun _ _ => SJet56.casesOn A
      (fun av => .const (siMul56K av c))
      (fun av ag => .lin (siMul56K av c) (mulKGK ag c))
      (fun av ag ae => .full (siMul56K av c) (mulKGK ag c) (mulKHK ae c)))
    (fun _ _ => SJet56.casesOn A
      (fun av => .const (siMul56K av c))
      (fun av ag => .lin (siMul56K av c) (mulKGK ag c))
      (fun av ag ae => .full (siMul56K av c) (mulKGK ag c) (mulKHK ae c)))
    (fun _ _ => SJet56.casesOn A
      (fun av => .const (siMul56K av c))
      (fun av ag => .lin (siMul56K av c) (mulKGK ag c))
      (fun av ag ae => .full (siMul56K av c) (mulKGK ag c) (mulKHK ae c)))

@[inline] def sSqE56K (VA ae pai paj : SI) : SI :=
  siDblK (siAddK (siMul56K ae VA) (siMul56K pai paj))

def sSqrLinHK (a : SBoxA) (g : SVec6) : SHess6 :=
  ⟨⟨siDblK (siMul56K g.p0 g.p0), siDblK (siMul56K g.p1 g.p0), siDblK (siMul56K g.p1 g.p1),
    siDblK (siMul56K g.p2 g.p0), siDblK (siMul56K g.p2 g.p1), siDblK (siMul56K g.p2 g.p2)⟩,
   Bool.casesOn a.a3 none (some ⟨siDblK (siMul56K g.p3 g.p0), siDblK (siMul56K g.p3 g.p1), siDblK (siMul56K g.p3 g.p2), siDblK (siMul56K g.p3 g.p3)⟩),
   Bool.casesOn a.a4 none (some ⟨siDblK (siMul56K g.p4 g.p0), siDblK (siMul56K g.p4 g.p1), siDblK (siMul56K g.p4 g.p2), siDblK (siMul56K g.p4 g.p3), siDblK (siMul56K g.p4 g.p4)⟩),
   Bool.casesOn a.a5 none (some ⟨siDblK (siMul56K g.p5 g.p0), siDblK (siMul56K g.p5 g.p1), siDblK (siMul56K g.p5 g.p2), siDblK (siMul56K g.p5 g.p3), siDblK (siMul56K g.p5 g.p4), siDblK (siMul56K g.p5 g.p5)⟩)⟩

def sSqrFullHK (a : SBoxA) (VA : SI) (PA : SVec6) (e : SHess6) : SHess6 :=
  ⟨⟨sSqE56K VA e.r012.e00 PA.p0 PA.p0, sSqE56K VA e.r012.e10 PA.p1 PA.p0, sSqE56K VA e.r012.e11
      PA.p1 PA.p1,
    sSqE56K VA e.r012.e20 PA.p2 PA.p0, sSqE56K VA e.r012.e21 PA.p2 PA.p1, sSqE56K VA e.r012.e22 PA.p2 PA.p2⟩,
   Bool.casesOn a.a3 none
     (Option.casesOn e.r3
       (some ⟨siDblK (siMul56K PA.p3 PA.p0), siDblK (siMul56K PA.p3 PA.p1), siDblK (siMul56K PA.p3 PA.p2), siDblK (siMul56K PA.p3 PA.p3)⟩)
       (fun r => some ⟨sSqE56K VA r.e30 PA.p3 PA.p0, sSqE56K VA r.e31 PA.p3 PA.p1, sSqE56K VA r.e32
           PA.p3 PA.p2, sSqE56K VA r.e33 PA.p3 PA.p3⟩)),
   Bool.casesOn a.a4 none
     (Option.casesOn e.r4
       (some ⟨siDblK (siMul56K PA.p4 PA.p0), siDblK (siMul56K PA.p4 PA.p1), siDblK (siMul56K PA.p4 PA.p2), siDblK (siMul56K PA.p4 PA.p3), siDblK (siMul56K PA.p4 PA.p4)⟩)
       (fun r => some ⟨sSqE56K VA r.e40 PA.p4 PA.p0, sSqE56K VA r.e41 PA.p4 PA.p1, sSqE56K VA r.e42
           PA.p4 PA.p2, sSqE56K VA r.e43 PA.p4 PA.p3, sSqE56K VA r.e44 PA.p4 PA.p4⟩)),
   Bool.casesOn a.a5 none
     (Option.casesOn e.r5
       (some ⟨siDblK (siMul56K PA.p5 PA.p0), siDblK (siMul56K PA.p5 PA.p1), siDblK (siMul56K PA.p5 PA.p2), siDblK (siMul56K PA.p5 PA.p3), siDblK (siMul56K PA.p5 PA.p4), siDblK (siMul56K PA.p5 PA.p5)⟩)
       (fun r => some ⟨sSqE56K VA r.e50 PA.p5 PA.p0, sSqE56K VA r.e51 PA.p5 PA.p1, sSqE56K VA r.e52 PA.p5 PA.p2, sSqE56K VA r.e53 PA.p5 PA.p3, sSqE56K VA r.e54 PA.p5 PA.p4, sSqE56K VA r.e55 PA.p5 PA.p5⟩))⟩

def sSqrJet56K (box : SBox56) (X : SJet56) : SJet56 :=
  SJet56.casesOn X
    (fun v => .const (siMul56K v v))
    (fun v g =>
      .full (siMul56K v v)
        ⟨siDblK (siMul56K g.p0 v), siDblK (siMul56K g.p1 v), siDblK (siMul56K g.p2 v),
         siDblK (siMul56K g.p3 v), siDblK (siMul56K g.p4 v), siDblK (siMul56K g.p5 v)⟩
        (sSqrLinHK box.a g))
    (fun v g e =>
      let (VA, PA) := sVBPB56K box (.full v g e)
      .full (siMul56K v v)
        ⟨siDblK (siMul56K g.p0 v), siDblK (siMul56K g.p1 v), siDblK (siMul56K g.p2 v),
         siDblK (siMul56K g.p3 v), siDblK (siMul56K g.p4 v), siDblK (siMul56K g.p5 v)⟩
        (sSqrFullHK box.a VA PA e))

@[inline] def sMulG56K (av bv : SI) (ag bg : SVec6) : SVec6 :=
  ⟨siAddK (siMul56K bg.p0 av) (siMul56K ag.p0 bv),
   siAddK (siMul56K bg.p1 av) (siMul56K ag.p1 bv),
   siAddK (siMul56K bg.p2 av) (siMul56K ag.p2 bv),
   siAddK (siMul56K bg.p3 av) (siMul56K ag.p3 bv),
   siAddK (siMul56K bg.p4 av) (siMul56K ag.p4 bv),
   siAddK (siMul56K bg.p5 av) (siMul56K ag.p5 bv)⟩

@[inline] def sMulE56K (VA VB ae be pai paj pbi pbj : SI) : SI :=
  siAddK (siAddK (siMul56K be VA) (siMul56K pbi paj))
         (siAddK (siMul56K ae VB) (siMul56K pai pbj))

@[inline] def sMulELin56K (pai paj pbi pbj : SI) : SI :=
  siAddK (siMul56K pbi paj) (siMul56K pai pbj)

def sMulLinHK (a : SBoxA) (PA PB : SVec6) : SHess6 :=
  ⟨⟨sMulELin56K PA.p0 PA.p0 PB.p0 PB.p0, sMulELin56K PA.p1 PA.p0 PB.p1 PB.p0, sMulELin56K PA.p1
      PA.p1 PB.p1 PB.p1,
    sMulELin56K PA.p2 PA.p0 PB.p2 PB.p0, sMulELin56K PA.p2 PA.p1 PB.p2 PB.p1, sMulELin56K PA.p2 PA.p2 PB.p2 PB.p2⟩,
   Bool.casesOn a.a3 none (some ⟨sMulELin56K PA.p3 PA.p0 PB.p3 PB.p0, sMulELin56K PA.p3 PA.p1 PB.p3 PB.p1, sMulELin56K PA.p3 PA.p2 PB.p3 PB.p2, sMulELin56K PA.p3 PA.p3 PB.p3 PB.p3⟩),
   Bool.casesOn a.a4 none (some ⟨sMulELin56K PA.p4 PA.p0 PB.p4 PB.p0, sMulELin56K PA.p4 PA.p1 PB.p4 PB.p1, sMulELin56K PA.p4 PA.p2 PB.p4 PB.p2, sMulELin56K PA.p4 PA.p3 PB.p4 PB.p3, sMulELin56K PA.p4 PA.p4 PB.p4 PB.p4⟩),
   Bool.casesOn a.a5 none (some ⟨sMulELin56K PA.p5 PA.p0 PB.p5 PB.p0, sMulELin56K PA.p5 PA.p1 PB.p5 PB.p1, sMulELin56K PA.p5 PA.p2 PB.p5 PB.p2, sMulELin56K PA.p5 PA.p3 PB.p5 PB.p3, sMulELin56K PA.p5 PA.p4 PB.p5 PB.p4, sMulELin56K PA.p5 PA.p5 PB.p5 PB.p5⟩)⟩

def sMulFullHK (a : SBoxA) (VA VB : SI) (PA PB : SVec6) (ae be : SHess6) : SHess6 :=
  let a0 := ae.r012; let b0 := be.r012
  ⟨⟨sMulE56K VA VB a0.e00 b0.e00 PA.p0 PA.p0 PB.p0 PB.p0,
    sMulE56K VA VB a0.e10 b0.e10 PA.p1 PA.p0 PB.p1 PB.p0, sMulE56K VA VB a0.e11 b0.e11 PA.p1 PA.p1 PB.p1 PB.p1,
    sMulE56K VA VB a0.e20 b0.e20 PA.p2 PA.p0 PB.p2 PB.p0, sMulE56K VA VB a0.e21 b0.e21 PA.p2 PA.p1 PB.p2 PB.p1,
    sMulE56K VA VB a0.e22 b0.e22 PA.p2 PA.p2 PB.p2 PB.p2⟩,
   Bool.casesOn a.a3 none
     (let ra : SRow3 := Option.casesOn ae.r3 sRow3Zero (fun r => r)
      let rb : SRow3 := Option.casesOn be.r3 sRow3Zero (fun r => r)
      some ⟨sMulE56K VA VB ra.e30 rb.e30 PA.p3 PA.p0 PB.p3 PB.p0, sMulE56K VA VB ra.e31 rb.e31 PA.p3 PA.p1 PB.p3 PB.p1,
            sMulE56K VA VB ra.e32 rb.e32 PA.p3 PA.p2 PB.p3 PB.p2, sMulE56K VA VB ra.e33 rb.e33 PA.p3 PA.p3 PB.p3 PB.p3⟩),
   Bool.casesOn a.a4 none
     (let ra : SRow4 := Option.casesOn ae.r4 sRow4Zero (fun r => r)
      let rb : SRow4 := Option.casesOn be.r4 sRow4Zero (fun r => r)
      some ⟨sMulE56K VA VB ra.e40 rb.e40 PA.p4 PA.p0 PB.p4 PB.p0, sMulE56K VA VB ra.e41 rb.e41 PA.p4 PA.p1 PB.p4 PB.p1,
            sMulE56K VA VB ra.e42 rb.e42 PA.p4 PA.p2 PB.p4 PB.p2, sMulE56K VA VB ra.e43 rb.e43 PA.p4 PA.p3 PB.p4 PB.p3,
            sMulE56K VA VB ra.e44 rb.e44 PA.p4 PA.p4 PB.p4 PB.p4⟩),
   Bool.casesOn a.a5 none
     (let ra : SRow5 := Option.casesOn ae.r5 sRow5Zero (fun r => r)
      let rb : SRow5 := Option.casesOn be.r5 sRow5Zero (fun r => r)
      some ⟨sMulE56K VA VB ra.e50 rb.e50 PA.p5 PA.p0 PB.p5 PB.p0, sMulE56K VA VB ra.e51 rb.e51 PA.p5 PA.p1 PB.p5 PB.p1,
            sMulE56K VA VB ra.e52 rb.e52 PA.p5 PA.p2 PB.p5 PB.p2, sMulE56K VA VB ra.e53 rb.e53 PA.p5 PA.p3 PB.p5 PB.p3,
            sMulE56K VA VB ra.e54 rb.e54 PA.p5 PA.p4 PB.p5 PB.p4, sMulE56K VA VB ra.e55 rb.e55 PA.p5 PA.p5 PB.p5 PB.p5⟩)⟩

def sMulJetS56K (box : SBox56) (A B : SJet56) : SJet56 :=
  SJet56.casesOn A
    (fun av => sMulJetK56K B av)
    (fun av ag => SJet56.casesOn B
      (fun bv => sMulJetK56K (.lin av ag) bv)
      (fun bv bg => .full (siMul56K av bv) (sMulG56K av bv ag bg) (sMulLinHK box.a ag bg))
      (fun bv bg be =>
        .full (siMul56K av bv) (sMulG56K av bv ag bg)
          (sMulFullHK box.a (sVB56K box (.lin av ag)) .zero ag (sPB56K box (.full bv bg be)) sHessZero be)))
    (fun av ag ae => SJet56.casesOn B
      (fun bv => sMulJetK56K (.full av ag ae) bv)
      (fun bv bg =>
        .full (siMul56K av bv) (sMulG56K av bv ag bg)
          (sMulFullHK box.a .zero (sVB56K box (.lin bv bg)) (sPB56K box (.full av ag ae)) bg ae sHessZero))
      (fun bv bg be =>
        let (VA, PA) := sVBPB56K box (.full av ag ae)
        let (VB, PB) := sVBPB56K box (.full bv bg be)
        .full (siMul56K av bv) (sMulG56K av bv ag bg)
          (sMulFullHK box.a VA VB PA PB ae be)))

def sUnaryLinHK (a : SBoxA) (S g : SVec6) : SHess6 :=
  ⟨⟨siMul56K S.p0 g.p0, siMul56K S.p0 g.p1, siMul56K S.p1 g.p1,
    siMul56K S.p0 g.p2, siMul56K S.p1 g.p2, siMul56K S.p2 g.p2⟩,
   Bool.casesOn a.a3 none (some ⟨siMul56K S.p0 g.p3, siMul56K S.p1 g.p3, siMul56K S.p2 g.p3, siMul56K S.p3 g.p3⟩),
   Bool.casesOn a.a4 none (some ⟨siMul56K S.p0 g.p4, siMul56K S.p1 g.p4, siMul56K S.p2 g.p4, siMul56K S.p3 g.p4, siMul56K S.p4 g.p4⟩),
   Bool.casesOn a.a5 none (some ⟨siMul56K S.p0 g.p5, siMul56K S.p1 g.p5, siMul56K S.p2 g.p5, siMul56K S.p3 g.p5, siMul56K S.p4 g.p5, siMul56K S.p5 g.p5⟩)⟩

@[inline] def sUEH56K (uFb ae pai sj : SI) : SI :=
  siAddK (siMul56K sj pai) (siMul56K ae uFb)

def sUnaryFullHK (a : SBoxA) (uFb : SI) (S PA : SVec6) (e : SHess6) : SHess6 :=
  ⟨⟨sUEH56K uFb e.r012.e00 PA.p0 S.p0, sUEH56K uFb e.r012.e10 PA.p1 S.p0, sUEH56K uFb e.r012.e11
      PA.p1 S.p1,
    sUEH56K uFb e.r012.e20 PA.p2 S.p0, sUEH56K uFb e.r012.e21 PA.p2 S.p1, sUEH56K uFb e.r012.e22 PA.p2 S.p2⟩,
   Bool.casesOn a.a3 none
     (let r : SRow3 := Option.casesOn e.r3 sRow3Zero (fun x => x)
      some ⟨sUEH56K uFb r.e30 PA.p3 S.p0, sUEH56K uFb r.e31 PA.p3 S.p1, sUEH56K uFb r.e32 PA.p3 S.p2, sUEH56K uFb r.e33 PA.p3 S.p3⟩),
   Bool.casesOn a.a4 none
     (let r : SRow4 := Option.casesOn e.r4 sRow4Zero (fun x => x)
      some ⟨sUEH56K uFb r.e40 PA.p4 S.p0, sUEH56K uFb r.e41 PA.p4 S.p1, sUEH56K uFb r.e42 PA.p4 S.p2, sUEH56K uFb r.e43 PA.p4 S.p3, sUEH56K uFb r.e44 PA.p4 S.p4⟩),
   Bool.casesOn a.a5 none
     (let r : SRow5 := Option.casesOn e.r5 sRow5Zero (fun x => x)
      some ⟨sUEH56K uFb r.e50 PA.p5 S.p0, sUEH56K uFb r.e51 PA.p5 S.p1, sUEH56K uFb r.e52 PA.p5 S.p2, sUEH56K uFb r.e53 PA.p5 S.p3, sUEH56K uFb r.e54 PA.p5 S.p4, sUEH56K uFb r.e55 PA.p5 S.p5⟩)⟩

def sUnaryJetWithPB56K (a : SBoxA) (A : SJet56) (PA : SVec6) (uV uFv uFb uSb : SI) : SJet56 :=
  SJet56.casesOn A
    (fun _ => .const uV)
    (fun _ g => .full uV (mulKGK g uFv) (sUnaryLinHK a (mulKGK g uSb) g))
    (fun _ g e => .full uV (mulKGK g uFv) (sUnaryFullHK a uFb (mulKGK PA uSb) PA e))

def sInvJet56K (invPosOnly : Bool) (box : SBox56) (A : SJet56) : Option SJet56 :=
  let inv : SI → Option SI := Bool.casesOn invPosOnly siInv56K siInvPos56K
  SJet56.casesOn A
    (fun v => Option.casesOn (inv v) none (fun r => some (.const r)))
    (fun v g =>
      let (VB, PA) := sVBPB56K box (.lin v g)
      Option.casesOn (inv v) none fun invV =>
        Option.casesOn (inv VB) none fun invB =>
          let invB2 := siMul56K invB invB
          some (sUnaryJetWithPB56K box.a (.lin v g) PA invV (siNegK (siMul56K invV invV)) (siNegK invB2) (siDblK (siMul56K invB2 invB))))
    (fun v g e =>
      let (VB, PA) := sVBPB56K box (.full v g e)
      Option.casesOn (inv v) none fun invV =>
        Option.casesOn (inv VB) none fun invB =>
          let invB2 := siMul56K invB invB
          some (sUnaryJetWithPB56K box.a (.full v g e) PA invV (siNegK (siMul56K invV invV)) (siNegK invB2) (siDblK (siMul56K invB2 invB))))

def sSqrtJet56K (box : SBox56) (p0 p1 p2 p3 : QR) (A : SJet56) : Option SJet56 :=
  let (VB, PA) := sVBPB56K box A
  Option.casesOn (siSqrtBr56K A.val p0 p1) none fun uV =>
    Option.casesOn (siSqrtBr56K VB p2 p3) none fun uB =>
      Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
        Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
          Option.casesOn (siInvPos56K (siDblK VB)) none fun inv2VB =>
            some (sUnaryJetWithPB56K box.a A PA uV uFv uFb (siNegK (siMul56K uFb inv2VB)))

def sAtanJet56K (box : SBox56) (A : SJet56) : Option SJet56 :=
  let (VB, PA) := sVBPB56K box A
  some (sUnaryJetWithPB56K box.a A PA (siAtanValue56K A.val) (siAtanFirst56K A.val) (siAtanFirst56K VB) (siCapTight56K VB))

def mkCoordS56K (box : SBox56) (k : Nat) : Option SJet56 :=
  Bool.casesOn (Nat.ble k 2)
    (Bool.casesOn (Nat.beq k 3)
      (Bool.casesOn (Nat.beq k 4)
        (Bool.casesOn (Nat.beq k 5) none
          (some (Bool.casesOn box.a.a5 (.const box.c.c5) (.lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩))))
        (some (Bool.casesOn box.a.a4 (.const box.c.c4) (.lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩))))
      (some (Bool.casesOn box.a.a3 (.const box.c.c3) (.lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩))))
    (Bool.casesOn (Nat.beq k 0)
      (Bool.casesOn (Nat.beq k 1)
        (some (Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)))
        (some (Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩))))
      (some (Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩))))

noncomputable def sRule56K (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (pre : Tree4 SJet56) (nd : NNode 6) : Option SJet56 :=
  let op := nd.op
  Bool.casesOn (Nat.ble op 3)
    (Bool.casesOn (Nat.beq op 4)
      (Bool.casesOn (Nat.beq op 5)
        (Bool.casesOn (Nat.beq op 6)
          (Bool.casesOn (Nat.beq op 7)
            (Bool.casesOn (Nat.beq op 11) none
              (Option.casesOn (tree4GetK pre nd.a) none (fun A => sAtanJet56K box A)))
            (lit7 nd))
          (Option.casesOn (tree4GetK pre nd.a) none (fun A => sSqrtJet56K box nd.p0 nd.p1 nd.p2 nd.p3 A)))
        (Option.casesOn (tree4GetK pre nd.a) none (fun A => sInvJet56K invPosOnly box A)))
      (Bool.casesOn (Nat.beq nd.a nd.b)
        (Option.casesOn (tree4GetK pre nd.a) none fun A =>
          Option.casesOn (tree4GetK pre nd.b) none fun B => some (sMulJetS56K box A B))
        (Option.casesOn (tree4GetK pre nd.a) none fun A => some (sSqrJet56K box A))))
    (Bool.casesOn (Nat.ble op 1)
      (Bool.casesOn (Nat.beq op 2)
        (Option.casesOn (tree4GetK pre nd.a) none fun A =>
          Option.casesOn (tree4GetK pre nd.b) none fun B => some (sSubJet56K A B))
        (Option.casesOn (tree4GetK pre nd.a) none fun A =>
          Option.casesOn (tree4GetK pre nd.b) none fun B => some (sAddJet56K A B)))
      (Bool.casesOn (Nat.beq op 0) (mkCoordS56K box nd.a) (some (.const (siPackQR56K nd.p0)))))

@[inline] def pKidsOKK (len : Nat) (nd : NNode 6) : Bool :=
  let op := nd.op
  Bool.casesOn (Nat.ble op 1)
    (Bool.casesOn (Nat.ble op 4)
      (Bool.casesOn (Nat.beq op 7)
        (Bool.casesOn (Nat.ble op 6)
          (Bool.casesOn (Nat.beq op 8)
            (Bool.casesOn (Nat.beq op 10)
              (Bool.casesOn (Nat.ble (Nat.add nd.a 1) len) false (Nat.ble (Nat.add nd.b 1) len))
              (Nat.ble (Nat.add nd.a 1) len))
            (Nat.ble (Nat.add nd.a 1) len))
          (Nat.ble (Nat.add nd.a 1) len))
        true)
      (Bool.casesOn (Nat.ble (Nat.add nd.a 1) len) false (Nat.ble (Nat.add nd.b 1) len)))
    true

noncomputable def sFuseNodes56K (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56) (box : SBox56) :
    List (NNode 6) → Nat → Tree4 SJet56 → Option SJet56 → Option SJet56
  | [], _, _, last => last
  | nd :: rest, len, pre, _ =>
      Bool.casesOn (Nat.ble len 16383) none
        (Bool.casesOn (pKidsOKK len nd) none
          (Option.casesOn (sRule56K invPosOnly lit7 box pre nd) none fun R =>
            let pre' := List.casesOn rest pre (fun _ _ => tree4Set8K pre len R)
            sFuseNodes56K invPosOnly lit7 box rest (Nat.add len 1) pre' (some R)))

@[inline] def b16Get (pre : Tree8 (Block16 SJet56)) (cur : Block16 SJet56) (curBi i : Nat) : SJet56 :=
  let bi := Nat.shiftRight i 4
  Bool.casesOn (Nat.beq bi curBi)
    (block16Get (tree8GetDef block16ZeroJet pre bi) i)
    (block16Get cur i)

def sRule56B16K (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (pre : Tree8 (Block16 SJet56)) (cur : Block16 SJet56) (curBi : Nat) (nd : NNode 6) : Option SJet56 :=
  let op := nd.op
  Bool.casesOn (Nat.ble op 3)
    (Bool.casesOn (Nat.beq op 4)
      (Bool.casesOn (Nat.beq op 5)
        (Bool.casesOn (Nat.beq op 6)
          (Bool.casesOn (Nat.beq op 7)
            (Bool.casesOn (Nat.beq op 11) none
              (sAtanJet56K box (b16Get pre cur curBi nd.a)))
            (lit7 nd))
          (sSqrtJet56K box nd.p0 nd.p1 nd.p2 nd.p3 (b16Get pre cur curBi nd.a)))
        (sInvJet56K invPosOnly box (b16Get pre cur curBi nd.a)))
      (Bool.casesOn (Nat.beq nd.a nd.b)
        (some (sMulJetS56K box (b16Get pre cur curBi nd.a) (b16Get pre cur curBi nd.b)))
        (some (sSqrJet56K box (b16Get pre cur curBi nd.a)))))
    (Bool.casesOn (Nat.ble op 1)
      (Bool.casesOn (Nat.beq op 2)
        (some (sSubJet56K (b16Get pre cur curBi nd.a) (b16Get pre cur curBi nd.b)))
        (some (sAddJet56K (b16Get pre cur curBi nd.a) (b16Get pre cur curBi nd.b))))
      (Bool.casesOn (Nat.beq op Nat.zero) (mkCoordS56K box nd.a) (some (.const (siPackQR56K nd.p0)))))

def sFuseNodes56B16K (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56) (box : SBox56) :
    List (NNode 6) → Nat → Tree8 (Block16 SJet56) → Block16 SJet56 → Option SJet56 → Option SJet56
  | [], _, _, _, last => last
  | nd :: rest, len, pre, cur, _ =>
      Bool.casesOn (Nat.ble len 16383) none
        (Bool.casesOn (pKidsOKK len nd) none
          (let curBi := Nat.shiftRight len 4
           Option.casesOn (sRule56B16K invPosOnly lit7 box pre cur curBi nd) none fun R =>
             List.casesOn rest
               (some R)
               (fun _ _ =>
                 let cur' := block16Set cur len R
                 Bool.casesOn (Nat.beq (Nat.land len 15) 15)
                   (sFuseNodes56B16K invPosOnly lit7 box rest (Nat.add len (Nat.succ Nat.zero)) pre cur' (some R))
                   (sFuseNodes56B16K invPosOnly lit7 box rest (Nat.add len (Nat.succ Nat.zero))
                     (tree8Set5 block16ZeroJet pre curBi cur') block16ZeroJet (some R)))))

def sEvalRoot56K (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (nodes : List (NNode 6)) : Option SJet56 :=
  sFuseNodes56B16K invPosOnly lit7 box nodes Nat.zero .empty block16ZeroJet none

def mkSBox56K (b : CBox6) : SBox56 :=
  let w0 := packQRUpNat56K (qrRad (b.lo 0) (b.hi 0))
  let w1 := packQRUpNat56K (qrRad (b.lo 1) (b.hi 1))
  let w2 := packQRUpNat56K (qrRad (b.lo 2) (b.hi 2))
  let w3 := packQRUpNat56K (qrRad (b.lo 3) (b.hi 3))
  let w4 := packQRUpNat56K (qrRad (b.lo 4) (b.hi 4))
  let w5 := packQRUpNat56K (qrRad (b.lo 5) (b.hi 5))
  ⟨⟨siPackQR56K (qrMid (b.lo 0) (b.hi 0)), siPackQR56K (qrMid (b.lo 1) (b.hi 1)),
    siPackQR56K (qrMid (b.lo 2) (b.hi 2)), siPackQR56K (qrMid (b.lo 3) (b.hi 3)),
    siPackQR56K (qrMid (b.lo 4) (b.hi 4)), siPackQR56K (qrMid (b.lo 5) (b.hi 5))⟩,
   ⟨w0, w1, w2, w3, w4, w5⟩,
   ⟨Nat.ble 1 w0, Nat.ble 1 w1, Nat.ble 1 w2, Nat.ble 1 w3, Nat.ble 1 w4, Nat.ble 1 w5⟩⟩

end Kepler.Nli.Engines.LpCompact
