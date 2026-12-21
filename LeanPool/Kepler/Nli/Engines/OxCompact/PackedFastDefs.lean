/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- PackedFastDefs — Mathlib-free island (lane `ox-mathlib-free-island-w1`).
--
-- Verbatim copies of the executable definitions of the landed packed checker
-- (Wt0JetKit / Wt0MatanData / NLI6.Jet6 / NLI6.Sound / NLI6.AtanN /
-- TaylorCert.Packed* / QitnpeaTermKit; sources marked per block below).
-- Mechanical changes vs the landed sources: every declaration is relocated into
-- the single namespace `OxI` (the three source namespaces are flattened) and
-- explicit `Kepler...`/`Wt0Jet.`/`NLI6.` prefixes are dropped.  No definition
-- body is edited; no theorem is copied.  Zero imports.
--
-- The checker path below is the tag dispatch
--   pCheckFuseTPS -> pFuseNodesTS -> pRuleXNT -> pRuleXWith -> pRuleWith -> evalStep
-- with every arithmetic operation on Int/Nat (`QR`/`QI`/`PInt`/`PQI`).
-- The ℚ-valued coefficient definitions (`atanCoefQ`/`atanPolyQ`) and all proofs
-- are omitted: they are not part of the executable path.

module

public import LeanPool.Kepler.Nli.Engines.BoxQRCore

@[expose] public section

namespace OxI

-- Kepler/Text/TaylorSecond/Wt0W/Wt0RoundKit.lean:34
/-- The `2^256` grid denominator. -/
def roundB : Nat := 2 ^ 256

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:372
def roundQI (I : QI) : QI :=
  ⟨⟨Int.ediv (I.lo.n * (roundB : Int)) ((I.lo.d : Int) + 1), roundB - 1⟩,
   ⟨-Int.ediv (-(I.hi.n * (roundB : Int))) ((I.hi.d : Int) + 1), roundB - 1⟩⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:582
def dZeroI : QI := QI.const dZero

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:585
def invFirst (I : QI) : QI := (I.inv.mul I.inv).neg

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:586
def invSecond (I : QI) : QI := (QI.const dTwo).mul ((I.inv.mul I.inv).mul I.inv)

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:589
def sqFirst (V : QI) : QI := (QI.scale dTwo V).inv

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:590
def sqSecond (V W : QI) : QI := ((QI.scale dTwo V).inv.mul (QI.scale dTwo W).inv).neg

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:1061
def dPos (x : QR) : Bool := decide (0 < x.n)

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:1062
def dNeg (x : QR) : Bool := decide (x.n < 0)

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:1064
def dInvOK (I : QI) : Bool := dPos I.lo || dNeg I.hi

-- Kepler/Text/TaylorSecond/Wt0W/Wt0JetKit.lean:1089
def dSqrtOK (I V : QI) : Bool :=
  dPos I.lo && I.lo.le I.hi && dPos V.lo && V.lo.le V.hi
    && (QR.le dZero V.hi) && (QR.le (V.lo.mul V.lo) I.lo)
    && (QR.le I.hi (V.hi.mul V.hi))

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:69
def dThird : QR := ⟨1, 2⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:71
def dFifth : QR := ⟨1, 4⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:73
def dSeventh : QR := ⟨1, 6⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:75
def dNinth : QR := ⟨1, 8⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:535
def dEleventh : QR := ⟨1, 10⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:83
def dThree : QR := ⟨3, 0⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:406
def dGM (Plo Phi : QI) : QI := ⟨Phi.lo, Plo.hi⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:415
def dGMDD (Dl Dh : QI) : QI := ⟨Dh.lo, Dl.hi⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:544
def dP9 (t : QR) : QI :=
  let t2 := t.mul t
  let t3 := t2.mul t
  let t4 := t3.mul t
  let t5 := t4.mul t
  let s4 := QR.add (QR.sub (QR.add (QR.sub dOne (t.mul dThird)) (t2.mul dFifth))
    (t3.mul dSeventh)) (t4.mul dNinth)
  ⟨QR.sub s4 (t5.mul dEleventh), s4⟩

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:580
def dGE (T : QR) (P : QI) : QI :=
  QI.sub (QI.const (dOne.add T).inv) P

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:599
def dDP (T : QR) (P : QI) : QI :=
  let c : QR := dThree.mul (QR.inv (QR.mul (dTwo.mul dTwo) (T.mul T)))
  let e : QI := dGE T P
  let k : QR := QR.inv (QR.mul (dTwo.mul T) (QR.mul (dOne.add T) (dOne.add T)))
  QI.sub (QI.neg (QI.mul (QI.const c) e)) (QI.const k)

-- Kepler/Text/TaylorSecond/Wt0W/Wt0MatanData.lean:630
def dGMD (TI VI : QI) : QI :=
  QI.mul (QI.sub (QI.inv (QI.add (QI.const dOne) TI)) VI)
    (QI.inv (QI.scale dTwo TI))


-- Kepler/Text/TaylorSecond/NLI6/T11Pilot/Common.lean:55
def piV : QI :=
  ⟨⟨(157079632679489661923 : Int), 49999999999999999999⟩,
   ⟨(314159265358979323847 : Int), 99999999999999999999⟩⟩

-- Kepler/Text/TaylorSecond/NLI6/T11Pilot/Common.lean:69
def sol0V : QI :=
  ⟨⟨(551285596 : Int), 999999999⟩, ⟨(551285600 : Int), 999999999⟩⟩


-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:51
def dZeroJet (n : Nat) : Jet n :=
  ⟨roundQI dZeroI, fun _ => roundQI dZeroI, fun _ _ => roundQI dZeroI⟩


-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:61
def dSum2 {n : Nat} (w : Fin n → QR) (X : Jet n) : QR :=
  (List.finRange n).foldl (fun acc i => QR.add acc (QR.mul (w i) (X.g i).iabs)) dZero

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:68
def dErr {n : Nat} (w : Fin n → QR) (X : Jet n) : QR :=
  (List.finRange n).foldl (fun acc i =>
    QR.add acc (QR.mul (w i)
      ((List.finRange n).foldl
        (fun racc j => QR.add racc (QR.mul (w j) ((X.eL i j).iabs))) dZero))) dZero

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:75
def dInfl {n : Nat} (w : Fin n → QR) (X : Jet n) : QR :=
  QR.add (dSum2 w X) (QR.mul dHalf (dErr w X))

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:79
def dVB {n : Nat} (w : Fin n → QR) (X : Jet n) : QI :=
  ⟨QR.sub X.v.lo (dInfl w X), QR.add X.v.hi (dInfl w X)⟩

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:83
def dPB {n : Nat} (w : Fin n → QR) (X : Jet n) (i : Fin n) : QI :=
  let s : QR := (List.finRange n).foldl
    (fun acc k => QR.add acc (QR.mul (w k) ((X.eL i k).iabs))) dZero
  ⟨QR.sub (X.g i).lo s, QR.add (X.g i).hi s⟩

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:98
def dRat {n : Nat} (q : QR) : Jet n where
  v := roundQI (QI.const q)
  g := fun _ => roundQI dZeroI
  e := fun _ _ => roundQI dZeroI

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:104
def dCst {n : Nat} (V : QI) : Jet n where
  v := roundQI V
  g := fun _ => roundQI dZeroI
  e := fun _ _ => roundQI dZeroI

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:111
def dCoordK {n : Nat} (cq : QR) (gi : Fin n → QI) : Jet n where
  v := roundQI (QI.const cq)
  g := fun k => roundQI (gi k)
  e := fun _ _ => roundQI dZeroI

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:117
def dAdd {n : Nat} (A B : Jet n) : Jet n where
  v := roundQI (A.v.add B.v)
  g := fun i => roundQI ((A.g i).add (B.g i))
  e := fun i j => roundQI ((A.e i j).add (B.e i j))

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:123
def dSub {n : Nat} (A B : Jet n) : Jet n where
  v := roundQI (A.v.sub B.v)
  g := fun i => roundQI ((A.g i).sub (B.g i))
  e := fun i j => roundQI ((A.e i j).sub (B.e i j))


-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:131
def dMul {n : Nat} (w : Fin n → QR) (A B : Jet n) : Jet n :=
  let VA := dVB w A
  let VB := dVB w B
  let PA : Fin n → QI := fun i => dPB w A i
  let PB : Fin n → QI := fun i => dPB w B i
  { v := roundQI (A.v.mul B.v)
    g := fun i => roundQI ((A.v.mul (B.g i)).add (B.v.mul (A.g i)))
    e := fun i j => roundQI
      (((VA.mul (B.e i j)).add ((PB i).mul (PA j))).add
        (((VB.mul (A.e i j)).add ((PA i).mul (PB j))))) }

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:143
def dInv {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let VB := dVB w A
  let PA : Fin n → QI := fun i => dPB w A i
  let UBf := invFirst VB
  let UBs := invSecond VB
  { v := roundQI A.v.inv
    g := fun i => roundQI ((invFirst A.v).mul (A.g i))
    e := fun i j => roundQI
      (((UBs.mul (PA j)).mul (PA i)).add (UBf.mul (A.e i j))) }


-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:155
def dSqrt {n : Nat} (w : Fin n → QR) (V1 V2 : QI) (A : Jet n) : Jet n :=
  let VB := dVB w A
  let PA : Fin n → QI := fun i => dPB w A i
  let UBf := sqFirst V2
  let UBs := sqSecond V2 VB
  { v := roundQI V1
    g := fun i => roundQI ((sqFirst V1).mul (A.g i))
    e := fun i j => roundQI
      (((UBs.mul (PA j)).mul (PA i)).add (UBf.mul (A.e i j))) }

-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:168
def dMatan {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let Plo := dP9 A.v.lo
  let Phi := dP9 A.v.hi
  let V := dGM Plo Phi
  let UF := dGMD A.v V
  let VB := dVB w A
  let PBl := dP9 VB.lo
  let PBh := dP9 VB.hi
  let UFB := dGMD VB (dGM PBl PBh)
  let USB := dGMDD (dDP VB.lo PBl) (dDP VB.hi PBh)
  let PA : Fin n → QI := fun i => dPB w A i
  { v := roundQI V
    g := fun i => roundQI (QI.mul UF (A.g i))
    e := fun i j => roundQI
      (((USB.mul (PA j)).mul (PA i)).add (UFB.mul (A.e i j))) }


-- Kepler/Text/TaylorSecond/NLI6/Jet6.lean:191
def dMatanOK {n : Nat} (w : Fin n → QR) (A : Jet n) : Bool :=
  dZero.lt A.v.lo && A.v.lo.le A.v.hi && dZero.lt (dVB w A).lo &&
    (dVB w A).lo.le (dVB w A).hi

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:199
def qrThird : QR := ⟨1, 2⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:201
def qrFifth : QR := ⟨1, 4⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:203
def qrSeventh : QR := ⟨1, 6⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:205
def qrNinth : QR := ⟨1, 8⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:207
def qrEleventh : QR := ⟨1, 10⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:209
def qrThirteenth : QR := ⟨1, 12⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:211
def qrFifteenth : QR := ⟨1, 14⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:213
def qrSeventeenth : QR := ⟨1, 16⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:215
def qrNineteenth : QR := ⟨1, 18⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:218
def atanNLoQR (q : QR) : QR :=
  let u := QR.mul q q
  let u2 := QR.mul u u
  let u3 := QR.mul u2 u
  let u4 := QR.mul u2 u2
  let u5 := QR.mul u4 u
  let u6 := QR.mul u4 u2
  let u7 := QR.mul u6 u
  let u8 := QR.mul u4 u4
  let u9 := QR.mul u8 u
  let p := QR.sub dOne (QR.mul u qrThird)
  let p := QR.add p (QR.mul u2 qrFifth)
  let p := QR.sub p (QR.mul u3 qrSeventh)
  let p := QR.add p (QR.mul u4 qrNinth)
  let p := QR.sub p (QR.mul u5 qrEleventh)
  let p := QR.add p (QR.mul u6 qrThirteenth)
  let p := QR.sub p (QR.mul u7 qrFifteenth)
  let p := QR.add p (QR.mul u8 qrSeventeenth)
  let p := QR.sub p (QR.mul u9 qrNineteenth)
  QR.mul q p

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:240
def atanNHiQR (q : QR) : QR :=
  let u := QR.mul q q
  let u2 := QR.mul u u
  let u3 := QR.mul u2 u
  let u4 := QR.mul u2 u2
  let u5 := QR.mul u4 u
  let u6 := QR.mul u4 u2
  let u7 := QR.mul u6 u
  let u8 := QR.mul u4 u4
  let p := QR.sub dOne (QR.mul u qrThird)
  let p := QR.add p (QR.mul u2 qrFifth)
  let p := QR.sub p (QR.mul u3 qrSeventh)
  let p := QR.add p (QR.mul u4 qrNinth)
  let p := QR.sub p (QR.mul u5 qrEleventh)
  let p := QR.add p (QR.mul u6 qrThirteenth)
  let p := QR.sub p (QR.mul u7 qrFifteenth)
  let p := QR.add p (QR.mul u8 qrSeventeenth)
  QR.mul q p

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:285
def atanValue (I : QI) : QI :=
  if I.lo.le dZero = true
  then ⟨QR.neg (atanNHiQR (QR.neg I.lo)), QR.neg (atanNLoQR (QR.neg I.hi))⟩
  else ⟨atanNLoQR I.lo, atanNHiQR I.hi⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:291
def atanR (V : QI) : QR :=
  QR.max (QR.max V.lo (QR.neg V.lo)) (QR.max V.hi (QR.neg V.hi))

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:295
def atanSqMax (V : QI) : QR := QR.mul (atanR V) (atanR V)

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:298
def atanSqMin (V : QI) : QR :=
  if (V.lo.le dZero && QR.le dZero V.hi) = true then dZero
  else QR.min (QR.mul V.lo V.lo) (QR.mul V.hi V.hi)

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:333
def atanFirstRaw (V : QI) : QI :=
  ⟨(QR.add dOne (atanSqMax V)).inv, (QR.add dOne (atanSqMin V)).inv⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:337
def atanSecondRaw (V : QI) : QI :=
  let R := atanR V
  let b := QR.mul (QR.mul dTwo R)
    ((QR.mul (QR.add dOne (QR.mul R R)) (QR.add dOne (atanSqMin V))).inv)
  ⟨QR.neg b, b⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:344
def atanFirst (V : QI) : QI := roundQI (atanFirstRaw V)

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:347
def atanSecond (V : QI) : QI := roundQI (atanSecondRaw V)

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:368
def dAtanFOK (V : QI) : Bool :=
  V.lo.le V.hi && (atanR V).le dOne

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:372
def dAtanVOK {n : Nat} (X : Jet n) : Bool :=
  (dPos X.v.lo || dNeg X.v.hi) && (atanR X.v).le dOne

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:377
def dAtanOK {n : Nat} (w : Fin n → QR) (A : Jet n) : Bool :=
  dAtanVOK A && dAtanFOK (dVB w A)

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:926
def dCap : QR := ⟨13, 19⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:931
def qHalfPiLoR : QR := ⟨314159265358979323846, 2 * 10 ^ 20 - 1⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:934
def qHalfPiHiR : QR := ⟨314159265358979323847, 2 * 10 ^ 20 - 1⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:1037
def atanPtLoQR (q : QR) : QR :=
  if dOne.le q = true then QR.sub qHalfPiLoR (atanNHiQR (QR.inv q))
  else if dZero.le q = true then atanNLoQR q
  else if (QR.neg dOne).le q = true then atanNHiQR q
  else QR.sub (atanNLoQR (QR.inv (QR.neg q))) qHalfPiHiR


-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:1045
def atanPtHiQR (q : QR) : QR :=
  if dOne.le q = true then QR.sub qHalfPiHiR (atanNLoQR (QR.inv q))
  else if dZero.le q = true then atanNHiQR q
  else if (QR.neg dOne).le q = true then atanNLoQR q
  else QR.sub (atanNHiQR (QR.inv (QR.neg q))) qHalfPiLoR

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:1194
def atanValueWide (I : QI) : QI := ⟨atanPtLoQR I.lo, atanPtHiQR I.hi⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:1316
def atanWideBQR (V : QI) : QR :=
  if (atanR V).le dOne = true
  then QR.min (QR.mul (QR.mul dTwo (atanR V))
      (QR.inv (QR.mul (QR.add dOne (QR.mul (atanR V) (atanR V)))
        (QR.add dOne (atanSqMin V))))) dCap
  else QR.min (QR.inv (QR.add dOne (atanSqMin V))) dCap

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:1341
def atanSecondWideRaw (V : QI) : QI := ⟨QR.neg (atanWideBQR V), atanWideBQR V⟩

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:1344
def atanSecondWide (V : QI) : QI := roundQI (atanSecondWideRaw V)

-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:837
def dAtan {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let PA : Fin n → QI := fun i => dPB w A i
  let V2 := dVB w A
  let UF := atanFirst V2
  let US := atanSecond V2
  { v := roundQI (atanValue A.v)
    g := fun i => roundQI ((atanFirst A.v).mul (A.g i))
    e := fun i j => roundQI (((US.mul (PA j)).mul (PA i)).add (UF.mul (A.e i j))) }


-- Kepler/Text/TaylorSecond/NLI6/AtanN.lean:1486
def dAtanWide {n : Nat} (w : Fin n → QR) (A : Jet n) : Jet n :=
  let PA : Fin n → QI := fun i => dPB w A i
  let V2 := dVB w A
  let UF := atanFirst V2
  let US := atanSecondWide V2
  { v := roundQI (atanValueWide A.v)
    g := fun i => roundQI ((atanFirst A.v).mul (A.g i))
    e := fun i j => roundQI (((US.mul (PA j)).mul (PA i)).add (UF.mul (A.e i j))) }


-- Kepler/Text/TaylorSecond/NLI6/Sound.lean:64
structure NLICert (n : Nat) where
  lo : Fin n → QR
  hi : Fin n → QR
  cq : Fin n → QR
  wq : Fin n → QR
  nodes : List (NNode n)

-- Kepler/Text/TaylorSecond/NLI6/Sound.lean:138
noncomputable def evalStep {n : Nat} (cert : NLICert n) (prev : List (Jet n))
    (nd : NNode n) : Option (Jet n) :=
  match nd.op with
  | 0 => some (dRat nd.p0)
  | 1 =>
    if h : nd.a < n then
      some (dCoordK (cert.cq ⟨nd.a, h⟩)
        (fun m => if m.val = nd.a then QI.const dOne else dZeroI))
    else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (dAdd A B)
         | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (dSub A B)
         | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some A, some B => some (dMul cert.wq A B)
         | _, _ => none
  | 5 => match idxGetG prev nd.a with
         | some A =>
           if _han : dInvOK A.v && dInvOK (dVB cert.wq A)
           then some (dInv cert.wq A) else none
         | none => none
  | 6 => match idxGetG prev nd.a with
         | some A =>
           if _han : dSqrtOK A.v ⟨nd.p0, nd.p1⟩
              && dSqrtOK (dVB cert.wq A) ⟨nd.p2, nd.p3⟩
           then some (dSqrt cert.wq ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A) else none
         | none => none
  | 7 => some nd.lit
  | 8 => match idxGetG prev nd.a with
         | some A =>
           if _hOK : dMatanOK cert.wq A = true then some (dMatan cert.wq A) else none
         | none => none
  | 9 => match idxGetG prev nd.a with
         | some A => if nd.b = 1 then
             (if _hOK : dMatanOK cert.wq A = true then some (dMatan cert.wq A) else none)
           else none
         | none => none
  | 10 => match idxGetG prev nd.a with
          | some A =>
            if _hOK : dAtanOK cert.wq A = true then some (dAtan cert.wq A) else none
          | none => none
  -- 11: wide atan (range-reduced reciprocal branch; unconditional, see
  -- `AtanN.dAtanWide` / `AtanN.atanValueWide_mem`)
  | 11 => match idxGetG prev nd.a with
          | some A => some (dAtanWide cert.wq A)
          | none => none
  | _ => none




-- Kepler/Text/TaylorCert/PackedArith.lean:49
def pS : Nat := 2 ^ 96

-- Kepler/Text/TaylorCert/PackedArith.lean:52
def pD : Nat := pS - 1

-- Kepler/Text/TaylorCert/PackedArith.lean:80
structure PInt where
  n : Int
  deriving DecidableEq, Repr

-- Kepler/Text/TaylorCert/PackedArith.lean:85
structure PQI where
  lo : PInt
  hi : PInt
  deriving DecidableEq, Repr

-- Kepler/Text/TaylorCert/PackedArith.lean:117
namespace PInt
def add (a b : PInt) : PInt := ⟨a.n + b.n⟩
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:119
namespace PInt
def neg (a : PInt) : PInt := ⟨-a.n⟩
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:121
namespace PInt
def sub (a b : PInt) : PInt := ⟨a.n - b.n⟩
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:123
namespace PInt
def le (a b : PInt) : Bool := decide (a.n ≤ b.n)
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:125
namespace PInt
def lt (a b : PInt) : Bool := decide (a.n < b.n)
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:127
namespace PInt
def max (a b : PInt) : PInt := if a.le b then b else a
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:129
namespace PInt
def min (a b : PInt) : PInt := if a.le b then a else b
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:132
namespace PInt
def pos (a : PInt) : Bool := decide (0 < a.n)
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:135
namespace PInt
def negb (a : PInt) : Bool := decide (a.n < 0)
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:96
namespace PInt
def toQR (x : PInt) : QR := ⟨x.n, pD⟩
end PInt

-- Kepler/Text/TaylorCert/PackedArith.lean:205
namespace PQI
def toQI (I : PQI) : QI := ⟨I.lo.toQR, I.hi.toQR⟩
end PQI

-- Kepler/Text/TaylorCert/PackedArith.lean:213
namespace PQI
def pack (I : QI) : PQI :=
  ⟨⟨Int.ediv (I.lo.n * (pS : Int)) ((I.lo.d : Int) + 1)⟩,
   ⟨-Int.ediv (-(I.hi.n * (pS : Int))) ((I.hi.d : Int) + 1)⟩⟩
end PQI

-- Kepler/Text/TaylorCert/PackedArith.lean:222
def pFloor (n : Int) : Int := Int.ediv n (pS : Int)

-- Kepler/Text/TaylorCert/PackedArith.lean:225
def pCeil (n : Int) : Int := -Int.ediv (-n) (pS : Int)

-- Kepler/Text/TaylorCert/PackedJet.lean:44
structure PJet (n : Nat) where
  v : PQI
  g : Fin n → PQI
  e : Fin n → Fin n → PQI

-- Kepler/Text/TaylorCert/PackedJet.lean:52
namespace PJet
def toJet {n : Nat} (X : PJet n) : Jet n :=
  ⟨X.v.toQI, fun i => (X.g i).toQI, fun i j => (X.e i j).toQI⟩
end PJet

-- Kepler/Text/TaylorCert/PackedJet.lean:56
namespace PJet
def eL {n : Nat} (X : PJet n) (i j : Fin n) : PQI :=
  if _ : j ≤ i then X.e i j else X.e j i
end PJet

-- Kepler/Text/TaylorCert/PackedJet.lean:185
def packQI (I : QI) : PQI := PQI.pack I

-- Kepler/Text/TaylorCert/PackedJet.lean:233
def packJet {n : Nat} (X : Jet n) : PJet n :=
  ⟨packQI X.v, fun i => packQI (X.g i), fun i j => packQI (X.e i j)⟩

-- Kepler/Text/TaylorCert/PackedOps.lean:38
def pS2 : Int := (pS : Int) * (pS : Int)

-- Kepler/Text/TaylorCert/PackedOps.lean:48
def cdiv2 (n : Int) : Int := -Int.ediv (-n) 2

-- Kepler/Text/TaylorCert/PackedOps.lean:67
namespace PInt
def mulUp (a b : PInt) : PInt := ⟨pCeil (a.n * b.n)⟩
end PInt

-- Kepler/Text/TaylorCert/PackedOps.lean:70
namespace PInt
def halfUp (a : PInt) : PInt := ⟨cdiv2 a.n⟩
end PInt

-- Kepler/Text/TaylorCert/PackedOps.lean:73
namespace PInt
def iabsUp (I : PQI) : PInt := if I.hi.n ≤ -I.lo.n then ⟨-I.lo.n⟩ else ⟨I.hi.n⟩
end PInt

-- Kepler/Text/TaylorCert/PackedOps.lean:226
namespace PQI
def add (I J : PQI) : PQI := ⟨I.lo.add J.lo, I.hi.add J.hi⟩
end PQI

-- Kepler/Text/TaylorCert/PackedOps.lean:229
namespace PQI
def neg (I : PQI) : PQI := ⟨I.hi.neg, I.lo.neg⟩
end PQI

-- Kepler/Text/TaylorCert/PackedOps.lean:232
namespace PQI
def sub (I J : PQI) : PQI := I.add J.neg
end PQI

-- Kepler/Text/TaylorCert/PackedOps.lean:303
namespace PQI
def mul (I J : PQI) : PQI :=
  let m := min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  let M := max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  ⟨⟨pFloor m⟩, ⟨pCeil M⟩⟩
end PQI

-- Kepler/Text/TaylorCert/PackedExt.lean:153
def pInv (I : PQI) : PQI := packQI I.toQI.inv

-- Kepler/Text/TaylorCert/PackedExt.lean:174
def pTwo : PQI := packQI (QI.const dTwo)

-- Kepler/Text/TaylorCert/PackedExt.lean:179
def pInvFirst (I : PQI) : PQI := ((pInv I).mul (pInv I)).neg

-- Kepler/Text/TaylorCert/PackedExt.lean:182
def pInvSecond (I : PQI) : PQI := pTwo.mul (((pInv I).mul (pInv I)).mul (pInv I))

-- Kepler/Text/TaylorCert/PackedExt.lean:242
def pScaleTwoOK (V : QI) : Bool := dInvOK (packQI (QI.scale dTwo V)).toQI

-- Kepler/Text/TaylorCert/PackedExt.lean:245
def pSqFactor (V : QI) : PQI := pInv (packQI (QI.scale dTwo V))

-- Kepler/Text/TaylorCert/PackedExt.lean:258
def pSqFactorP (W : PQI) : PQI := pInv (packQI (QI.scale dTwo W.toQI))

-- Kepler/Text/TaylorCert/PackedExt.lean:264
def pScaleTwoPOK (W : PQI) : Bool := dInvOK (packQI (QI.scale dTwo W.toQI)).toQI

-- Kepler/Text/TaylorCert/PackedExt.lean:277
def pSqSecond (V : QI) (W : PQI) : PQI := ((pSqFactor V).mul (pSqFactorP W)).neg

-- Kepler/Text/TaylorCert/PackedExt.lean:579
def pPM1 : PQI := ⟨⟨-(pS : Int)⟩, ⟨(pS : Int)⟩⟩

-- Kepler/Text/TaylorCert/PackedExt.lean:582
def pUnit : PQI := ⟨⟨0⟩, ⟨(pS : Int)⟩⟩

-- Kepler/Text/TaylorCert/PackedJet.lean:85
namespace PQI
def pCovers (out X : PQI) : Bool := out.lo.le X.lo && X.hi.le out.hi
end PQI

-- Kepler/Text/TaylorCert/PackedJet.lean:164
def pjWfB {n : Nat} (X : PJet n) : Bool :=
  (X.v.lo.le X.v.hi) && (List.finRange n).all (fun i => (X.g i).lo.le (X.g i).hi)
    && (List.finRange n).all (fun i =>
         (List.finRange n).all (fun j => (X.e i j).lo.le (X.e i j).hi))

-- Kepler/Text/TaylorCert/PackedJet.lean:249
def pSum2 {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (List.finRange n).foldl (fun acc i => acc.add ((w i).mulUp (PInt.iabsUp (X.g i)))) ⟨0⟩

-- Kepler/Text/TaylorCert/PackedJet.lean:253
def pErr {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (List.finRange n).foldl (fun acc i =>
    acc.add ((w i).mulUp ((List.finRange n).foldl
      (fun racc j => racc.add ((w j).mulUp (PInt.iabsUp (X.eL i j)))) ⟨0⟩))) ⟨0⟩

-- Kepler/Text/TaylorCert/PackedJet.lean:259
def pInfl {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (pSum2 w X).add ((pErr w X).halfUp)

-- Kepler/Text/TaylorCert/PackedJet.lean:263
def pVB {n : Nat} (w : Fin n → PInt) (X : PJet n) : PQI :=
  ⟨X.v.lo.sub (pInfl w X), X.v.hi.add (pInfl w X)⟩

-- Kepler/Text/TaylorCert/PackedJet.lean:267
def pPB {n : Nat} (w : Fin n → PInt) (X : PJet n) (i : Fin n) : PQI :=
  let s : PInt := (List.finRange n).foldl
    (fun acc k => acc.add ((w k).mulUp (PInt.iabsUp (X.eL i k)))) ⟨0⟩
  ⟨(X.g i).lo.sub s, (X.g i).hi.add s⟩

-- Kepler/Text/TaylorCert/PackedJetX.lean:52
def pInvJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := pInv A.v
    g := fun i => (pInvFirst A.v).mul (A.g i)
    e := fun i j => (((pInvSecond VB).mul (PA j)).mul (PA i)).add
      ((pInvFirst VB).mul (A.e i j)) }

-- Kepler/Text/TaylorCert/PackedJetX.lean:119
def pSqrtJet {n : Nat} (w : Fin n → PInt) (V1 V2 : QI) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := packQI V1
    g := fun i => (pSqFactor V1).mul (A.g i)
    e := fun i j => (((pSqSecond V2 VB).mul (PA j)).mul (PA i)).add
      ((pSqFactor V2).mul (A.e i j)) }

-- Kepler/Text/TaylorCert/PackedJetX.lean:182
def pAtanJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := pPM1
    g := fun i => pUnit.mul (A.g i)
    e := fun i j => ((pPM1.mul (PA j)).mul (PA i)).add (pUnit.mul (A.e i j)) }

-- Kepler/Text/TaylorCert/PackedRule.lean:37
def pAddJet {n : Nat} (A B : PJet n) : PJet n :=
  ⟨A.v.add B.v, fun i => (A.g i).add (B.g i), fun i j => (A.e i j).add (B.e i j)⟩

-- Kepler/Text/TaylorCert/PackedRule.lean:41
def pSubJet {n : Nat} (A B : PJet n) : PJet n :=
  ⟨A.v.sub B.v, fun i => (A.g i).sub (B.g i), fun i j => (A.e i j).sub (B.e i j)⟩

-- Kepler/Text/TaylorCert/PackedRule.lean:46
def pMulJet {n : Nat} (w : Fin n → PInt) (A B : PJet n) : PJet n :=
  let VA := pVB w A
  let VB := pVB w B
  let PA : Fin n → PQI := fun i => pPB w A i
  let PB : Fin n → PQI := fun i => pPB w B i
  { v := A.v.mul B.v
    g := fun i => (A.v.mul (B.g i)).add (B.v.mul (A.g i))
    e := fun i j => (((VA.mul (B.e i j)).add ((PB i).mul (PA j))).add
      (((VB.mul (A.e i j)).add ((PA i).mul (PB j))))) }


-- Kepler/Text/TaylorCert/PackedRule.lean:62
noncomputable def pRuleWith {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  match nd.op with
  | 0 => some (packJet (dRat (n := n) nd.p0))
  | 1 =>
    if h : nd.a < n then
      some (packJet (dCoordK (n := n) (cert.cq ⟨nd.a, h⟩)
        (fun m => if m.val = nd.a then QI.const dOne else dZeroI)))
    else none
  | 2 => match idxGetG pre nd.a, idxGetG pre nd.b with
         | some A, some B => some (pAddJet A B)
         | _, _ => none
  | 3 => match idxGetG pre nd.a, idxGetG pre nd.b with
         | some A, some B => some (pSubJet A B)
         | _, _ => none
  | 4 => match idxGetG pre nd.a, idxGetG pre nd.b with
         | some A, some B => some (pMulJet wp A B)
         | _, _ => none
  | 7 => lit7 nd
  | _ => packJet <$> evalStep cert (pre.map PJet.toJet) nd

-- Kepler/Text/TaylorCert/PackedRule.lean:107
def pWfNeed {n : Nat} (nd : NNode n) : Bool :=
  match nd.op with
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => false
  | 7 => false
  | 10 => false
  | _ => true

-- Kepler/Text/TaylorCert/PackedRuleX.lean:50
noncomputable def pRuleXWith {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  match nd.op with
  | 5 => match idxGetG pre nd.a with
         | some A =>
           if _han : dInvOK A.toJet.v && dInvOK (pVB wp A).toQI
           then some (pInvJet wp A) else none
         | none => none
  | 6 => match idxGetG pre nd.a with
          | some A =>
            if _h1 : dSqrtOK A.toJet.v ⟨nd.p0, nd.p1⟩
                 && dSqrtOK (pVB wp A).toQI ⟨nd.p2, nd.p3⟩
            then
              if _h2 : pScaleTwoOK ⟨nd.p0, nd.p1⟩
                   && pScaleTwoOK ⟨nd.p2, nd.p3⟩
                   && pScaleTwoPOK (pVB wp A)
              then some (pSqrtJet wp ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A) else none
            else none
          | none => none
  | 10 => match idxGetG pre nd.a with
          | some A =>
            if _hOK : dAtanVOK A.toJet && (atanR (pVB wp A).toQI).le dOne
            then some (pAtanJet wp A) else none
          | none => none
  | _ => pRuleWith lit7 wp cert pre nd

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:66
def atanCoefQI (k : Nat) : QI := QI.const ⟨(1 : Int), 2 * k⟩

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:69
def atanPolyQI (k : Nat) : Nat → QI → QI
  | 0, _ => QI.const dZero
  | (m + 1), U => (atanCoefQI k).add ((U.neg).mul (atanPolyQI (k + 1) m U))

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:74
def atanCoefP (k : Nat) : PQI := packQI (atanCoefQI k)

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:77
def atanPolyP (k : Nat) : Nat → PQI → PQI
  | 0, _ => ⟨⟨0⟩, ⟨0⟩⟩
  | (m + 1), U => (atanCoefP k).add ((U.neg).mul (atanPolyP (k + 1) m U))

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:184
def pOne : PInt := ⟨(pS : Int)⟩

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:187
def pNegOne : PInt := ⟨-(pS : Int)⟩

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:279
def pAtanLoPoly (s : PInt) : PInt :=
  let S : PQI := ⟨s, s⟩
  (S.mul (atanPolyP 0 10 (S.mul S))).lo

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:284
def pAtanHiPoly (s : PInt) : PInt :=
  let S : PQI := ⟨s, s⟩
  (S.mul (atanPolyP 0 9 (S.mul S))).hi

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:377
def pZero : PInt := ⟨(0 : Int)⟩

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:386
def pAtanValOK (V : PQI) : Bool := PInt.lt pNegOne V.lo && PInt.lt V.hi pOne

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:435
def pAtanValueP (V : PQI) : PQI :=
  if PInt.le pZero V.lo then ⟨pAtanLoPoly V.lo, pAtanHiPoly V.hi⟩
  else if PInt.le pZero V.hi then ⟨(pAtanHiPoly V.lo.neg).neg, pAtanHiPoly V.hi⟩
  else ⟨(pAtanHiPoly V.lo.neg).neg, (pAtanLoPoly V.hi.neg).neg⟩

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:644
def pCap2 : PInt := (packQI (QI.const dCap)).hi

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:651
def pCapSym : PQI := ⟨pCap2.neg, pCap2⟩

-- Kepler/Text/TaylorCert/PackedAtanNative.lean:705
def pAtanNativeJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  let UFv : PQI := packQI (atanFirstRaw A.v.toQI)
  let UFb : PQI := packQI (atanFirstRaw VB.toQI)
  { v := pAtanValueP A.v
    g := fun i => UFv.mul (A.g i)
    e := fun i j => (((pCapSym.mul (PA j)).mul (PA i)).add (UFb.mul (A.e i j))) }

-- Kepler/Text/TaylorCert/PackedAtanTightNative.lean:69
def pMulLo (a b : PInt) : PInt := ⟨pFloor (a.n * b.n)⟩

-- Kepler/Text/TaylorCert/PackedAtanTightNative.lean:104
def pQuotUp (a b : PInt) : PInt := ⟨-Int.ediv (-(a.n * (pS : Int))) b.n⟩

-- Kepler/Text/TaylorCert/PackedAtanTightNative.lean:129
def pR (V : PQI) : PInt := (V.lo.max V.lo.neg).max (V.hi.max V.hi.neg)

-- Kepler/Text/TaylorCert/PackedAtanTightNative.lean:151
def pSqMinLo (V : PQI) : PInt :=
  if V.lo.le pZero && pZero.le V.hi then pZero
  else if pZero.le V.lo then pMulLo V.lo V.lo
  else pMulLo V.hi V.hi

-- Kepler/Text/TaylorCert/PackedAtanTightNative.lean:232
def pWideB (R r2 : PInt) : PInt :=
  if R.le pOne then
    PInt.min (pQuotUp (R.add R) (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2))) pCap2
  else
    PInt.min (pQuotUp pOne (pOne.add r2)) pCap2


-- Kepler/Text/TaylorCert/PackedAtanTightNative.lean:450
def pCapTight (V : PQI) : PQI :=
  let B := pWideB (pR V) (pSqMinLo V)
  ⟨B.neg, B⟩

-- Kepler/Text/TaylorCert/PackedAtanTightNative.lean:478
def pAtanNativeJetT {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  let UFv : PQI := packQI (atanFirstRaw A.v.toQI)
  let UFb : PQI := packQI (atanFirstRaw VB.toQI)
  let CT : PQI := pCapTight VB
  { v := pAtanValueP A.v
    g := fun i => UFv.mul (A.g i)
    e := fun i j => (((CT.mul (PA j)).mul (PA i)).add (UFb.mul (A.e i j))) }

-- Kepler/Text/TaylorCert/PackedFusePack.lean:52
def pSlackOk {n : Nat} (wp : Fin n → PInt) (X : PJet n) : Bool :=
  (pInfl wp X).lt X.v.lo

-- Kepler/Text/TaylorCert/PackedFuseTight.lean:54
noncomputable def pRuleXNT {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  if nd.op = 11 then
    match idxGetG pre nd.a with
    | some A => if pAtanValOK A.v then some (pAtanNativeJetT wp A) else none
    | none => none
  else pRuleXWith lit7 wp cert pre nd

-- Kepler/Text/TaylorCert/PackedFuseTight.lean:343
def pWfNeedT {n : Nat} (nd : NNode n) : Bool :=
  if nd.op = 11 then false else pWfNeed nd

-- Kepler/Text/TaylorCert/PackedFuseTight.lean:411
noncomputable def pFuseNodesTS {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleXNT lit7 wp cert pre nd with
        | some R =>
          if pWfNeedT nd then
            (if pjWfB R then pFuseNodesTS lit7 wp cert rest (R :: pre) else none)
          else pFuseNodesTS lit7 wp cert rest (R :: pre)
        | none => none
      else none

-- Kepler/Text/TaylorCert/PackedFuseTight.lean:426
noncomputable def pCheckFuseTPS {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodesTS lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

-- relocated from Kepler.Text.TaylorCert.QitnpeaTerm (QitnpeaTermKit.lean)
-- Kepler/Text/TaylorCert/QitnpeaTermKit.lean:34
def packQRup (q : QR) : PInt := (PQI.pack (QI.const q)).hi

-- Kepler/Text/TaylorCert/QitnpeaTermKit.lean:48
noncomputable def lit7P (nd : NNode 6) : Option (PJet 6) :=
  if nd.a = 0 then some (packJet (dCst (n := 6) (piV : QI)))
  else if nd.a = 2 then some (packJet (dCst (n := 6) (sol0V : QI)))
  else none



end OxI
