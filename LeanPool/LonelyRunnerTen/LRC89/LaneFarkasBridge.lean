/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Soundness
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.FlagNumerics
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.Level1Bridge
public import LeanPool.LonelyRunnerTen.LRC89.LaneFarkasVM
public import LeanPool.LonelyRunnerTen.LRC89.Tight89

/-!
# Soundness Bridge for `LaneFarkasVM.verifyPrimeGate` (`LaneFarkasBridge.lean`)

Proves `prime_dvd_of_verifyPrimeGate` (`0 sorry`, `0 axiom`, `0 native_decide`):
whenever `LaneFarkasVM.verifyPrimeGate ... = true` holds for a prime `q` (`K + 1 < q`,
`3 ≤ K`), `HypH K`, and tight-orbit refutation `(∀ v, IsCounterexample v → IsPrimitive v →
IsTightLift K q (fun i => (v i : ℤ)) → False)`, every primitive counterexample `v : Fin K → ℕ`
satisfies `q ∣ ∏ i, v i`.

Also provides `prime_dvd_P8_of_gate` and `prime_dvd_P9_of_gate` specializing the tight-orbit
callback to `tight_contra_P8` and `tight_contra_P9`.
-/

@[expose] public section

namespace LonelyRunner


/-! ## §0  Reference Specification VM (`SpecVM`) and Equivalence to Primitive-`Nat` `LaneFarkasVM`
-/

namespace SpecVM

/-- The executable search frame used by the specification checker. -/
abbrev Frame := LaneFarkasVM.Frame
/-- The executable dyadic frame used by the specification checker. -/
abbrev DFrame := LaneFarkasVM.DFrame

/-- Evaluates a natural number before passing it to its continuation. -/
@[inline] def letNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

/-- Evaluates the entries of a list before passing it to its continuation. -/
def letList {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: xs, k =>
    letNat x (fun vx => letList xs (fun vxs => k (vx :: vxs)))

/-- Gives the least natural representative of a residue up to sign. -/
def foldedMod (q a : Nat) : Nat :=
  let r := a % q
  if r ≤ q - r then r else q - r

/-- Computes modular powers by repeated squaring. -/
def powMod (base exp q : Nat) : Nat :=
  let rec /-- Accumulates modular powers while consuming the exponent bits. -/
    go (fuel b e acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if e == 0 then acc
      else go f ((b * b) % q) (e >>> 1) (if (e &&& 1) == 1 then (acc * b) % q else acc)
  go 16 (base % q) exp 1

/-- Recomputes the spread, coverage, and inverse tables for a prime gate. -/
def expectedTables (K q nt : Nat) : Nat × Nat × Nat :=
  let N := K + 1
  let rec /-- Packs the spread rows for the time indices into a single mask. -/
    loopT (t spAcc : Nat) : Nat :=
    match t with
    | 0 => spAcc
    | t' + 1 =>
      let curT := t' + 1
      let rec /-- Builds the spread row for a fixed time index. -/
        loopX (x rowSp : Nat) : Nat :=
        match x with
        | 0 => rowSp
        | x' + 1 =>
          let curX := x' + 1
          loopX x' (if N * foldedMod q (curT * curX) < q then rowSp ||| (1 <<< (8 * x')) else rowSp)
      loopT t' (spAcc ||| (loopX nt 0 <<< (8 * nt * t')))
  let rec /-- Packs the coverage and inverse rows for the residue classes. -/
    loopXI (x covAcc invAcc : Nat) : Nat × Nat :=
    match x with
    | 0 => (covAcc, invAcc)
    | x' + 1 =>
      let curX := x' + 1
      let rec /-- Builds the coverage row for a fixed residue class. -/
        loopTc (t cMask : Nat) : Nat :=
        match t with
        | 0 => cMask
        | t' + 1 =>
          let curT := t' + 1
          loopTc t' (if N * foldedMod q (curT * curX) < q then cMask ||| (1 <<< t') else cMask)
      let fInv := foldedMod q (powMod curX (q - 2) q)
      loopXI x' (covAcc ||| (loopTc nt 0 <<< (nt * x'))) (invAcc ||| (fInv <<< (16 * x')))
  match loopXI nt 0 0 with
  | (cT, iT) => (loopT nt 0, cT, iT)

export LaneFarkasVM (dBlockMask dRepMask dFastPat mkPatO mkSpread mkEven)

/-- Extracts the byte-spaced spread row for time `t` from the packed table. -/
@[inline] def getSp (spT nt rowMask t : Nat) : Nat :=
  (spT >>> (8 * nt * (t - 1))) &&& rowMask

/-- Extracts the mask of times covered by residue class `x`. -/
@[inline] def getCov (covT nt fullTime x : Nat) : Nat :=
  (covT >>> (nt * (x - 1))) &&& fullTime

/-- Extracts the folded inverse of residue class `x` from the packed table. -/
@[inline] def getInv (invT x : Nat) : Nat :=
  (invT >>> (16 * (x - 1))) &&& 65535

/-- Sums the positive parts of active lane gains above the threshold. -/
@[inline] def lagrangianExcess (gAcc active maskEven tau : Nat) : Nat :=
  let d := (gAcc &&& (127 * active)) + (128 - tau) * active
  let hb := (d >>> 7) &&& active
  let e := d &&& (hb * 127)
  let e1 := (e &&& maskEven) + ((e >>> 8) &&& maskEven)
  e1 % 65535

/-- Checks a weighted uncovered time and adds its spread row to the gains. -/
@[inline] def addPlane (nt uncov spT rowMask p g wTot : Nat) : Bool × Nat × Nat :=
  let w := (p >>> 9) &&& 15
  if w == 0 then (true, g, wTot)
  else
    let t := p &&& 511
    if 1 ≤ t && t ≤ nt && (((uncov >>> (t - 1)) &&& 1) == 1) then
      let wTot' := wTot + w
      if wTot' ≤ 63 then (true, g + w * getSp spT nt rowMask t, wTot')
      else (false, 0, 0)
    else (false, 0, 0)

/-- Validates and accumulates three packed weighted time constraints. -/
@[inline] def add3Planes (nt uncov spT rowMask p1 p2 p3 g wTot : Nat) : Bool × Nat × Nat :=
  match addPlane nt uncov spT rowMask p1 g wTot with
  | (false, _, _) => (false, 0, 0)
  | (true, g1, w1) =>
    match addPlane nt uncov spT rowMask p2 g1 w1 with
    | (false, _, _) => (false, 0, 0)
    | (true, g2, w2) => addPlane nt uncov spT rowMask p3 g2 w2

/-- Marks the active classes excluded by symmetry after choosing a class. -/
def symKillSpread (q nt x invT : Nat) (rootExcl : Nat) : Nat :=
  let rec /-- Accumulates symmetry exclusions from the packed root exclusions. -/
    go (fuel m acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if m == 0 then acc
      else
        let b := Nat.log2 m
        let z := foldedMod q (x * getInv invT (b + 1))
        go f (m ^^^ (1 <<< b)) (acc ||| (1 <<< (8 * (z - 1))))
  go nt rootExcl 0

/-- Maps the selected residue classes under multiplication by a unit. -/
def mapMaskByUnit (q K u sel : Nat) : Nat :=
  let rec /-- Accumulates the images of selected classes under the given unit. -/
    go (fuel m acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if m == 0 then acc
      else
        let b := Nat.log2 m
        let z := foldedMod q (u * (b + 1))
        go f (m ^^^ (1 <<< b)) (acc ||| (1 <<< (z - 1)))
  go (K + 2) sel 0

/-- Decodes selected bits as a list of one-indexed residue classes. -/
def bitsToClasses (sel : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | rem + 1, x =>
    let rest := bitsToClasses sel rem (x + 1)
    if ((sel >>> (x - 1)) &&& 1) == 1 then x :: rest else rest

/-- Intersects the time masks imposed by the coordinates of a dyadic lift. -/
def dKillMaskAux (K M2 N full2K T : Nat) : List Nat → List Nat → Nat → Nat
  | [], [], acc => acc
  | a :: ws, p :: ps, acc =>
    let b0 := (K + 1) * foldedMod M2 (T * a) < M2
    let b1 := (K + 1) * foldedMod M2 (T * (a + N)) < M2
    let m0 := if b0 then 0 else full2K ^^^ p
    let m1 := if b1 then 0 else p
    let cur := m0 ||| m1
    if cur == 0 then 0
    else letNat (acc &&& cur) (fun acc' => dKillMaskAux K M2 N full2K T ws ps acc')
  | _, _, _ => 0

/-- Adds dyadic lifts covered by the witness time to the coverage mask. -/
@[inline] def addDWit (K M2 N full2K : Nat) (w patO : List Nat) (T cov : Nat) : Nat :=
  if T == 0 then cov
  else cov ||| dKillMaskAux K M2 N full2K T w patO full2K

/-- Adds the coverage from four witness times to a dyadic coverage mask. -/
@[inline] def add4DWits (K M2 N full2K : Nat) (w patO : List Nat) (t1 t2 t3 t4 cov : Nat) : Nat :=
  letNat (addDWit K M2 N full2K w patO t1 cov) fun c1 =>
  letNat (addDWit K M2 N full2K w patO t2 c1) fun c2 =>
  letNat (addDWit K M2 N full2K w patO t3 c2) fun c3 =>
  addDWit K M2 N full2K w patO t4 c3

/-- Packs the parities of the coordinates into a single mask. -/
def parityBits : List Nat → Nat → Nat
  | [], _ => 0
  | a :: ws, j => (if a % 2 == 1 then 1 <<< j else 0) ||| parityBits ws (j + 1)

/-- Marks the parity patterns differing from a given pattern in one position. -/
def odd1Neighbors (δev : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, j => (1 <<< (δev ^^^ (1 <<< j))) ||| odd1Neighbors δev r (j + 1)

/-- At the root, marks the all-even pattern and its one-odd neighbors. -/
@[inline] def freeEvenOdd1Mask (K e : Nat) (w : List Nat) : Nat :=
  if e == 0 then
    let δev := parityBits w 0
    (1 <<< δev) ||| odd1Neighbors δev K 0
  else 0

/-- Lifts a tuple by adding the current modulus at the selected coordinates. -/
def childOf (N δ : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | a :: ws, j => (a + N * (if ((δ >>> j) &&& 1) == 1 then 1 else 0)) :: childOf N δ ws (j + 1)

/-- Checks equality of the two search frames field by field. -/
def frameEq (a b : Frame) : Bool :=
  a.slots == b.slots && a.active == b.active && a.uncov == b.uncov &&
  a.sel == b.sel && a.rootExcl == b.rootExcl && a.onSpine == b.onSpine

/-- Checks that two certificate search stacks coincide. -/
def stackEq : List Frame → List Frame → Bool
  | [], [] => true
  | a :: as, b :: bs => frameEq a b && stackEq as bs
  | _, _ => false

/-- Checks that no selected class occurs in the active lane mask. -/
def checkDisjointSelAct (sel active : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, j =>
    (!((((sel >>> j) &&& 1) == 1) && (((active >>> (8 * j)) &&& 1) == 1))) &&
      checkDisjointSelAct sel active r (j + 1)

/-- Checks that each marked uncovered time is uncovered by the selected classes. -/
def checkUncovSel (nt covT fullTime uncov sel : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, x =>
    (if ((sel >>> (x - 1)) &&& 1) == 1 then
      (uncov &&& getCov covT nt fullTime x) == 0
    else true) && checkUncovSel nt covT fullTime uncov sel r (x + 1)

/-- Checks mask bounds and the selected-class invariants of a search frame. -/
def checkFrameWF (nt covT fullTime fullSpread : Nat) (F : Frame) : Bool :=
  ((F.active &&& fullSpread) == F.active) &&
  ((F.sel >>> nt) == 0) &&
  checkDisjointSelAct F.sel F.active nt 0 &&
  ((F.rootExcl >>> nt) == 0) &&
  checkUncovSel nt covT fullTime F.uncov F.sel nt 1

/-- Checks well-formedness of every frame in a search stack. -/
def checkStackWF (nt covT fullTime fullSpread : Nat) : List Frame → Bool
  | [] => true
  | F :: fs =>
    checkFrameWF nt covT fullTime fullSpread F &&
      checkStackWF nt covT fullTime fullSpread fs

/-- Pushes the dyadic children indicated by the remaining lift mask. -/
def pushRemChildren (e1 N : Nat) (w : List Nat) : Nat → Nat → List DFrame → Option (List DFrame)
  | 0, rem, acc => if rem == 0 then some acc else none
  | fuel + 1, rem, acc =>
    if rem == 0 then some acc
    else
      letNat (Nat.log2 rem) fun δ =>
      letNat (rem ^^^ (1 <<< δ)) fun rem' =>
      letList (childOf N δ w 0) fun cw =>
      pushRemChildren e1 N w fuel rem' (⟨e1, cw⟩ :: acc)

/-- Pushes dyadic roots obtained by adding an active class to a candidate. -/
def pushCandDFrames (baseW : List Nat) (sel active : Nat) : Nat → Nat → List DFrame → List DFrame
  | 0, _, acc => acc
  | rem + 1, x, acc =>
    let inSel := ((sel >>> (x - 1)) &&& 1) == 1
    let inAct := ((active >>> (8 * (x - 1))) &&& 1) == 1
    let acc' := if inSel || inAct then letList (baseW ++ [x]) (fun wx => ⟨0, wx⟩ :: acc) else acc
    pushCandDFrames baseW sel active rem (x + 1) acc'

/-- Verifies a dyadic witness record and updates the pending lifts. -/
@[inline] def stepDyadicRecord
    (K q full2K : Nat) (patO : List Nat)
    (e : Nat) (w : List Nat) (dRest : List DFrame)
    (rec64 dCov : Nat) : Option (Nat × List DFrame) :=
  let hasMore := ((rec64 >>> 3) &&& 1) == 1
  let t1 := (rec64 >>> 4) &&& 16383
  let t2 := (rec64 >>> 18) &&& 16383
  let t3 := (rec64 >>> 32) &&& 16383
  let t4 := (rec64 >>> 46) &&& 16383
  let N := (1 <<< e) * q
  let M2 := 2 * N
  letNat (add4DWits K M2 N full2K w patO t1 t2 t3 t4 dCov) fun dCov' =>
  if hasMore then
    some (dCov', ⟨e, w⟩ :: dRest)
  else
    let freeM := freeEvenOdd1Mask K e w
    letNat (full2K &&& (full2K ^^^ (dCov' ||| freeM))) fun rem =>
    if rem == 0 then
      some (0, dRest)
    else if e < 13 then
      match pushRemChildren (e + 1) N w 128 rem dRest with
      | none => none
      | some dStack' => some (0, dStack')
    else none

/-- Runs the certificate stream checker from the given frame and accumulator state. -/
def runStream
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) (outStack : List Frame)
    (fuel : Nat) (buf rem : Nat) (chunks : List Nat) (gAcc wAcc dCov : Nat)
    (dStack : List DFrame) (stack : List Frame) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match dStack with
    | ⟨e, w⟩ :: dRest =>
      if rem == 0 then
        match chunks with
        | [] => false
        | c :: cs =>
          runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
            patO outStack
            fuel' c 8 cs gAcc wAcc dCov dStack stack
      else
        let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF
        letNat (buf >>> 64) fun buf' =>
        let rem' := rem - 1
        if (rec64 &&& 7) == 6 then
          match stepDyadicRecord K q full2K patO e w dRest rec64 dCov with
          | none => false
          | some (dCov', dStack') =>
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack
              fuel' buf' rem' chunks gAcc wAcc dCov' dStack' stack
        else false
    | [] =>
      match stack with
      | [] => stackEq [] outStack && buf == 0 && chunks.isEmpty && gAcc == 0 && wAcc == 0 &&
        dCov == 0
      | ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ :: restStack =>
        if rem == 0 then
          match chunks with
          | [] =>
            stackEq (⟨slots, active, uncov, sel, rootExcl, onSpine⟩ :: restStack) outStack &&
              buf == 0 && gAcc == 0 && wAcc == 0 && dCov == 0
          | c :: cs =>
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack
              fuel' c 8 cs gAcc wAcc 0 [] stack
        else
          let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF
          letNat (buf >>> 64) fun buf' =>
          let rem' := rem - 1
          let op := rec64 &&& 7
          if op == 0 then
            let u := (rec64 >>> 3) &&& 1023
            if allowTight && gAcc == 0 && wAcc == 0 && slots == 0 && uncov == 0 && 1 ≤ u &&
              u ≤ nt then
              if (bitsToClasses sel nt 1).length == K &&
                 mapMaskByUnit q K u sel == (1 <<< K) - 1 then
                runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                  full2K patO outStack
                  fuel' buf' rem' chunks 0 0 0 [] restStack
              else false
            else false
          else if op == 1 then
            let t := rec64 >>> 3
            if gAcc == 0 && wAcc == 0 && 1 ≤ t && t ≤ nt && (((uncov >>> (t - 1)) &&& 1) == 1) then
              if slots == 0 || ((getSp spT nt rowMask t &&& active) == 0) then
                runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                  full2K patO outStack
                  fuel' buf' rem' chunks 0 0 0 [] restStack
              else false
            else false
          else if op == 4 then
            let p1 := (rec64 >>> 3) &&& 8191
            let p2 := (rec64 >>> 16) &&& 8191
            let p3 := (rec64 >>> 29) &&& 8191
            let p4 := (rec64 >>> 42) &&& 8191
            match add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with
            | (false, _, _) => false
            | (true, g3, w3) =>
              match addPlane nt uncov spT rowMask p4 g3 w3 with
              | (false, _, _) => false
              | (true, g4, w4) =>
                letNat g4 fun vg4 => letNat w4 fun vw4 =>
                runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                  full2K patO outStack
                  fuel' buf' rem' chunks vg4 vw4 0 [] stack
          else if op == 2 then
            let tau := (rec64 >>> 3) &&& 127
            let p1  := (rec64 >>> 10) &&& 8191
            let p2  := (rec64 >>> 23) &&& 8191
            let p3  := (rec64 >>> 36) &&& 8191
            match add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with
            | (false, _, _) => false
            | (true, gTot, wTot) =>
              if 1 ≤ wTot && wTot ≤ 63 && tau ≤ 64 then
                let ex := lagrangianExcess gTot active maskEven tau
                if slots * tau + ex < wTot then
                  runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                    full2K patO outStack
                    fuel' buf' rem' chunks 0 0 0 [] restStack
                else false
              else false
          else if op == 5 then
            let tau1 := (rec64 >>> 3) &&& 127
            let req  := (rec64 >>> 10) &&& 127
            let p1   := (rec64 >>> 17) &&& 8191
            let p2   := (rec64 >>> 30) &&& 8191
            let p3   := (rec64 >>> 43) &&& 8191
            match add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with
            | (false, _, _) => false
            | (true, gTot, wTot) =>
              if 1 ≤ slots && 1 ≤ wTot && wTot ≤ 63 && tau1 ≤ 64 && 1 ≤ req && req ≤ 64 then
                let ex1 := lagrangianExcess gTot active maskEven tau1
                if (slots - 1) * tau1 + ex1 + req ≤ wTot then
                  let dReq := (gTot &&& (127 * active)) + (128 - req) * active
                  letNat ((dReq >>> 7) &&& active) fun act' =>
                  runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                    full2K patO outStack
                    fuel' buf' rem' chunks 0 0 0 []
                    (⟨slots, act', uncov, sel, rootExcl, onSpine⟩ :: restStack)
                else false
              else false
          else if op == 3 then
            let x := rec64 >>> 3
            if gAcc == 0 && wAcc == 0 && 1 ≤ slots && 2 ≤ x && x ≤ nt then
              let laneBit := 1 <<< (8 * (x - 1))
              if (active &&& laneBit) == laneBit then
                let actBase := active ^^^ laneBit
                let killInc := if rootExcl == 0 then 0 else symKillSpread q nt x invT rootExcl
                let actInc := actBase &&& (fullSpread ^^^ killInc)
                let uncInc := uncov &&& (fullTime ^^^ getCov covT nt fullTime x)
                let selInc := sel ||| (1 <<< (x - 1))
                let (actExc, rExclExc) :=
                  if onSpine then
                    let invX := getInv invT x
                    let invBit := 1 <<< (8 * (invX - 1))
                    (actBase &&& (fullSpread ^^^ invBit), rootExcl ||| (1 <<< (x - 1)))
                  else
                    (actBase, rootExcl)
                letNat (slots - 1) fun sInc =>
                letNat actInc fun vActInc =>
                letNat uncInc fun vUncInc =>
                letNat selInc fun vSelInc =>
                letNat actExc fun vActExc =>
                letNat rExclExc fun vRExclExc =>
                runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                  full2K patO outStack
                  fuel' buf' rem' chunks 0 0 0 []
                  (⟨sInc, vActInc, vUncInc, vSelInc, rootExcl, false⟩ ::
                   ⟨slots, vActExc, uncov, sel, vRExclExc, onSpine⟩ :: restStack)
              else false
            else false
          else if op == 6 then
            if gAcc == 0 && wAcc == 0 && slots == 0 && uncov == 0 then
              letList (bitsToClasses sel nt 1) fun w =>
              if w.length == K then
                match stepDyadicRecord K q full2K patO 0 w [] rec64 0 with
                | none => false
                | some (dCov', dStack') =>
                  runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                    full2K patO outStack
                    fuel' buf' rem' chunks 0 0 dCov' dStack' restStack
              else false
            else false
          else if op == 7 then
            if gAcc == 0 && wAcc == 0 && slots == 1 && uncov == 0 then
              letList (bitsToClasses sel nt 1) fun baseW =>
              if baseW.length == K - 1 then
                let dStack' := pushCandDFrames baseW sel active nt 1 []
                runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                  full2K patO outStack
                  fuel' buf' rem' chunks 0 0 0 dStack' restStack
              else false
            else false
          else false



/-- Checks the initial masks and recomputes the tables in a gate header. -/
def verifyGateHeader
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) : Bool :=
  let (eSp, eCov, eInv) := expectedTables K q nt
  nt == (q - 1) / 2 && nt ≥ 2 && nt < 255 &&
  spT == eSp && covT == eCov && invT == eInv &&
  rowMask == (1 <<< (8 * nt)) - 1 && fullTime == (1 <<< nt) - 1 &&
  fullSpread == mkSpread nt 0 && maskEven == mkEven ((nt + 1) / 2) 0 &&
  full2K == (1 <<< (1 <<< K)) - 1 && patO == mkPatO K &&
  initUncov == (fullTime &&& (fullTime ^^^ getCov covT nt fullTime 1)) &&
  initAct == (fullSpread ^^^ 1)

/-- Checks a prime gate header and replays the complete certificate. -/
def verifyPrimeGate
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) (nRecords : Nat) (chunks : List Nat) : Bool :=
  if verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
       initUncov initAct patO then
    let root : Frame := ⟨K - 1, initAct, initUncov, 1, 0, true⟩
    letList patO fun vPatO =>
    runStream true K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K vPatO []
      (nRecords + chunks.length + 16) 0 0 chunks 0 0 0 [] [root]
  else false

/-- Checks a certificate segment against its prescribed input and output stacks. -/
def verifySegment
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) (inStack outStack : List Frame)
    (nRecords : Nat) (chunks : List Nat) : Bool :=
  if checkStackWF nt covT fullTime fullSpread inStack then
    letList patO fun vPatO =>
    runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K vPatO
      outStack
      (nRecords + chunks.length + 16) 0 0 chunks 0 0 0 [] inStack
  else false

/-- Composes segments whose output and input search stacks agree. -/
inductive ChainSegments
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) : List Frame → Prop where
  | done : ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
    full2K patO []
  | step {inStack outStack : List Frame} {nRecs : Nat} {chunks : List Nat} :
      verifySegment allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
        patO inStack outStack nRecs chunks = true →
      ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
        patO outStack →
      ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
        patO inStack

/-- Validates a prime gate by checking its header and a chain of segments. -/
def SegmentedPrimeGate
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) : Prop :=
  verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
    initUncov initAct patO = true ∧
  ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO
    [⟨K - 1, initAct, initUncov, 1, 0, true⟩]

end SpecVM

namespace LaneFarkasBridge

open scoped BigOperators
open LaneFarkasVM (dBlockMask dRepMask dFastPat mkPatO mkSpread mkEven)
open SpecVM

/-! ## §1  Unified `W`-Bit Chunk Packing & 8-Bit Lane SIMD Arithmetic -/

/-- `A ||| (b <<< k) = A + 2^k * b` whenever `A < 2^k`. -/
theorem or_shiftLeft_eq_add :
    ∀ (k : ℕ) {A : ℕ} (_hA : A < 2 ^ k) (b : ℕ), A ||| (b <<< k) = A + 2 ^ k * b
  | 0, A, hA, b => by
    have h0 : A = 0 := by simpa using hA
    subst h0; simp
  | k + 1, A, hA, b => by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp only [Nat.not_le.mpr (Nat.succ_pos k), decide_false, Bool.false_and, Bool.or_false]
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hmod : (A + 2 ^ (k + 1) * b) % 2 = A % 2 := by
        rw [show 2 ^ (k + 1) * b = 2 * (2 ^ k * b) by rw [pow_succ']; ring]
        exact Nat.add_mul_mod_self_left A 2 (2 ^ k * b)
      rw [hmod]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_shiftLeft]
      have hdiv_lt : A / 2 < 2 ^ k := by
        rw [pow_succ'] at hA; omega
      have ih := congrArg (fun n => Nat.testBit n i) (or_shiftLeft_eq_add k hdiv_lt b)
      rw [Nat.testBit_or, Nat.testBit_shiftLeft] at ih
      have hdivY : (A + 2 ^ (k + 1) * b) / 2 = A / 2 + 2 ^ k * b := by
        rw [show 2 ^ (k + 1) * b = 2 * (2 ^ k * b) by rw [pow_succ']; ring]
        exact Nat.add_mul_div_left A (2 ^ k * b) (by norm_num)
      rw [Nat.testBit_succ, hdivY, ← ih]
      have h1 : decide (k + 1 ≤ i + 1) = decide (k ≤ i) := by
        by_cases hle : k ≤ i
        · simp [hle, Nat.add_le_add_right hle 1]
        · have h2 : ¬ (k + 1 ≤ i + 1) := by omega
          simp [hle, h2]
      have h2 : i + 1 - (k + 1) = i - k := Nat.succ_sub_succ_eq_sub i k
      rw [h1, h2]

/-- Pack `n` `W`-bit chunks `f 0, …, f (n - 1)` into a single `Nat`: `∑_{j < n} f j * (2^W)^j`. -/
def packChunks (W : ℕ) : (n : ℕ) → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => packChunks W n f + (2 ^ W) ^ n * f n

theorem packChunks_lt (W : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ),
    (∀ j < n, f j < 2 ^ W) → packChunks W n f < (2 ^ W) ^ n
  | 0, _, _ => by simp [packChunks]
  | n + 1, f, hf => by
    simp only [packChunks]
    have ih := packChunks_lt W n f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hfn : f n + 1 ≤ 2 ^ W := hf n (Nat.lt_succ_self n)
    calc packChunks W n f + (2 ^ W) ^ n * f n
        < (2 ^ W) ^ n + (2 ^ W) ^ n * f n := Nat.add_lt_add_right ih _
      _ = (2 ^ W) ^ n * (f n + 1) := by ring
      _ ≤ (2 ^ W) ^ n * (2 ^ W) := Nat.mul_le_mul_left _ hfn
      _ = (2 ^ W) ^ (n + 1) := by rw [pow_succ]

theorem packChunks_lt_two_pow (W n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2 ^ W) :
    packChunks W n f < 2 ^ (W * n) := by
  have h := packChunks_lt W n f hf
  rwa [← pow_mul] at h

theorem packChunks_congr (W : ℕ) : ∀ (n : ℕ) {f g : ℕ → ℕ},
    (∀ j < n, f j = g j) → packChunks W n f = packChunks W n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
    simp only [packChunks]
    rw [packChunks_congr W n (fun j hj => hfg j (Nat.lt_succ_of_lt hj)),
      hfg n (Nat.lt_succ_self n)]

theorem packChunks_add (W n : ℕ) (a b : ℕ → ℕ) :
    packChunks W n a + packChunks W n b = packChunks W n (fun j => a j + b j) := by
  induction n with
  | zero => simp [packChunks]
  | succ n ih =>
    simp only [packChunks]
    rw [← ih]
    ring

/-- Extract chunk `j < n` from `packChunks W n f` via `(X >>> (W * j)) &&& ((1 <<< W) - 1)`. -/
theorem extract_packChunks (W : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ),
    (∀ i < n, f i < 2 ^ W) →
    ∀ j < n, ((packChunks W n f >>> (W * j)) &&& ((1 <<< W) - 1)) = f j
  | 0, _, _, j, hj => by omega
  | n + 1, f, hf, j, hj => by
    have hlow_lt : packChunks W n f < (2 ^ W) ^ n :=
      packChunks_lt W n f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hWn : (2 ^ W) ^ n = 2 ^ (W * n) := (pow_mul 2 W n).symm
    have hmask : ∀ x : ℕ, (x &&& ((1 <<< W) - 1)) = x % (2 ^ W) := by
      intro x
      rw [Nat.one_shiftLeft]
      exact Nat.and_two_pow_sub_one_eq_mod x W
    rw [hmask, Nat.shiftRight_eq_div_pow]
    by_cases hjn : j = n
    · subst hjn
      simp only [packChunks]
      rw [← hWn]
      have hpos : 0 < (2 ^ W) ^ j := by positivity
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_zero_iff.mpr (Or.inr hlow_lt), zero_add]
      exact Nat.mod_eq_of_lt (hf j (Nat.lt_succ_self j))
    · have hj_lt : j < n := by omega
      have ih := extract_packChunks W n f (fun i hi => hf i (Nat.lt_succ_of_lt hi)) j hj_lt
      rw [hmask, Nat.shiftRight_eq_div_pow] at ih
      simp only [packChunks]
      have hsplit : (2 ^ W) ^ n * f n = 2 ^ (W * j) * (2 ^ W * ((2 ^ W) ^ (n - 1 - j) * f n)) := by
        rw [hWn, ← pow_mul]
        have hexp : W * n = W * j + W + W * (n - 1 - j) := by
          calc W * n = W * (j + 1 + (n - 1 - j)) := by congr 1; omega
            _ = W * j + W + W * (n - 1 - j) := by ring
        rw [hexp, pow_add, pow_add]
        ring
      rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih

/-- Count-down tail accumulator `acc ||| (f m' <<< (W * m'))` equals `packChunks W k f + acc`. -/
def countdownOrGo (W : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | m' + 1, a => countdownOrGo W f m' (a ||| (f m' <<< (W * m')))

theorem countdownOrGo_eq_packChunks (W : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 2 ^ W) :
    ∀ (k : ℕ) (acc : ℕ),
      (∀ i < W * k, Nat.testBit acc i = false) →
      countdownOrGo W f k acc = packChunks W k f + acc := by
  intro k
  induction k with
  | zero =>
    intro acc _
    simp [countdownOrGo, packChunks]
  | succ k ih =>
    intro acc hacc
    simp only [countdownOrGo]
    set acc' := acc ||| (f k <<< (W * k))
    have hacc' : ∀ i < W * k, Nat.testBit acc' i = false := by
      intro i hi
      dsimp only [acc']
      rw [Nat.testBit_or, hacc i (by nlinarith), Bool.false_or, Nat.testBit_shiftLeft]
      simp [Nat.not_le.mpr hi]
    rw [ih acc' hacc']
    have hfk_lt : f k <<< (W * k) < 2 ^ (W * (k + 1)) := by
      rw [Nat.shiftLeft_eq]
      calc f k * 2 ^ (W * k)
          < 2 ^ W * 2 ^ (W * k) := Nat.mul_lt_mul_of_pos_right (hf k) (by positivity)
        _ = 2 ^ (W * (k + 1)) := by rw [← pow_add]; congr 1; ring
    have hacc_div : acc = 2 ^ (W * (k + 1)) * (acc / 2 ^ (W * (k + 1))) := by
      have hmod0 : acc % 2 ^ (W * (k + 1)) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases hi : i < W * (k + 1)
        · simp [hi, hacc i hi]
        · simp [hi]
      have hdiv := (Nat.div_add_mod acc (2 ^ (W * (k + 1)))).symm
      rw [hmod0, add_zero] at hdiv
      exact hdiv
    have hor_acc : acc' = (f k <<< (W * k)) + acc := by
      dsimp only [acc']
      conv_lhs => rw [hacc_div, Nat.lor_comm]
      rw [show 2 ^ (W * (k + 1)) * (acc / 2 ^ (W * (k + 1))) =
        (acc / 2 ^ (W * (k + 1))) <<< (W * (k + 1)) by rw [Nat.shiftLeft_eq, mul_comm]]
      rw [or_shiftLeft_eq_add (W * (k + 1)) hfk_lt]
      rw [← hacc_div]
    rw [hor_acc, ← add_assoc]
    congr 1
    simp only [packChunks, Nat.shiftLeft_eq]
    rw [← pow_mul]
    ring

theorem packBytes_add (n : ℕ) (a b : ℕ → ℕ) :
    packChunks 8 n a + packChunks 8 n b = packChunks 8 n (fun j => a j + b j) :=
  packChunks_add 8 n a b

theorem packBytes_smul (n w : ℕ) (a : ℕ → ℕ) :
    w * packChunks 8 n a = packChunks 8 n (fun j => w * a j) := by
  induction n with
  | zero => simp [packChunks]
  | succ n ih =>
    simp only [packChunks, Nat.mul_add, ih]
    ring

theorem packBytes_zero : ∀ n : ℕ, packChunks 8 n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [packChunks, packBytes_zero n]

theorem packBytes_single (n j₀ : ℕ) (hj₀ : j₀ < n) :
    1 <<< (8 * j₀) = packChunks 8 n (fun j => if j = j₀ then 1 else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [packChunks]
    by_cases hjn : j₀ = n
    · subst hjn
      have h0 : packChunks 8 j₀ (fun j => if j = j₀ then 1 else 0) = 0 := by
        rw [packChunks_congr 8 j₀ (g := fun _ => 0) (fun j hj => by simp [Nat.ne_of_lt hj])]
        exact packBytes_zero j₀
      rw [h0, zero_add]
      simp only [↓reduceIte, mul_one, Nat.one_shiftLeft]
      rw [pow_mul]
    · have hne : n ≠ j₀ := Ne.symm hjn
      simp only [hne, ↓reduceIte, mul_zero, add_zero]
      exact ih (by omega)

theorem packBytes_succ_low (n : ℕ) (f : ℕ → ℕ) :
    packChunks 8 (n + 1) f = f 0 + 256 * packChunks 8 n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [packChunks]
  | succ n ih =>
    conv_lhs => rw [packChunks]
    rw [ih]
    conv_rhs => rw [packChunks]
    have hp : (2 ^ 8) ^ (n + 1) = 256 * (2 ^ 8) ^ n := by rw [pow_succ']; norm_num
    rw [hp]
    ring

private theorem bitwise_add_two_pow {k A B X Y : ℕ} (hA : A < 2 ^ k) (hB : B < 2 ^ k) :
    ((A + 2 ^ k * X) &&& (B + 2 ^ k * Y) = (A &&& B) + 2 ^ k * (X &&& Y)) ∧
    ((A + 2 ^ k * X) ||| (B + 2 ^ k * Y) = (A ||| B) + 2 ^ k * (X ||| Y)) ∧
    ((A + 2 ^ k * X) ^^^ (B + 2 ^ k * Y) = (A ^^^ B) + 2 ^ k * (X ^^^ Y)) := by
  have hAX : A + 2 ^ k * X = A ||| (X <<< k) := (or_shiftLeft_eq_add k hA X).symm
  have hBY : B + 2 ^ k * Y = B ||| (Y <<< k) := (or_shiftLeft_eq_add k hB Y).symm
  have hand_lt : A &&& B < 2 ^ k := lt_of_le_of_lt Nat.and_le_left hA
  have hor_lt : A ||| B < 2 ^ k := Nat.or_lt_two_pow hA hB
  have hxor_lt : A ^^^ B < 2 ^ k := Nat.xor_lt_two_pow hA hB
  rw [hAX, hBY,
    ← or_shiftLeft_eq_add k hand_lt (X &&& Y),
    ← or_shiftLeft_eq_add k hor_lt (X ||| Y),
    ← or_shiftLeft_eq_add k hxor_lt (X ^^^ Y)]
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, Nat.eq_of_testBit_eq fun i => ?_,
    Nat.eq_of_testBit_eq fun i => ?_⟩
  all_goals
    by_cases hi : i < k
    · simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
        Nat.not_le.mpr hi]
    · have hge : k ≤ i := by omega
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hge
      have hAi : Nat.testBit A i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hA hpow)
      have hBi : Nat.testBit B i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hB hpow)
      simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
        hge, hAi, hBi]

theorem packBytes_and (n : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ j < n, a j < 256) (hb : ∀ j < n, b j < 256) :
    (packChunks 8 n a &&& packChunks 8 n b) = packChunks 8 n (fun j => a j &&& b j) := by
  induction n with
  | zero => simp [packChunks]
  | succ n ih =>
    unfold packChunks
    have hlowA := packChunks_lt_two_pow 8 n a (fun j hj => ha j (Nat.lt_succ_of_lt hj))
    have hlowB := packChunks_lt_two_pow 8 n b (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    rw [← pow_mul,
      (bitwise_add_two_pow hlowA hlowB).1,
      ih (fun j hj => ha j (Nat.lt_succ_of_lt hj)) (fun j hj => hb j (Nat.lt_succ_of_lt hj)),
      pow_mul]

theorem packBytes_or (n : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ j < n, a j < 256) (hb : ∀ j < n, b j < 256) :
    (packChunks 8 n a ||| packChunks 8 n b) = packChunks 8 n (fun j => a j ||| b j) := by
  induction n with
  | zero => simp [packChunks]
  | succ n ih =>
    unfold packChunks
    have hlowA := packChunks_lt_two_pow 8 n a (fun j hj => ha j (Nat.lt_succ_of_lt hj))
    have hlowB := packChunks_lt_two_pow 8 n b (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    rw [← pow_mul,
      (bitwise_add_two_pow hlowA hlowB).2.1,
      ih (fun j hj => ha j (Nat.lt_succ_of_lt hj)) (fun j hj => hb j (Nat.lt_succ_of_lt hj)),
      pow_mul]

theorem packBytes_xor (n : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ j < n, a j < 256) (hb : ∀ j < n, b j < 256) :
    (packChunks 8 n a ^^^ packChunks 8 n b) = packChunks 8 n (fun j => a j ^^^ b j) := by
  induction n with
  | zero => simp [packChunks]
  | succ n ih =>
    unfold packChunks
    have hlowA := packChunks_lt_two_pow 8 n a (fun j hj => ha j (Nat.lt_succ_of_lt hj))
    have hlowB := packChunks_lt_two_pow 8 n b (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    rw [← pow_mul,
      (bitwise_add_two_pow hlowA hlowB).2.2,
      ih (fun j hj => ha j (Nat.lt_succ_of_lt hj)) (fun j hj => hb j (Nat.lt_succ_of_lt hj)),
      pow_mul]

theorem testBit_packBytes (n : ℕ) (a : ℕ → ℕ) (ha : ∀ j < n, a j < 256)
    (j r : ℕ) (hj : j < n) (hr : r < 8) :
    Nat.testBit (packChunks 8 n a) (8 * j + r) = Nat.testBit (a j) r := by
  have hex := extract_packChunks 8 n a ha j hj
  have h1 := congrArg (fun x => Nat.testBit x r) hex
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true hr, Bool.and_true, Nat.testBit_shiftRight] at h1
  simpa [add_comm] using h1

theorem testBit_packBytes_ge (n : ℕ) (a : ℕ → ℕ) (ha : ∀ j < n, a j < 256)
    {k : ℕ} (hk : 8 * n ≤ k) :
    Nat.testBit (packChunks 8 n a) k = false := by
  have hlt := packChunks_lt_two_pow 8 n a ha
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hk))

theorem testBit_packBits (n : ℕ) (a : ℕ → ℕ) (ha : ∀ j < n, a j ≤ 1)
    {j : ℕ} (hj : j < n) :
    Nat.testBit (packChunks 1 n a) j = decide (a j = 1) := by
  have ha2 : ∀ i < n, a i < 2 ^ 1 := fun i hi => by have := ha i hi; omega
  have hex := extract_packChunks 1 n a ha2 j hj
  have h1 := congrArg (fun x => Nat.testBit x 0) hex
  rw [one_mul, Nat.testBit_and, show (1 <<< 1) - 1 = 1 by rfl, Nat.testBit_one_zero,
    Bool.and_true, Nat.testBit_shiftRight, add_zero] at h1
  rw [h1]
  have haj := ha j hj
  rcases (by omega : a j = 0 ∨ a j = 1) with h | h <;> simp [h]

/-- Key bit-7 threshold extraction: when `d j < 256` and `act j ≤ 1` (`j < n`),
`((packChunks 8 n d) >>> 7) &&& packChunks 8 n act = packChunks 8 n (fun j => (d j / 128) &&& act
j)`. -/
theorem packBytes_shift7_and_act (n : ℕ) (d act : ℕ → ℕ)
    (hd : ∀ j < n, d j < 256) (hact : ∀ j < n, act j ≤ 1) :
    (((packChunks 8 n d) >>> 7) &&& packChunks 8 n act) =
      packChunks 8 n (fun j => (d j / 128) &&& act j) := by
  have hact256 : ∀ j < n, act j < 256 := fun j hj => by have := hact j hj; omega
  have hrhs256 : ∀ j < n, ((d j / 128) &&& act j) < 256 := fun j hj =>
    lt_of_le_of_lt Nat.and_le_right (hact256 j hj)
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8 * n
  · set j := k / 8
    set r := k % 8
    have hj : j < n := Nat.div_lt_of_lt_mul (by omega)
    have hr : r < 8 := Nat.mod_lt k (by norm_num)
    have hkeq : k = 8 * j + r := (Nat.div_add_mod k 8).symm
    rw [hkeq, Nat.testBit_and, testBit_packBytes n act hact256 j r hj hr,
      testBit_packBytes n _ hrhs256 j r hj hr]
    by_cases hr0 : r = 0
    · rw [hr0, add_zero, Nat.testBit_shiftRight, add_comm 7 (8 * j),
        testBit_packBytes n d hd j 7 hj (by norm_num), Nat.testBit_and]
      congr 1
      rw [show 128 = 2 ^ 7 by norm_num, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, add_zero]
    · have h1r : 1 ≤ r := by omega
      have hact_r : Nat.testBit (act j) r = false := by
        have hpow : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h1r
        have hlt2 : act j < 2 ^ r := by have := hact j hj; omega
        exact Nat.testBit_lt_two_pow hlt2
      have hrhs_r : Nat.testBit ((d j / 128) &&& act j) r = false := by
        rw [Nat.testBit_and, hact_r, Bool.and_false]
      rw [hact_r, hrhs_r, Bool.and_false]
  · have hge : 8 * n ≤ k := by omega
    rw [Nat.testBit_and, testBit_packBytes_ge n act hact256 hge, Bool.and_false,
      testBit_packBytes_ge n _ hrhs256 hge]

private theorem packChunks16_mod_65535 :
    ∀ (m : ℕ) (s : ℕ → ℕ),
      packChunks 16 m s % 65535 = (∑ i ∈ Finset.range m, s i) % 65535
  | 0, _ => by simp [packChunks]
  | m + 1, s => by
    simp only [packChunks, Finset.sum_range_succ]
    have hpow : (2 ^ 16) ^ m % 65535 = 1 := by
      rw [Nat.pow_mod, show (2 ^ 16) % 65535 = 1 by norm_num, one_pow]; norm_num
    rw [Nat.add_mod, packChunks16_mod_65535 m s, Nat.mul_mod, hpow, one_mul,
      Nat.mod_mod, ← Nat.add_mod]

/-- Exact soundness of `lagrangianExcess`. -/
theorem lagrangianExcess_eq {nt tau : ℕ} (hnt : nt < 255) (htau : tau ≤ 64)
    {g act : ℕ → ℕ} (hg : ∀ j < nt, g j ≤ 63) (hact : ∀ j < nt, act j ≤ 1)
    {gTot active maskEven : ℕ}
    (hgTot : gTot = packChunks 8 nt g)
    (hactive : active = packChunks 8 nt act)
    (hmaskEven : maskEven = packChunks 16 ((nt + 1) / 2) (fun _ => 255)) :
    lagrangianExcess gTot active maskEven tau =
      ∑ j ∈ Finset.range nt, (if act j = 1 then g j - tau else 0) := by
  unfold lagrangianExcess
  dsimp only
  have hg256 : ∀ j < nt, g j < 256 := fun j hj => by have := hg j hj; omega
  have h127_act : 127 * active = packChunks 8 nt (fun j => 127 * act j) := by
    rw [hactive, packBytes_smul]
  have hsub_act : (128 - tau) * active = packChunks 8 nt (fun j => (128 - tau) * act j) := by
    rw [hactive, packBytes_smul]
  have hd_eq : (gTot &&& (127 * active)) + (128 - tau) * active =
      packChunks 8 nt (fun j => (g j &&& (127 * act j)) + (128 - tau) * act j) := by
    rw [hgTot, h127_act, packBytes_and nt g _ hg256 (fun j hj => by have := hact j hj; omega),
      hsub_act, packBytes_add]
  let dFun : ℕ → ℕ := fun j => (g j &&& (127 * act j)) + (128 - tau) * act j
  have hdFun_val : ∀ j < nt, dFun j = if act j = 1 then g j + 128 - tau else 0 := by
    intro j hj
    dsimp only [dFun]
    have ha := hact j hj
    have hgj := hg j hj
    rcases (by omega : act j = 0 ∨ act j = 1) with h0 | h1
    · simp [h0]
    · rw [h1, mul_one, mul_one]
      have hand127 : g j &&& 127 = g j := by
        rw [show (127 : ℕ) = 2 ^ 7 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hand127]
      simp; omega
  have hdFun_lt : ∀ j < nt, dFun j < 256 := fun j hj => by
    rw [hdFun_val j hj]; have := hg j hj; split_ifs <;> omega
  have hhb_eq : (((gTot &&& (127 * active)) + (128 - tau) * active) >>> 7) &&& active =
      packChunks 8 nt (fun j => (dFun j / 128) &&& act j) := by
    rw [hd_eq, hactive]
    exact packBytes_shift7_and_act nt dFun act hdFun_lt hact
  let eFun : ℕ → ℕ := fun j => if j < nt then (if act j = 1 then g j - tau else 0) else 0
  have he_eq : (((gTot &&& (127 * active)) + (128 - tau) * active) &&&
      (((((gTot &&& (127 * active)) + (128 - tau) * active) >>> 7) &&& active) * 127)) =
      packChunks 8 nt eFun := by
    rw [hhb_eq, mul_comm _ 127, packBytes_smul, hd_eq,
      packBytes_and nt dFun _ hdFun_lt (fun j hj => by
        have : ((dFun j / 128) &&& act j) ≤ 1 := le_trans Nat.and_le_right (hact j hj)
        omega)]
    apply packChunks_congr 8 nt
    intro j hj
    dsimp only [eFun]
    simp only [hj, ↓reduceIte]
    rw [hdFun_val j hj]
    have ha := hact j hj
    have hgj := hg j hj
    rcases (by omega : act j = 0 ∨ act j = 1) with h0 | h1
    · simp [h0]
    · simp only [h1, ↓reduceIte]
      by_cases hge : tau ≤ g j
      · have hdiv1 : (g j + 128 - tau) / 128 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hdiv1]
        have hand1 : (1 &&& 1) = 1 := rfl
        rw [hand1, mul_one, show (127 : ℕ) = 2 ^ 7 - 1 by norm_num,
          Nat.and_two_pow_sub_one_eq_mod]
        have hrew : g j + 128 - tau = (g j - tau) + 128 * 1 := by omega
        rw [hrew, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      · have hdiv0 : (g j + 128 - tau) / 128 = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv0]
        have : g j - tau = 0 := by omega
        rw [this]; simp
  rw [he_eq]
  set M := (nt + 1) / 2
  have hnt_le : nt ≤ 2 * M := by dsimp [M]; omega
  have hpad_gen : ∀ k, nt ≤ k → packChunks 8 k eFun = packChunks 8 nt eFun := by
    intro k hk
    induction k with
    | zero =>
      have h0 : nt = 0 := by omega
      subst h0; rfl
    | succ k ih =>
      by_cases hnk : nt ≤ k
      · simp only [packChunks, ih hnk, eFun, Nat.not_lt.mpr hnk, ↓reduceIte, mul_zero, add_zero]
      · have heq : k + 1 = nt := by omega
        rw [heq]
  have heFun_le : ∀ j, eFun j ≤ 63 := by
    intro j; dsimp only [eFun]; split_ifs with h1 h2
    · have := hg j h1; omega
    · omega
    · omega
  have hpair16 : ∀ (m : ℕ) (fn : ℕ → ℕ),
      packChunks 8 (2 * m) fn = packChunks 16 m (fun i => fn (2 * i) + 256 * fn (2 * i + 1)) := by
    intro m fn
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      simp only [packChunks, ih]
      have hpow1 : (2 ^ 8) ^ (2 * m) = (2 ^ 16) ^ m := by
        rw [← pow_mul, ← pow_mul]; congr 1; omega
      have hpow2 : (2 ^ 8) ^ (2 * m + 1) = (2 ^ 16) ^ m * 256 := by
        rw [pow_succ, hpow1]; norm_num
      rw [hpow1, hpow2]; ring
  have hpair_and : ∀ (m : ℕ) (fn : ℕ → ℕ), (∀ i, fn i < 65536) →
      (packChunks 16 m fn &&& packChunks 16 m (fun _ => 255)) =
        packChunks 16 m (fun i => fn i % 256) := by
    intro m fn hfn
    induction m with
    | zero => simp [packChunks]
    | succ m ih =>
      unfold packChunks
      have hl1 := packChunks_lt_two_pow 16 m fn (fun i _ => hfn i)
      have hl2 := packChunks_lt_two_pow 16 m (fun _ => 255) (fun _ _ => by norm_num)
      rw [← pow_mul, (bitwise_add_two_pow hl1 hl2).1, ih, pow_mul]
      congr 2
      rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  have hshift_e : packChunks 8 nt eFun >>> 8 = packChunks 8 (2 * M) (fun j => eFun (j + 1)) := by
    rw [← hpad_gen (2 * M + 1) (by omega), packBytes_succ_low (2 * M) eFun,
      Nat.shiftRight_eq_div_pow, show (2 ^ 8 : ℕ) = 256 by norm_num,
      Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_zero_iff.mpr (Or.inr (by have := heFun_le 0; omega)), zero_add]
  rw [hshift_e, ← hpad_gen (2 * M) hnt_le, hmaskEven,
    hpair16 M eFun, hpair16 M (fun j => eFun (j + 1)),
    hpair_and M _ (fun i => by have := heFun_le (2 * i); have := heFun_le (2 * i + 1); omega),
    hpair_and M _ (fun i => by
      have := heFun_le (2 * i + 1)
      have := heFun_le (2 * i + 1 + 1)
      omega),
    packChunks_add 16 M, packChunks16_mod_65535]
  have hmod_pair : ∀ i,
      (eFun (2 * i) + 256 * eFun (2 * i + 1)) % 256 +
      (eFun (2 * i + 1) + 256 * eFun (2 * i + 1 + 1)) % 256 =
      eFun (2 * i) + eFun (2 * i + 1) := by
    intro i
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := heFun_le (2 * i); omega),
      Nat.mod_eq_of_lt (by have := heFun_le (2 * i + 1); omega)]
  simp_rw [hmod_pair]
  have hsum_pair : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, (eFun (2 * i) + eFun (2 * i + 1)) =
        ∑ j ∈ Finset.range (2 * m), eFun j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  rw [hsum_pair M]
  have hsum_trim : ∀ k, nt ≤ k → ∑ j ∈ Finset.range k, eFun j = ∑ j ∈ Finset.range nt, eFun j := by
    intro k hk
    induction k with
    | zero =>
      have h0 : nt = 0 := by omega
      subst h0; rfl
    | succ k ih =>
      by_cases hnk : nt ≤ k
      · rw [Finset.sum_range_succ, ih hnk]
        simp [eFun, Nat.not_lt.mpr hnk]
      · have heq : k + 1 = nt := by omega
        rw [heq]
  rw [hsum_trim (2 * M) hnt_le]
  have hsum_lt : ∑ j ∈ Finset.range nt, eFun j < 65535 := by
    calc ∑ j ∈ Finset.range nt, eFun j
        ≤ ∑ _j ∈ Finset.range nt, 63 := Finset.sum_le_sum (fun j _ => heFun_le j)
      _ = nt * 63 := by simp
      _ < 65535 := by omega
  rw [Nat.mod_eq_of_lt hsum_lt]
  apply Finset.sum_congr rfl
  intro j hj
  simp [eFun, Finset.mem_range.mp hj]

/-! ## §2  Folded Arithmetic, Fermat Inverse, and `expectedTables` Correspondence -/

@[simp] theorem letNat_eq {α : Type} (x : ℕ) (k : ℕ → α) : letNat x k = k x := by
  cases x <;> rfl

@[simp] theorem letList_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : letList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp [letList, letNat_eq, ih]

theorem shift_and_one_beq (x k : ℕ) : (((x >>> k) &&& 1) == 1) = Nat.testBit x k := by
  rw [Nat.testBit, show (1 : ℕ) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, pow_one]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h]

theorem vm_foldedMod_eq (q a : ℕ) :
    SpecVM.foldedMod q a = LonelyRunner.foldedMod q a := by
  unfold SpecVM.foldedMod LonelyRunner.foldedMod
  dsimp only
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (by omega)).symm

theorem vm_foldedMod_eq_of_le_half {q a : ℕ} (hq : 0 < q) (ha : 2 * a ≤ q) :
    SpecVM.foldedMod q a = a := by
  rw [vm_foldedMod_eq]
  unfold LonelyRunner.foldedMod
  have hlt : a < q := by omega
  rw [Nat.mod_eq_of_lt hlt, min_eq_left (by omega)]

theorem vm_foldedMod_bounds {q a : ℕ} (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) (hnd : ¬ q ∣ a) :
    1 ≤ SpecVM.foldedMod q a ∧ SpecVM.foldedMod q a ≤ (q - 1) / 2 := by
  rw [vm_foldedMod_eq]
  unfold LonelyRunner.foldedMod
  have hpos : 0 < a % q := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hlt : a % q < q := Nat.mod_lt a (by omega)
  omega

/-- If `(A : ℤ) ≡ ±(y : ℤ) [ZMOD q]` and `1 ≤ y ≤ (q - 1) / 2`, then `foldedMod q A = y`. -/
theorem vm_foldedMod_of_modEq_pm {q A y : ℕ} (hq3 : 3 ≤ q) (hy1 : 1 ≤ y) (hy2 : y ≤ (q - 1) / 2)
    (hpm : (A : ℤ) ≡ (y : ℤ) [ZMOD (q : ℤ)] ∨ (A : ℤ) ≡ -(y : ℤ) [ZMOD (q : ℤ)]) :
    SpecVM.foldedMod q A = y := by
  rw [vm_foldedMod_eq]
  unfold LonelyRunner.foldedMod
  rcases hpm with hpos | hneg
  · have hmodZ : ((A % q : ℕ) : ℤ) = (y : ℤ) := by
      have h1 : (A : ℤ) % (q : ℤ) = (y : ℤ) % (q : ℤ) := hpos
      rw [← Int.natCast_emod, Int.emod_eq_of_lt (by omega) (by omega)] at h1
      exact h1
    have hmod : A % q = y := by exact_mod_cast hmodZ
    rw [hmod, min_eq_left (by omega)]
  · have hmodZ : ((A % q : ℕ) : ℤ) = ((q - y : ℕ) : ℤ) := by
      have h1 : (A : ℤ) ≡ ((q - y : ℕ) : ℤ) [ZMOD (q : ℤ)] := by
        refine hneg.trans (Int.modEq_iff_dvd.mpr ⟨1, ?_⟩)
        have : y ≤ q := by omega
        push_cast [this]; ring
      change (A : ℤ) % (q : ℤ) = ((q - y : ℕ) : ℤ) % (q : ℤ) at h1
      rw [← Int.natCast_emod, Int.emod_eq_of_lt (by omega) (by omega)] at h1
      exact h1
    have hmod : A % q = q - y := by exact_mod_cast hmodZ
    rw [hmod, show q - (q - y) = y by omega, min_eq_right (by omega)]

theorem vm_foldedMod_exists_sign {q A : ℕ} (hq : 0 < q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((SpecVM.foldedMod q A : ℕ) : ℤ) ≡ ε * (A : ℤ) [ZMOD (q : ℤ)] := by
  have heq : SpecVM.foldedMod q A = classOf q (A : ℤ) := by
    rw [vm_foldedMod_eq]
    unfold LonelyRunner.foldedMod classOf
    rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [heq]
  exact exists_sign_classOf_modEq hq (A : ℤ)

theorem vm_foldedMod_eq_one_imp_sign {q A : ℕ} (hq3 : 3 ≤ q)
    (h1 : SpecVM.foldedMod q A = 1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (A : ℤ) ≡ ε [ZMOD (q : ℤ)] := by
  obtain ⟨ε, hε, hmod⟩ := vm_foldedMod_exists_sign (q := q) (A := A) (by omega)
  rw [h1] at hmod
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε, hε, ?_⟩
  have h2 := (hmod.mul_left ε).symm
  push_cast at h2
  rwa [← mul_assoc, hsq, one_mul, mul_one] at h2

/-- Cancellation of folded modular inverses for `symKillSpread`:
if `z = foldedMod q (x * yInv)`, `foldedMod q (y * yInv) = 1`, and `foldedMod q (z * zInv) = 1`,
then `foldedMod q (zInv * x) = y`. -/
theorem foldedMod_inv_cancel {q x y yInv z zInv : ℕ}
    (hq3 : 3 ≤ q) (hy1 : 1 ≤ y) (hy2 : y ≤ (q - 1) / 2)
    (hyInv : SpecVM.foldedMod q (y * yInv) = 1)
    (hz : z = SpecVM.foldedMod q (x * yInv))
    (hzInv : SpecVM.foldedMod q (z * zInv) = 1) :
    SpecVM.foldedMod q (zInv * x) = y := by
  obtain ⟨ε₁, hε₁, hm₁⟩ := vm_foldedMod_exists_sign (q := q) (A := x * yInv) (by omega)
  rw [← hz] at hm₁
  obtain ⟨ε₂, hε₂, hm₂⟩ := vm_foldedMod_eq_one_imp_sign hq3 hyInv
  obtain ⟨ε₃, hε₃, hm₃⟩ := vm_foldedMod_eq_one_imp_sign hq3 hzInv
  have hsq₁ : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hsq₂ : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have hm₁' : ((x * yInv : ℕ) : ℤ) ≡ ε₁ * (z : ℤ) [ZMOD (q : ℤ)] := by
    have h := (hm₁.mul_left ε₁).symm
    rwa [← mul_assoc, hsq₁, one_mul] at h
  -- Compute `(zInv * x) * (y * yInv)` mod `q` in two ways:
  have hlhs : ((zInv * x : ℕ) : ℤ) * ((y * yInv : ℕ) : ℤ) ≡ ((zInv * x : ℕ) : ℤ) * ε₂
    [ZMOD (q : ℤ)] :=
    hm₂.mul_left _
  have hrhs : ((zInv * x : ℕ) : ℤ) * ((y * yInv : ℕ) : ℤ) ≡ (ε₁ * ε₃) * (y : ℤ) [ZMOD (q : ℤ)] := by
    have hrew : ((zInv * x : ℕ) : ℤ) * ((y * yInv : ℕ) : ℤ) =
        (y : ℤ) * ((zInv : ℤ) * ((x * yInv : ℕ) : ℤ)) := by push_cast; ring
    rw [hrew]
    have hstep1 : (y : ℤ) * ((zInv : ℤ) * ((x * yInv : ℕ) : ℤ)) ≡
        (y : ℤ) * ((zInv : ℤ) * (ε₁ * (z : ℤ))) [ZMOD (q : ℤ)] :=
      (hm₁'.mul_left (zInv : ℤ)).mul_left (y : ℤ)
    have hrew2 : (y : ℤ) * ((zInv : ℤ) * (ε₁ * (z : ℤ))) =
        (ε₁ * (y : ℤ)) * ((z * zInv : ℕ) : ℤ) := by push_cast; ring
    rw [hrew2] at hstep1
    refine hstep1.trans ?_
    have hstep2 := hm₃.mul_left (ε₁ * (y : ℤ))
    rwa [show (ε₁ * (y : ℤ)) * ε₃ = (ε₁ * ε₃) * (y : ℤ) by ring] at hstep2
  have hcomb : ((zInv * x : ℕ) : ℤ) * ε₂ ≡ (ε₁ * ε₃) * (y : ℤ) [ZMOD (q : ℤ)] :=
    hlhs.symm.trans hrhs
  have hfin : ((zInv * x : ℕ) : ℤ) ≡ (ε₂ * (ε₁ * ε₃)) * (y : ℤ) [ZMOD (q : ℤ)] := by
    have h := hcomb.mul_left ε₂
    rwa [show ε₂ * (((zInv * x : ℕ) : ℤ) * ε₂) = (ε₂ * ε₂) * ((zInv * x : ℕ) : ℤ) by ring,
      hsq₂, one_mul, ← mul_assoc] at h
  apply vm_foldedMod_of_modEq_pm hq3 hy1 hy2
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl
  all_goals
    simp only [one_mul, mul_one, neg_mul, mul_neg, neg_neg] at hfin
    first | exact Or.inl hfin | exact Or.inr hfin

private theorem powMod_go_spec (q : ℕ) (hq : 1 < q) :
    ∀ (fuel b e acc : ℕ), acc < q → e < 2 ^ fuel →
      powMod.go q fuel b e acc = (acc * b ^ e) % q
  | 0, b, e, acc, hacc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powMod.go, Nat.mod_eq_of_lt hacc]
  | f + 1, b, e, acc, hacc, he => by
    unfold powMod.go
    by_cases he0 : e == 0
    · simp only [he0, ↓reduceIte]
      have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      set acc' := if (e &&& 1) == 1 then (acc * b) % q else acc
      have hacc'_lt : acc' < q := by
        dsimp only [acc']; split_ifs
        · exact Nat.mod_lt _ (by omega)
        · exact hacc
      have he_half : e >>> 1 < 2 ^ f := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        rw [pow_succ'] at he; omega
      rw [powMod_go_spec q hq f ((b * b) % q) (e >>> 1) acc' hacc'_lt he_half]
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hacc'_mod : acc' % q = (acc * b ^ (e % 2)) % q := by
        dsimp only [acc']
        rw [show e &&& 1 = e % 2 by
          rw [show (1 : ℕ) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, pow_one]]
        rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
        · simp [h0, Nat.mod_eq_of_lt hacc]
        · simp [h1]
      have hbb_pow : ((b * b) % q) ^ (e / 2) % q = (b ^ (2 * (e / 2))) % q := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      calc (acc' * ((b * b) % q) ^ (e / 2)) % q
          = ((acc' % q) * (((b * b) % q) ^ (e / 2) % q)) % q := Nat.mul_mod _ _ _
        _ = (((acc * b ^ (e % 2)) % q) * ((b ^ (2 * (e / 2))) % q)) % q := by
            rw [hacc'_mod, hbb_pow]
        _ = (acc * (b ^ (e % 2) * b ^ (2 * (e / 2)))) % q := by
            rw [← Nat.mul_mod, mul_assoc]
        _ = (acc * b ^ e) % q := by
            rw [← pow_add, Nat.mod_add_div]

theorem foldedMod_powMod_inv {q x : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hqhi : q < 65536)
    (hx1 : 1 ≤ x) (hx2 : x ≤ (q - 1) / 2) :
    let fInv := SpecVM.foldedMod q (powMod x (q - 2) q)
    1 ≤ fInv ∧ fInv ≤ (q - 1) / 2 ∧ SpecVM.foldedMod q (x * fInv) = 1 := by
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hpow : powMod x (q - 2) q = (x ^ (q - 2)) % q := by
    unfold powMod
    rw [powMod_go_spec q (by omega) 16 (x % q) (q - 2) 1 (by omega) (by norm_num; omega),
      one_mul, ← Nat.pow_mod]
  set a := powMod x (q - 2) q
  have hxa : (x * a) % q = 1 := by
    have : Fact q.Prime := ⟨hq⟩
    have hne0 : (x : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ x := (ZMod.natCast_eq_zero_iff x q).mp h0
      have := Nat.le_of_dvd hx1 hdvd
      omega
    have hflt : (x : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
    have hsplit : q - 1 = 1 + (q - 2) := by omega
    rw [hsplit, pow_add, pow_one] at hflt
    have hcast : (((x * x ^ (q - 2) : ℕ) : ZMod q)) = ((1 : ℕ) : ZMod q) := by
      simpa using hflt
    have hmod_eq : (x * x ^ (q - 2)) % q = 1 % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod_eq
    rw [hpow, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmod_eq]
  have hnd_a : ¬ q ∣ a := by
    intro hd
    have : (x * a) % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd x)
    omega
  obtain ⟨hf1, hf2⟩ := vm_foldedMod_bounds hq3 hqodd hnd_a
  refine ⟨hf1, hf2, ?_⟩
  rw [vm_foldedMod_eq, vm_foldedMod_eq]
  unfold LonelyRunner.foldedMod
  have ha_lt : a < q := by rw [hpow]; exact Nat.mod_lt _ (by omega)
  rw [Nat.mod_eq_of_lt ha_lt]
  by_cases hle : a ≤ q - a
  · rw [min_eq_left hle, hxa, min_eq_left (by omega)]
  · rw [min_eq_right (by omega : q - a ≤ a)]
    change LonelyRunner.foldedMod q (x * (q - a)) = 1
    rw [foldedMod_mul_sub ha_lt.le]
    unfold LonelyRunner.foldedMod
    rw [hxa, min_eq_left (by omega)]

/-- Direct characterization of `expectedTables K q nt = (eSp, eCov, eInv)`. -/
theorem expectedTables_spec {K q nt : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hnt_eq : nt = (q - 1) / 2) (hnt2 : 2 ≤ nt) (hnt_hi : nt < 255) :
    let (eSp, eCov, eInv) := expectedTables K q nt
    let rowMask := (1 <<< (8 * nt)) - 1
    let fullTime := (1 <<< nt) - 1
    (∀ t, 1 ≤ t → t ≤ nt →
      getSp eSp nt rowMask t =
        packChunks 8 nt (fun j => if isBadClassAt K q (j + 1) t then 1 else 0)) ∧
    (∀ x, 1 ≤ x → x ≤ nt →
      getCov eCov nt fullTime x =
        packChunks 1 nt (fun t0 => if isBadClassAt K q x (t0 + 1) then 1 else 0)) ∧
    (∀ x, 1 ≤ x → x ≤ nt →
      1 ≤ getInv eInv x ∧ getInv eInv x ≤ nt ∧
        SpecVM.foldedMod q (x * getInv eInv x) = 1) := by
  have hqhi : q < 65536 := by omega
  unfold expectedTables
  dsimp only
  have hloopX : ∀ curT : ℕ,
      expectedTables.loopT.loopX q (K + 1) curT nt 0 =
        packChunks 8 nt (fun j => if isBadClassAt K q (j + 1) curT then 1 else 0) := by
    intro curT
    let fX : ℕ → ℕ := fun j => if isBadClassAt K q (j + 1) curT then 1 else 0
    have hgo : ∀ (x acc : ℕ), expectedTables.loopT.loopX q (K + 1) curT x acc =
      countdownOrGo 8 fX x acc := by
      intro x
      induction x with
      | zero => intro acc; rfl
      | succ x' ih =>
        intro acc
        unfold expectedTables.loopT.loopX countdownOrGo
        rw [ih]
        congr 1
        dsimp only [fX]
        unfold isBadClassAt
        rw [← vm_foldedMod_eq]
        by_cases hb : (K + 1) * SpecVM.foldedMod q (curT * (x' + 1)) < q
        · simp [hb]
        · simp [hb]
    rw [hgo nt 0, countdownOrGo_eq_packChunks 8 fX (fun _ => by dsimp [fX]; split_ifs <;> norm_num)
      nt 0 (fun _ _ => Nat.zero_testBit _), add_zero]
  let fT : ℕ → ℕ := fun t0 =>
    packChunks 8 nt (fun j => if isBadClassAt K q (j + 1) (t0 + 1) then 1 else 0)
  have hfT_lt : ∀ t0, fT t0 < 2 ^ (8 * nt) := fun t0 =>
    packChunks_lt_two_pow 8 nt _ (fun _ _ => by split_ifs <;> norm_num)
  have hloopT : expectedTables.loopT q nt (K + 1) nt 0 = packChunks (8 * nt) nt fT := by
    have hgo : ∀ (t acc : ℕ), expectedTables.loopT q nt (K + 1) t acc = countdownOrGo (8 * nt) fT
      t acc := by
      intro t
      induction t with
      | zero => intro acc; rfl
      | succ t' ih =>
        intro acc
        unfold expectedTables.loopT countdownOrGo
        rw [ih, hloopX (t' + 1)]
    rw [hgo nt 0, countdownOrGo_eq_packChunks (8 * nt) fT hfT_lt nt 0 (fun _ _ =>
      Nat.zero_testBit _),
      add_zero]
  have hloopTc : ∀ curX : ℕ,
      expectedTables.loopXI.loopTc q (K + 1) curX nt 0 =
        packChunks 1 nt (fun t0 => if isBadClassAt K q curX (t0 + 1) then 1 else 0) := by
    intro curX
    let fTc : ℕ → ℕ := fun t0 => if isBadClassAt K q curX (t0 + 1) then 1 else 0
    have hgo : ∀ (t acc : ℕ), expectedTables.loopXI.loopTc q (K + 1) curX t acc =
      countdownOrGo 1 fTc t acc := by
      intro t
      induction t with
      | zero => intro acc; rfl
      | succ t' ih =>
        intro acc
        unfold expectedTables.loopXI.loopTc countdownOrGo
        rw [ih]
        congr 1
        dsimp only [fTc]
        unfold isBadClassAt
        rw [← vm_foldedMod_eq]
        by_cases hb : (K + 1) * SpecVM.foldedMod q ((t' + 1) * curX) < q
        · simp [hb]
        · simp [hb]
    rw [hgo nt 0, countdownOrGo_eq_packChunks 1 fTc (fun _ => by dsimp [fTc]; split_ifs <;>
      norm_num)
      nt 0 (fun _ _ => Nat.zero_testBit _), add_zero]
  let fCov : ℕ → ℕ := fun x0 =>
    packChunks 1 nt (fun t0 => if isBadClassAt K q (x0 + 1) (t0 + 1) then 1 else 0)
  let fInv : ℕ → ℕ := fun x0 => SpecVM.foldedMod q (powMod (x0 + 1) (q - 2) q)
  have hfCov_lt : ∀ x0, fCov x0 < 2 ^ nt := by
    intro x0
    let g0 : ℕ → ℕ := fun t0 => if isBadClassAt K q (x0 + 1) (t0 + 1) then 1 else 0
    have h := packChunks_lt_two_pow 1 nt g0 (fun t0 _ => by dsimp [g0]; split_ifs <;> norm_num)
    simpa [fCov, g0] using h
  have hfInv_lt : ∀ x0, fInv x0 < 2 ^ 16 := fun x0 => by
    dsimp only [fInv]
    rw [vm_foldedMod_eq]
    unfold LonelyRunner.foldedMod
    have : powMod (x0 + 1) (q - 2) q % q < q := Nat.mod_lt _ hq.pos
    have : min (powMod (x0 + 1) (q - 2) q % q) (q - powMod (x0 + 1) (q - 2) q % q) < q :=
      lt_of_le_of_lt (min_le_left _ _) this
    omega
  have hloopXI : ∀ (x cAcc iAcc : ℕ),
      expectedTables.loopXI q nt (K + 1) x cAcc iAcc =
        (countdownOrGo nt fCov x cAcc, countdownOrGo 16 fInv x iAcc) := by
    intro x
    induction x with
    | zero => intro cAcc iAcc; rfl
    | succ x' ih =>
      intro cAcc iAcc
      unfold expectedTables.loopXI countdownOrGo
      dsimp only
      rw [hloopTc (x' + 1), ih]
  rw [hloopXI nt 0 0, hloopT,
    countdownOrGo_eq_packChunks nt fCov hfCov_lt nt 0 (fun _ _ => Nat.zero_testBit _),
    countdownOrGo_eq_packChunks 16 fInv hfInv_lt nt 0 (fun _ _ => Nat.zero_testBit _),
    add_zero, add_zero]
  refine ⟨fun t ht1 ht2 => ?_, fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · unfold getSp
    have hex := extract_packChunks (8 * nt) nt fT (fun i _ => hfT_lt i) (t - 1) (by omega)
    dsimp only [fT] at hex
    rw [show t - 1 + 1 = t by omega] at hex
    exact hex
  · unfold getCov
    have hex := extract_packChunks nt nt fCov (fun i _ => hfCov_lt i) (x - 1) (by omega)
    dsimp only [fCov] at hex
    rw [show x - 1 + 1 = x by omega] at hex
    exact hex
  · unfold getInv
    have hex := extract_packChunks 16 nt fInv (fun i _ => hfInv_lt i) (x - 1) (by omega)
    rw [show ((1 <<< 16) - 1 : ℕ) = 65535 by rfl] at hex
    rw [hex]
    dsimp only [fInv]
    rw [show x - 1 + 1 = x by omega, hnt_eq]
    exact foldedMod_powMod_inv hq hq3 hqhi hx1 (by omega)

theorem mkSpread_eq_packBytes (nt : ℕ) :
    LaneFarkasVM.mkSpread nt 0 = packChunks 8 nt (fun _ => 1) := by
  have hgo : ∀ (j acc : ℕ), LaneFarkasVM.mkSpread j acc = countdownOrGo 8 (fun _ => 1) j acc := by
    intro j
    induction j with
    | zero => intro acc; rfl
    | succ j' ih => intro acc; unfold LaneFarkasVM.mkSpread countdownOrGo; rw [ih]
  rw [hgo nt 0, countdownOrGo_eq_packChunks 8 (fun _ => 1) (fun _ => by norm_num)
    nt 0 (fun _ _ => Nat.zero_testBit _), add_zero]

theorem mkEven_eq_packChunks (M : ℕ) :
    LaneFarkasVM.mkEven M 0 = packChunks 16 M (fun _ => 255) := by
  have hgo : ∀ (m acc : ℕ), LaneFarkasVM.mkEven m acc = countdownOrGo 16 (fun _ => 255) m acc := by
    intro m
    induction m with
    | zero => intro acc; rfl
    | succ m' ih => intro acc; unfold LaneFarkasVM.mkEven countdownOrGo; rw [ih]
  rw [hgo M 0, countdownOrGo_eq_packChunks 16 (fun _ => 255) (fun _ => by norm_num)
    M 0 (fun _ _ => Nat.zero_testBit _), add_zero]

/-! ### `mkPatO` and `dFastPat` Bit Characterization -/

private theorem dRepMask2_eq (L mask : ℕ) : dRepMask 2 L mask = mask ||| (mask <<< L) := by
  simp [dRepMask]

private theorem dFastPat_lt : ∀ (m j : ℕ), dFastPat m j 1 < 2 ^ (2 ^ m)
  | 0, _ => by simp [dFastPat]
  | m + 1, j => by
    unfold dFastPat
    rw [Nat.one_shiftLeft]
    split_ifs with hlt heq
    · rw [dRepMask2_eq]
      have ih := dFastPat_lt m j
      rw [pow_succ']
      apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega))
      · rw [Nat.shiftLeft_eq]
        calc dFastPat m j 1 * 2 ^ 2 ^ m
            < 2 ^ 2 ^ m * 2 ^ 2 ^ m := Nat.mul_lt_mul_of_pos_right ih (by positivity)
          _ = 2 ^ (2 * 2 ^ m) := by rw [← pow_add]; congr 1; omega
    · unfold dBlockMask
      rw [one_mul, Nat.shiftLeft_eq, Nat.one_shiftLeft, pow_succ']
      calc (2 ^ 2 ^ m - 1) * 2 ^ 2 ^ m
          < 2 ^ 2 ^ m * 2 ^ 2 ^ m :=
            Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by norm_num)) (by positivity)
        _ = 2 ^ (2 * 2 ^ m) := by rw [← pow_add]; congr 1; omega
    · positivity

theorem testBit_dFastPat : ∀ (m j δ : ℕ), j < m → δ < 2 ^ m →
    Nat.testBit (dFastPat m j 1) δ = Nat.testBit δ j
  | 0, _, _, hj, _ => by omega
  | m + 1, j, δ, hj, hδ => by
    unfold dFastPat
    rw [Nat.one_shiftLeft]
    by_cases hjm : j < m
    · simp only [hjm, ↓reduceIte]
      rw [dRepMask2_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hM_lt := dFastPat_lt m j
      by_cases hhi : δ < 2 ^ m
      · have hge_f : decide (2 ^ m ≤ δ) = false := decide_eq_false (by omega)
        rw [hge_f, Bool.false_and, Bool.or_false, testBit_dFastPat m j δ hjm hhi]
      · have hge : 2 ^ m ≤ δ := by omega
        have hsub_lt : δ - 2 ^ m < 2 ^ m := by rw [pow_succ'] at hδ; omega
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hM_lt (Nat.pow_le_pow_right (by norm_num) hge)),
          Bool.false_or, decide_eq_true hge, Bool.true_and,
          testBit_dFastPat m j (δ - 2 ^ m) hjm hsub_lt]
        have hmod : (δ - 2 ^ m) % 2 ^ m = δ % 2 ^ m := by
          have : δ = (δ - 2 ^ m) + 2 ^ m * 1 := by omega
          conv_rhs => rw [this, Nat.add_mul_mod_self_left]
        have h1 : Nat.testBit (δ - 2 ^ m) j = Nat.testBit ((δ - 2 ^ m) % 2 ^ m) j := by
          rw [Nat.testBit_mod_two_pow]; simp [hjm]
        have h2 : Nat.testBit δ j = Nat.testBit (δ % 2 ^ m) j := by
          rw [Nat.testBit_mod_two_pow]; simp [hjm]
        rw [h1, h2, hmod]
    · have heq : j = m := by omega
      subst heq
      simp only [lt_irrefl, ↓reduceIte, beq_self_eq_true, dBlockMask, one_mul,
        Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hhi : δ < 2 ^ j
      · have h1 : decide (2 ^ j ≤ δ) = false := decide_eq_false (by omega)
        rw [h1, Bool.false_and, Nat.testBit_lt_two_pow hhi]
      · have hge : 2 ^ j ≤ δ := by omega
        have hsub_lt : δ - 2 ^ j < 2 ^ j := by rw [pow_succ'] at hδ; omega
        rw [decide_eq_true hge, decide_eq_true hsub_lt]
        have hdiv : δ / 2 ^ j = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ'] at hδ; omega)
        symm
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rfl

theorem mkPatO_spec (K : ℕ) :
    (mkPatO K).length = K ∧
    ∀ (m : ℕ) (hm : m < (mkPatO K).length) (δ : ℕ), δ < 2 ^ K →
      Nat.testBit ((mkPatO K)[m]) δ = Nat.testBit δ m := by
  have hgo : ∀ (rem base : ℕ),
      (mkPatO.go K rem base).length = rem ∧
      ∀ (m : ℕ) (hm : m < (mkPatO.go K rem base).length),
        (mkPatO.go K rem base)[m] = dFastPat K (base + m) 1 := by
    intro rem
    induction rem with
    | zero => intro base; simp [mkPatO.go]
    | succ r ih =>
      intro base
      simp only [mkPatO.go, List.length_cons]
      refine ⟨by rw [(ih (base + 1)).1], fun m hm => ?_⟩
      cases m with
      | zero => simp
      | succ m' =>
        simp only [List.getElem_cons_succ]
        rw [(ih (base + 1)).2 m' (by simpa using hm)]
        congr 1; omega
  unfold mkPatO
  obtain ⟨hlen, hget⟩ := hgo K 0
  refine ⟨hlen, fun m hm δ hδ => ?_⟩
  rw [hget m hm, zero_add]
  exact testBit_dFastPat K m δ (by omega) hδ

/-! ## §3  Inline Dyadic Stack Soundness (`DFrameRealized` & `stepDyadicRecord`) -/

/-- Lift index `δ₀ < 2^K` of integer vector `x : Fin K → ℤ` from `N` to `2 * N`. -/
noncomputable def liftIndex (K N : ℕ) (x : Fin K → ℤ) : ℕ :=
  Sieve567.bitsToNat (List.ofFn (fun j : Fin K => decide ((N : ℤ) ≤ x j % ((2 * N : ℕ) : ℤ))))

theorem liftIndex_lt (K N : ℕ) (x : Fin K → ℤ) : liftIndex K N x < 2 ^ K := by
  unfold liftIndex
  simpa using Sieve567.bitsToNat_lt (List.ofFn (fun j : Fin K => decide ((N : ℤ) ≤ x j % ((2 * N :
    ℕ) : ℤ))))

theorem testBit_liftIndex (K N : ℕ) (x : Fin K → ℤ) (j : Fin K) :
    Nat.testBit (liftIndex K N x) j.val = decide ((N : ℤ) ≤ x j % ((2 * N : ℕ) : ℤ)) := by
  unfold liftIndex
  rw [Sieve567.testBit_bitsToNat, List.getD_eq_getElem _ _ (by simp)]
  simp

theorem liftIndex_modEq {K N : ℕ} (hN : 0 < N) {w : List ℕ} (_hlen : w.length = K)
    (hlt : ∀ m (hm : m < w.length), w[m] < N)
    {x : Fin K → ℤ} (hx : ∀ j : Fin K, x j ≡ (w.getD j.val 0 : ℤ) [ZMOD (N : ℤ)]) :
    ∀ j : Fin K, ∀ (hj : j.val < w.length),
      x j ≡ ((w[j.val] + N * (if Nat.testBit (liftIndex K N x) j.val then 1 else 0) : ℕ) : ℤ)
        [ZMOD ((2 * N : ℕ) : ℤ)] := by
  intro j hj
  have h2NZ : (0 : ℤ) < ((2 * N : ℕ) : ℤ) := by push_cast; omega
  set r₁ : ℤ := x j % ((2 * N : ℕ) : ℤ) with hr₁
  have hr₁_lo : 0 ≤ r₁ := Int.emod_nonneg _ h2NZ.ne'
  have hr₁_hi : r₁ < 2 * (N : ℤ) := by
    have := Int.emod_lt_of_pos (x j) h2NZ; push_cast at this; exact this
  have hwlt : w[j.val] < N := hlt j.val hj
  have hr₁N : r₁ ≡ (w[j.val] : ℤ) [ZMOD (N : ℤ)] := by
    have h1 : r₁ ≡ x j [ZMOD ((2 * N : ℕ) : ℤ)] := Int.emod_emod (x j) _
    have h2 : r₁ ≡ x j [ZMOD (N : ℤ)] := Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ h1
    have h3 := hx j
    rw [List.getD_eq_getElem _ _ hj] at h3
    exact h2.trans h3
  have hval : r₁ = ((w[j.val] + N * (if Nat.testBit (liftIndex K N x) j.val then 1 else 0) : ℕ) :
    ℤ) := by
    rw [testBit_liftIndex]
    by_cases hge : (N : ℤ) ≤ r₁
    · rw [decide_eq_true hge]
      simp only [↓reduceIte, mul_one]
      push_cast
      have h4 : (r₁ - (N : ℤ)) % (N : ℤ) = (w[j.val] : ℤ) % (N : ℤ) := by
        rw [Int.sub_emod_right]; exact hr₁N
      rw [Int.emod_eq_of_lt (by linarith) (by linarith),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hwlt)] at h4
      linarith
    · rw [decide_eq_false hge]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      unfold Int.ModEq at hr₁N
      rw [Int.emod_eq_of_lt hr₁_lo (by omega),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hwlt)] at hr₁N
      exact hr₁N
  change x j % _ = _ % _
  rw [← hr₁, hval, Int.emod_eq_of_lt (by positivity)]
  rw [← hval]; exact hr₁_hi.trans_le (by push_cast; linarith)

/-- Realizability of a `DFrame` (`⟨e, w⟩`), parameterized by already-refuted lift mask `dCov`. -/
def DFrameRealizedAt (K q : ℕ) (df : DFrame) (dCov : ℕ) : Prop :=
  df.w.length = K ∧
  (∀ m (hm : m < df.w.length), df.w[m] < 2 ^ df.e * q) ∧
  ∃ x : Fin K → ℤ,
    (∀ j : Fin K, x j ≡ (df.w.getD j.val 0 : ℤ) [ZMOD ((2 ^ df.e * q : ℕ) : ℤ)]) ∧
    (∀ M, 0 < M → WitnessFree K M x) ∧
    (¬ ∀ j : Fin K, (2 : ℤ) ∣ x j) ∧
    (∀ j₀ : Fin K, ¬ ∀ j : Fin K, j ≠ j₀ → (2 : ℤ) ∣ x j) ∧
    Nat.testBit dCov (liftIndex K (2 ^ df.e * q) x) = false

/-- Asserts a realizable dyadic frame before any witnesses are consumed. -/
def DFrameRealized (K q : ℕ) (df : DFrame) : Prop :=
  DFrameRealizedAt K q df 0

/-- Asserts a realizable pending lift in the dyadic search stack. -/
def DStackRealized (K q : ℕ) (dCov : ℕ) : List DFrame → Prop
  | [] => False
  | df :: dRest => DFrameRealizedAt K q df dCov ∨ ∃ df' ∈ dRest, DFrameRealized K q df'

theorem dStackRealized_zero_iff (K q : ℕ) (dStack : List DFrame) :
    DStackRealized K q 0 dStack ↔ ∃ df ∈ dStack, DFrameRealized K q df := by
  cases dStack with
  | nil => simp [DStackRealized]
  | cons df dRest =>
    simp only [DStackRealized, DFrameRealized, List.mem_cons, exists_eq_or_imp]

theorem testBit_dKillMaskAux_imp {K M2 N full2K T δ : ℕ}
    (hfull : full2K = (1 <<< (1 <<< K)) - 1) (hδ : δ < 2 ^ K) :
    ∀ (ws ps : List ℕ) (j0 acc : ℕ),
      ws.length = ps.length →
      (∀ m (hm : m < ps.length), Nat.testBit (ps[m]) δ = Nat.testBit δ (j0 + m)) →
      Nat.testBit (dKillMaskAux K M2 N full2K T ws ps acc) δ = true →
      Nat.testBit acc δ = true ∧
        ∀ m (hm : m < ws.length),
          ¬ ((K + 1) * SpecVM.foldedMod M2
              (T * (ws[m] + N * (if Nat.testBit δ (j0 + m) then 1 else 0))) < M2) := by
  intro ws
  induction ws with
  | nil =>
    intro ps j0 acc hlen _ ht
    cases ps with
    | nil => exact ⟨ht, fun _ hm => by simp at hm⟩
    | cons _ _ => simp at hlen
  | cons a ws ih =>
    intro ps j0 acc hlen hps ht
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      unfold dKillMaskAux at ht
      dsimp only at ht
      set b0 := (K + 1) * SpecVM.foldedMod M2 (T * a) < M2
      set b1 := (K + 1) * SpecVM.foldedMod M2 (T * (a + N)) < M2
      set cur := (if b0 then 0 else full2K ^^^ p) ||| (if b1 then 0 else p)
      by_cases hcur0 : (cur == 0) = true
      · rw [hcur0] at ht; simp at ht
      · have hcurf : (cur == 0) = false := Bool.eq_false_iff.mpr hcur0
        rw [hcurf] at ht
        simp only [Bool.false_eq_true, ↓reduceIte, letNat_eq] at ht
        obtain ⟨hacc_cur, htail⟩ := ih ps (j0 + 1) (acc &&& cur)
          (by simpa using hlen)
          (fun m hm => by
            have := hps (m + 1) (by simpa using hm)
            simpa [show j0 + (m + 1) = j0 + 1 + m by omega] using this)
          ht
        rw [Nat.testBit_and, Bool.and_eq_true] at hacc_cur
        refine ⟨hacc_cur.1, fun m hm => ?_⟩
        cases m with
        | zero =>
          simp only [List.getElem_cons_zero, add_zero]
          have hcur := hacc_cur.2
          have hpδ : Nat.testBit p δ = Nat.testBit δ j0 := by
            have := hps 0 (by simp)
            simpa using this
          have hfδ : Nat.testBit full2K δ = true := by
            rw [hfull, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true hδ
          dsimp only [cur] at hcur
          rw [Nat.testBit_or] at hcur
          by_cases hb : Nat.testBit δ j0 = true
          · simp only [hb, ↓reduceIte, mul_one]
            intro hlt1
            have hb1_t : b1 := hlt1
            have hm1_0 : Nat.testBit (if b1 then 0 else p) δ = false := by simp [hb1_t]
            rw [hm1_0, Bool.or_false] at hcur
            by_cases hb0_t : b0
            · simp [hb0_t] at hcur
            · simp [hb0_t, Nat.testBit_xor, hfδ, hpδ, hb] at hcur
          · have hbf : Nat.testBit δ j0 = false := Bool.eq_false_iff.mpr hb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
            intro hlt0
            have hb0_t : b0 := hlt0
            have hm0_0 : Nat.testBit (if b0 then 0 else full2K ^^^ p) δ = false := by simp [hb0_t]
            rw [hm0_0, Bool.false_or] at hcur
            by_cases hb1_t : b1
            · simp [hb1_t] at hcur
            · simp [hb1_t, hpδ, hbf] at hcur
        | succ m' =>
          have := htail m' (by simpa using hm)
          simpa [show j0 + (m' + 1) = j0 + 1 + m' by omega] using this

private theorem testBit_parityBits :
    ∀ (w : List ℕ) (base k : ℕ),
      Nat.testBit (parityBits w base) k =
        if h : base ≤ k ∧ k < base + w.length then
          decide (w[k - base]'(by omega) % 2 = 1)
        else false
  | [], base, k => by
    simp only [parityBits, Nat.zero_testBit, List.length_nil, add_zero]
    split_ifs with h
    · omega
    · rfl
  | a :: ws, base, k => by
    unfold parityBits
    rw [Nat.testBit_or, testBit_parityBits ws (base + 1) k]
    by_cases hk_eq : k = base
    · subst hk_eq
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + ws.length) := by omega
      have hin : k ≤ k ∧ k < k + (a :: ws).length := by simp
      simp only [hnot, hin, ↓reduceDIte, Bool.or_false, Nat.sub_self, List.getElem_cons_zero]
      by_cases ha : a % 2 = 1
      · simp [ha, Nat.one_shiftLeft]
      · have hne : (a % 2 == 1) = false := beq_eq_false_iff_ne.mpr ha
        simp [hne, ha]
    · have hleft : Nat.testBit (if a % 2 == 1 then 1 <<< base else 0) k = false := by
        split_ifs
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk_eq)
        · simp
      rw [hleft, Bool.false_or]
      by_cases hin : base + 1 ≤ k ∧ k < base + 1 + ws.length
      · have hin2 : base ≤ k ∧ k < base + (a :: ws).length := by simp; omega
        have hidx : k - base = (k - (base + 1)) + 1 := by omega
        simp only [hin, hin2, hidx, List.getElem_cons_succ]
      · have hnot2 : ¬ (base ≤ k ∧ k < base + (a :: ws).length) := by simp; omega
        simp only [hin, hnot2, ↓reduceDIte]

private theorem testBit_odd1Neighbors_imp (δev : ℕ) :
    ∀ (r base δ : ℕ),
      Nat.testBit (odd1Neighbors δev r base) δ = true →
      ∃ j, base ≤ j ∧ j < base + r ∧ δ = (δev ^^^ (1 <<< j))
  | 0, _, _, ht => by simp [odd1Neighbors] at ht
  | r + 1, base, δ, ht => by
    unfold odd1Neighbors at ht
    rw [Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h1
      exact ⟨base, le_refl base, by omega, h1.symm⟩
    · obtain ⟨j, hj1, hj2, hjeq⟩ := testBit_odd1Neighbors_imp δev r (base + 1) δ h2
      exact ⟨j, by omega, by omega, hjeq⟩

private theorem vm_childOf_length (N δ : ℕ) :
    ∀ (w : List ℕ) (base : ℕ), (SpecVM.childOf N δ w base).length = w.length
  | [], _ => rfl
  | _ :: ws, base => by simp [SpecVM.childOf, vm_childOf_length N δ ws (base + 1)]

private theorem vm_childOf_getElem (N δ : ℕ) :
    ∀ (w : List ℕ) (base m : ℕ) (hm : m < w.length),
      (SpecVM.childOf N δ w base)[m]'(by rw [vm_childOf_length]; exact hm) =
        w[m] + N * (if Nat.testBit δ (base + m) then 1 else 0)
  | [], _, _, hm => by simp at hm
  | a :: ws, base, m, hm => by
    cases m with
    | zero =>
      simp only [SpecVM.childOf, List.getElem_cons_zero, add_zero, shift_and_one_beq]
    | succ m' =>
      simp only [SpecVM.childOf, List.getElem_cons_succ]
      rw [vm_childOf_getElem N δ ws (base + 1) m' (by simpa using hm),
        show base + 1 + m' = base + (m' + 1) by omega]

private theorem pushRemChildren_spec (e1 N : ℕ) (w : List ℕ) :
    ∀ (fuel rem : ℕ) (acc out : List DFrame),
      pushRemChildren e1 N w fuel rem acc = some out →
      (∀ df ∈ acc, df ∈ out) ∧
      (∀ δ₀, Nat.testBit rem δ₀ = true → ⟨e1, SpecVM.childOf N δ₀ w 0⟩ ∈ out) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem acc out h
    unfold pushRemChildren at h
    by_cases hrem0 : (rem == 0) = true
    · rw [hrem0] at h; simp only [↓reduceIte] at h
      injection h with hout; subst hout
      have hr : rem = 0 := beq_iff_eq.mp hrem0; subst hr
      exact ⟨fun _ hd => hd, fun _ hbit => by simp at hbit⟩
    · have hremf : (rem == 0) = false := Bool.eq_false_iff.mpr hrem0
      rw [hremf] at h; simp at h
  | succ fuel ih =>
    intro rem acc out h
    unfold pushRemChildren at h
    by_cases hrem0 : (rem == 0) = true
    · rw [hrem0] at h; simp only [↓reduceIte] at h
      injection h with hout; subst hout
      have hr : rem = 0 := beq_iff_eq.mp hrem0; subst hr
      exact ⟨fun _ hd => hd, fun _ hbit => by simp at hbit⟩
    · have hremf : (rem == 0) = false := Bool.eq_false_iff.mpr hrem0
      rw [hremf] at h; simp only [Bool.false_eq_true, ↓reduceIte, letNat_eq, letList_eq] at h
      set b := Nat.log2 rem
      obtain ⟨hsub, hbits⟩ := ih (rem ^^^ (1 <<< b))
        (⟨e1, SpecVM.childOf N b w 0⟩ :: acc) out h
      refine ⟨fun df hdf => hsub df (List.mem_cons_of_mem _ hdf), fun δ₀ hbit => ?_⟩
      by_cases hdb : δ₀ = b
      · subst hdb
        exact hsub _ (List.mem_cons_self ..)
      · apply hbits δ₀
        rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow,
          decide_eq_false (Ne.symm hdb), hbit]
        rfl

/-- One-step soundness of `stepDyadicRecord` on `DStackRealized`. -/
theorem stepDyadicRecord_sound {K q full2K : ℕ} (hq : 0 < q) (hqodd : q % 2 = 1)
    (hfull2K : full2K = (1 <<< (1 <<< K)) - 1)
    {patO : List ℕ} (hpatO : patO = mkPatO K)
    {e : ℕ} {w : List ℕ} {dRest dStack' : List DFrame} {rec64 dCov dCov' : ℕ}
    (hstep : stepDyadicRecord K q full2K patO e w dRest rec64 dCov = some (dCov', dStack'))
    (hreal : DStackRealized K q dCov (⟨e, w⟩ :: dRest)) :
    DStackRealized K q dCov' dStack' := by
  unfold stepDyadicRecord at hstep
  dsimp only at hstep
  simp only [letNat_eq] at hstep
  set hasMore := ((rec64 >>> 3) &&& 1) == 1
  set t1 := (rec64 >>> 4) &&& 16383
  set t2 := (rec64 >>> 18) &&& 16383
  set t3 := (rec64 >>> 32) &&& 16383
  set t4 := (rec64 >>> 46) &&& 16383
  set N := (1 <<< e) * q
  set dCov1 := add4DWits K (2 * N) N full2K w patO t1 t2 t3 t4 dCov
  rcases hreal with hhead | ⟨df', hdf'_mem, hdf'_real⟩
  · obtain ⟨hwlen, hwlt, x, hx, hWF, hoddx, hodd1x, hcov_false⟩ := hhead
    dsimp only at hwlen hwlt hx hcov_false
    have hN_eq : N = 2 ^ e * q := by dsimp [N]; rw [Nat.one_shiftLeft]
    have hN_pos : 0 < 2 ^ e * q := Nat.mul_pos (by positivity) hq
    set δ₀ := liftIndex K (2 ^ e * q) x
    have hδ₀_lt : δ₀ < 2 ^ K := liftIndex_lt K (2 ^ e * q) x
    have hchild_mod : ∀ j : Fin K, ∀ (hj : j.val < w.length),
        x j ≡ ((w[j.val] + N * (if Nat.testBit δ₀ j.val then 1 else 0) : ℕ) : ℤ)
          [ZMOD ((2 * N : ℕ) : ℤ)] := by
      dsimp only [δ₀]
      rw [hN_eq]
      exact liftIndex_modEq hN_pos hwlen hwlt hx
    obtain ⟨hpat_len, hpat_bit⟩ := mkPatO_spec K
    have haddDWit_false : ∀ (T cov : ℕ),
        Nat.testBit cov δ₀ = false →
        Nat.testBit (addDWit K (2 * N) N full2K w patO T cov) δ₀ = false := by
      intro T cov hcf
      unfold addDWit
      split_ifs with hT0
      · exact hcf
      · rw [Nat.testBit_or, hcf, Bool.false_or]
        cases htb : Nat.testBit (dKillMaskAux K (2 * N) N full2K T w patO full2K) δ₀ with
        | false => rfl
        | true =>
          exfalso
          rw [hpatO] at htb
          obtain ⟨_, hgood⟩ := testBit_dKillMaskAux_imp hfull2K hδ₀_lt w (mkPatO K) 0 full2K
            (by rw [hwlen, hpat_len])
            (fun m hm => by simpa using hpat_bit m hm δ₀ hδ₀_lt)
            htb
          obtain ⟨j, hbad⟩ := hWF (2 * N) (by omega) (T : ℤ)
          have hjl : j.val < w.length := by rw [hwlen]; exact j.isLt
          have hisBad := Sieve567.isBad_eq_true_of_badAt (by omega : 0 < 2 * N)
            (hchild_mod j hjl) hbad
          unfold Sieve567.isBad Sieve567.clsN at hisBad
          rw [decide_eq_true_eq] at hisBad
          have hfold_eq : SpecVM.foldedMod (2 * N)
              (T * (w[j.val] + N * (if Nat.testBit δ₀ (0 + j.val) then 1 else 0))) =
              min ((T * (w[j.val] + N * (if Nat.testBit δ₀ j.val then 1 else 0))) % (2 * N))
                (2 * N - (T * (w[j.val] + N * (if Nat.testBit δ₀ j.val then 1 else 0))) % (2 * N))
                  := by
            rw [zero_add, vm_foldedMod_eq]; rfl
          exact hgood j.val hjl (by rw [hfold_eq]; exact hisBad)
    have hdCov1_false : Nat.testBit dCov1 δ₀ = false := by
      dsimp only [dCov1, add4DWits]
      simp only [letNat_eq]
      exact haddDWit_false t4 _ (haddDWit_false t3 _ (haddDWit_false t2 _ (haddDWit_false t1 _
        hcov_false)))
    by_cases hmore : hasMore = true
    · simp only [hmore, ↓reduceIte] at hstep
      injection hstep with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact Or.inl ⟨hwlen, hwlt, x, hx, hWF, hoddx, hodd1x, hdCov1_false⟩
    · have hmoref : hasMore = false := Bool.eq_false_iff.mpr hmore
      simp only [hmoref, Bool.false_eq_true, ↓reduceIte] at hstep
      have hfree_false : Nat.testBit (freeEvenOdd1Mask K e w) δ₀ = false := by
        unfold freeEvenOdd1Mask
        by_cases he0 : (e == 0) = true
        · simp only [he0, ↓reduceIte]
          have he_eq : e = 0 := beq_iff_eq.mp he0
          subst he_eq
          have hN_q : N = q := by dsimp [N]; simp
          set δev := parityBits w 0
          have h2_dvd_iff : ∀ j : Fin K,
              ((2 : ℤ) ∣ x j) ↔ Nat.testBit δ₀ j.val = Nat.testBit δev j.val := by
            intro j
            have hjl : j.val < w.length := by rw [hwlen]; exact j.isLt
            set cNat : ℕ := w[j.val] + q * (if Nat.testBit δ₀ j.val then 1 else 0)
            have hmod2 : x j ≡ (cNat : ℤ) [ZMOD ((2 : ℕ) : ℤ)] := by
              have h2q := hchild_mod j hjl
              rw [hN_q] at h2q
              exact Int.ModEq.of_dvd ⟨(q : ℤ), by push_cast; ring⟩ h2q
            have hpar : Nat.testBit δev j.val = decide (w[j.val] % 2 = 1) := by
              dsimp only [δev]
              rw [testBit_parityBits w 0 j.val]
              simp [hjl]
            rw [hpar]
            have hdvd_eq : ((2 : ℤ) ∣ x j) ↔ 2 ∣ cNat :=
              (Int.ModEq.dvd_iff hmod2).trans Int.natCast_dvd_natCast
            rw [hdvd_eq, Nat.dvd_iff_mod_eq_zero]
            have hnat_mod : cNat % 2 = (w[j.val] % 2 + (if Nat.testBit δ₀ j.val then 1 else 0)) %
              2 := by
              dsimp only [cNat]
              split_ifs <;> omega
            rw [hnat_mod]
            rcases Nat.mod_two_eq_zero_or_one (w[j.val]) with hw | hw <;>
              rcases Bool.eq_false_or_eq_true (Nat.testBit δ₀ j.val) with hb | hb <;>
              simp [hw, hb]
          cases hftb : Nat.testBit ((1 <<< δev) ||| odd1Neighbors δev K 0) δ₀ with
          | false => rfl
          | true =>
            exfalso
            rw [Nat.testBit_or, Bool.or_eq_true] at hftb
            rcases hftb with hev_bit | hodd1_bit
            · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hev_bit
              apply hoddx
              intro j
              rw [h2_dvd_iff j, hev_bit]
            · obtain ⟨j₀, _, hj₀_lt, hδ_eq⟩ := testBit_odd1Neighbors_imp δev K 0 δ₀ hodd1_bit
              rw [zero_add] at hj₀_lt
              apply hodd1x ⟨j₀, hj₀_lt⟩
              intro j hj_ne
              rw [h2_dvd_iff j, hδ_eq, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow,
                decide_eq_false (fun h => hj_ne (Fin.ext h.symm)), Bool.xor_false]
        · have he0f : (e == 0) = false := Bool.eq_false_iff.mpr he0
          simp [he0f]
      set rem := full2K &&& (full2K ^^^ (dCov1 ||| freeEvenOdd1Mask K e w))
      have hrem_bit : Nat.testBit rem δ₀ = true := by
        dsimp only [rem]
        have hfδ : Nat.testBit full2K δ₀ = true := by
          rw [hfull2K, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true hδ₀_lt
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, hfδ, hdCov1_false, hfree_false]
        rfl
      have hrem_ne0 : (rem == 0) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro h0; rw [h0] at hrem_bit; simp at hrem_bit
      rw [hrem_ne0] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases he13 : e < 13
      · simp only [he13, ↓reduceIte] at hstep
        cases hpush : pushRemChildren (e + 1) N w 128 rem dRest with
        | none => rw [hpush] at hstep; simp at hstep
        | some dOut =>
          rw [hpush] at hstep
          injection hstep with hpair
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          rw [dStackRealized_zero_iff]
          obtain ⟨_, hmem_child⟩ := pushRemChildren_spec (e + 1) N w 128 rem dRest dOut hpush
          refine ⟨⟨e + 1, SpecVM.childOf N δ₀ w 0⟩, hmem_child δ₀ hrem_bit, ?_⟩
          have hclen := vm_childOf_length N δ₀ w 0
          have h2N_eq : 2 ^ (e + 1) * q = 2 * N := by rw [hN_eq, pow_succ']; ring
          refine ⟨by dsimp; rw [hclen, hwlen], ?_, x, ?_, hWF, hoddx, hodd1x, Nat.zero_testBit _⟩
          · intro m hm
            dsimp only at hm ⊢
            have hmw : m < w.length := by rw [hclen] at hm; exact hm
            rw [vm_childOf_getElem N δ₀ w 0 m hmw, zero_add, h2N_eq]
            have hwm_lt : w[m] < N := by rw [hN_eq]; exact hwlt m hmw
            split_ifs <;> omega
          · intro j
            dsimp only
            have hjl : j.val < w.length := by rw [hwlen]; exact j.isLt
            rw [List.getD_eq_getElem _ _ (by rw [hclen]; exact hjl),
              vm_childOf_getElem N δ₀ w 0 j.val hjl, zero_add, h2N_eq]
            exact hchild_mod j hjl
      · simp [he13] at hstep
  · by_cases hmore : hasMore = true
    · simp only [hmore, ↓reduceIte] at hstep
      injection hstep with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact Or.inr ⟨df', hdf'_mem, hdf'_real⟩
    · have hmoref : hasMore = false := Bool.eq_false_iff.mpr hmore
      simp only [hmoref, Bool.false_eq_true, ↓reduceIte] at hstep
      set rem := full2K &&& (full2K ^^^ (dCov1 ||| freeEvenOdd1Mask K e w))
      by_cases hrem0 : (rem == 0) = true
      · rw [hrem0] at hstep
        simp only [↓reduceIte] at hstep
        injection hstep with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        rw [dStackRealized_zero_iff]
        exact ⟨df', hdf'_mem, hdf'_real⟩
      · have hremf : (rem == 0) = false := Bool.eq_false_iff.mpr hrem0
        rw [hremf] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases he13 : e < 13
        · simp only [he13, ↓reduceIte] at hstep
          cases hpush : pushRemChildren (e + 1) N w 128 rem dRest with
          | none => rw [hpush] at hstep; simp at hstep
          | some dOut =>
            rw [hpush] at hstep
            injection hstep with hpair
            rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            rw [dStackRealized_zero_iff]
            obtain ⟨hsub, _⟩ := pushRemChildren_spec (e + 1) N w 128 rem dRest dOut hpush
            exact ⟨df', hsub df' hdf'_mem, hdf'_real⟩
        · simp [he13] at hstep

/-- Bridge from `foldClasses q (a • v) = Multiset.ofList w` to `DFrameRealized K q ⟨0, w⟩`. -/
theorem dFrameRealized_zero_of_foldClasses
    {K q : ℕ} (H : HypH K) (hq : q.Prime) (hK : 3 ≤ K)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    {a : ℕ} {w : List ℕ} (hwlen : w.length = K)
    (hwr : ∀ y ∈ w, 1 ≤ y ∧ y ≤ (q - 1) / 2)
    (hfold : foldClasses q (fun i => (a : ℤ) * (v i : ℤ)) = Multiset.ofList w) :
    DFrameRealized K q ⟨0, w⟩ := by
  have hq0 : 0 < q := hq.pos
  have hq3 : 3 ≤ q := by
    obtain ⟨y, hy⟩ : ∃ y, y ∈ w := ⟨w[0]'(by omega), List.getElem_mem (by omega)⟩
    have := hwr y hy; omega
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hfold_list : foldClasses q (fun j : Fin K => ((w.getD j.val 0 : ℕ) : ℤ)) =
    Multiset.ofList w := by
    subst hwlen
    exact Sieve567.foldClasses_ofList w hwr
  obtain ⟨ε, σ, hε, hcong⟩ := exists_signs_perm_of_foldClasses_eq hq0 (hfold.trans hfold_list.symm)
  obtain ⟨b0, hb0q, hb0odd⟩ : ∃ b0 : ℤ, b0 ≡ (a : ℤ) [ZMOD (q : ℤ)] ∧ ¬ (2 : ℤ) ∣ b0 := by
    rcases Int.emod_two_eq_zero_or_one (a : ℤ) with h | h
    · refine ⟨(a : ℤ) + q, by simp [Int.ModEq], ?_⟩
      have hq2 : (q : ℤ) % 2 = 1 := by exact_mod_cast hqodd
      omega
    · exact ⟨a, Int.ModEq.refl _, by omega⟩
  let x : Fin K → ℤ := fun j => ε j * (b0 * (v (σ j) : ℤ))
  have hx : ∀ j : Fin K, x j ≡ (w.getD j.val 0 : ℤ) [ZMOD ((2 ^ 0 * q : ℕ) : ℤ)] := by
    intro j
    rw [pow_zero, one_mul]
    have h1 : x j ≡ ε j * ((a : ℤ) * (v (σ j) : ℤ)) [ZMOD (q : ℤ)] :=
      (hb0q.mul_right _).mul_left _
    exact h1.trans (hcong j)
  have hWFx : ∀ M, 0 < M → WitnessFree K M x := by
    intro M _
    exact (((witnessFree_of_counterexample v hv.2 M).smul b0).perm σ).signs ε hε
  have hv2 : ∀ i : Fin K, (2 : ℤ) ∣ x (σ.symm i) → 2 ∣ v i := by
    intro i h1
    have hεu : IsUnit (ε (σ.symm i)) := by
      rcases hε (σ.symm i) with h | h <;> rw [h] <;> simp
    have h2 : (2 : ℤ) ∣ b0 * (v (σ (σ.symm i)) : ℤ) := hεu.dvd_mul_left.mp h1
    rw [Equiv.apply_symm_apply] at h2
    rcases Int.prime_two.dvd_or_dvd h2 with h3 | h3
    · exact absurd h3 hb0odd
    · exact Int.natCast_dvd_natCast.mp h3
  have hoddx : ¬ ∀ j : Fin K, (2 : ℤ) ∣ x j := by
    intro hall
    have := hprim 2 (fun i => hv2 i (hall _))
    omega
  have hodd1x : ∀ j0 : Fin K, ¬ ∀ j : Fin K, j ≠ j0 → (2 : ℤ) ∣ x j := by
    intro j0 hall
    have hcost := sum_cost_ge_of_counterexample H hv hprim (le_refl 2)
    have hc1 : ∀ i ∈ Finset.univ.filter (fun i : Fin K => ¬ 2 ∣ v i), cost K 2 (v i) = 1 := by
      intro i hi
      have hnd2 : ¬ 2 ∣ v i := (Finset.mem_filter.mp hi).2
      have hg : Nat.gcd (v i) 2 = 1 :=
        Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2)
      unfold cost ceilDiv
      rw [hg]
      have hdiv1 : (2 * 2 + (K + 1) * 1 - 1) / ((K + 1) * 1) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv1, mul_one]
    rw [Finset.sum_congr rfl hc1, Finset.sum_const, smul_eq_mul, mul_one] at hcost
    have hsub : Finset.univ.filter (fun i : Fin K => ¬ 2 ∣ v i) ⊆ {σ j0} := by
      intro i hi
      rw [Finset.mem_singleton]
      by_contra hne
      have hj : σ.symm i ≠ j0 := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
      exact (Finset.mem_filter.mp hi).2 (hv2 i (hall _ hj))
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  refine ⟨hwlen, ?_, x, hx, hWFx, hoddx, hodd1x, Nat.zero_testBit _⟩
  intro m hm
  dsimp only at hm ⊢
  have := hwr w[m] (List.getElem_mem hm)
  omega

/-! ## §4  `Frame` Invariants, Root-Spine Orbit Symmetry, and `runStream` Soundness -/

/-- The folded residue classes attained by the speed coordinates modulo `q`. -/
def classSet (q : ℕ) {K : ℕ} (c : Fin K → ℤ) : Finset ℕ :=
  (Finset.univ : Finset (Fin K)).image (fun i => classOf q (c i))

/-- The selected classes decoded from the bit mask on the interval `[1, nt]`. -/
def selSet (nt sel : ℕ) : Finset ℕ :=
  (Finset.Icc 1 nt).filter (fun x => Nat.testBit sel (x - 1))

/-- Asserts a common nonzero scaling whose folded residue classes include one. -/
def InOrb (K q : ℕ) (v : Fin K → ℕ) (c : Fin K → ℤ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ c = (fun i => (a : ℤ) * (v i : ℤ)) ∧ 1 ∈ classSet q c

theorem bitsToClasses_spec (sel : ℕ) :
    ∀ (rem base : ℕ), 1 ≤ base →
      (bitsToClasses sel rem base).Nodup ∧
      (∀ y ∈ bitsToClasses sel rem base, base ≤ y ∧ y < base + rem ∧ Nat.testBit sel (y - 1) =
        true) ∧
      (∀ y, base ≤ y → y < base + rem → Nat.testBit sel (y - 1) = true → y ∈ bitsToClasses sel rem
        base) := by
  intro rem
  induction rem with
  | zero =>
    intro base _
    exact ⟨List.nodup_nil, fun _ h => by unfold bitsToClasses at h; simp at h,
      fun _ h1 h2 _ => by omega⟩
  | succ rem ih =>
    intro base hbase
    unfold bitsToClasses
    dsimp only
    obtain ⟨hnd, hmem, hrev⟩ := ih (base + 1) (by omega)
    rw [shift_and_one_beq]
    by_cases hb : Nat.testBit sel (base - 1) = true
    · simp only [hb, ↓reduceIte]
      refine ⟨List.nodup_cons.mpr ⟨fun hin => by have := (hmem base hin).1; omega, hnd⟩,
        fun y hy => ?_, fun y hy1 hy2 hyb => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hrest
        · exact ⟨le_refl y, by omega, hb⟩
        · obtain ⟨h1, h2, h3⟩ := hmem y hrest
          exact ⟨by omega, by omega, h3⟩
      · by_cases heq : y = base
        · subst heq; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hrev y (by omega) (by omega) hyb)
    · have hbf : Nat.testBit sel (base - 1) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hnd, fun y hy => ?_, fun y hy1 hy2 hyb => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hmem y hy
        exact ⟨by omega, by omega, h3⟩
      · have hne : y ≠ base := fun h => by subst h; rw [hbf] at hyb; exact Bool.false_ne_true hyb
        exact hrev y (by omega) (by omega) hyb

theorem bitsToClasses_toFinset (sel nt : ℕ) :
    (bitsToClasses sel nt 1).Nodup ∧
    (bitsToClasses sel nt 1).toFinset = selSet nt sel ∧
    (bitsToClasses sel nt 1).length = (selSet nt sel).card := by
  obtain ⟨hnd, hmem, hrev⟩ := bitsToClasses_spec sel nt 1 (le_refl 1)
  have hfin : (bitsToClasses sel nt 1).toFinset = selSet nt sel := by
    ext y
    simp only [List.mem_toFinset, selSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hy
      obtain ⟨h1, h2, h3⟩ := hmem y hy
      exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact hrev y h1 (by omega) h3
  exact ⟨hnd, hfin, by rw [← hfin, List.toFinset_card_of_nodup hnd]⟩

/-- Structural bitmask invariant on every `Frame` on the search stack. -/
def FrameWF (K q nt : ℕ) (F : Frame) : Prop :=
  (∃ act : ℕ → ℕ, (∀ j < nt, act j ≤ 1) ∧ F.active = packChunks 8 nt act) ∧
  (∀ k, nt ≤ k → Nat.testBit F.sel k = false) ∧
  (∀ j < nt, Nat.testBit F.sel j = true → Nat.testBit F.active (8 * j) = false) ∧
  (∀ k, nt ≤ k → Nat.testBit F.rootExcl k = false) ∧
  (∀ t, 1 ≤ t → t ≤ nt → Nat.testBit F.uncov (t - 1) = true →
    ∀ y ∈ selSet nt F.sel, isBadClassAt K q y t = false)

/-- Pointwise realization of `F` by a specific `c : Fin K → ℤ`. -/
def CRealizesFrame (K q nt : ℕ) (F : Frame) (c : Fin K → ℤ) : Prop :=
  (∀ y ∈ classSet q c, 1 ≤ y ∧ y ≤ nt) ∧
  selSet nt F.sel ⊆ classSet q c ∧
  (∀ y ∈ classSet q c, y ∉ selSet nt F.sel → Nat.testBit F.active (8 * (y - 1)) = true) ∧
  (classSet q c \ selSet nt F.sel).card ≤ F.slots

/-- Full frame realization (including universal root-spine exclusions `rootExcl` and `onSpine`). -/
def FrameRealized (K q nt : ℕ) (v : Fin K → ℕ) (F : Frame) : Prop :=
  (∀ c, InOrb K q v c → ∀ b < nt, Nat.testBit F.rootExcl b = true → b + 1 ∉ classSet q c) ∧
  if F.onSpine then
    (∃ c, InOrb K q v c) ∧ ∀ c, InOrb K q v c → CRealizesFrame K q nt F c
  else
    ∃ c, InOrb K q v c ∧ CRealizesFrame K q nt F c

theorem frameRealized_exists_c {K q nt : ℕ} {v : Fin K → ℕ} {F : Frame}
    (hFR : FrameRealized K q nt v F) :
    ∃ c, InOrb K q v c ∧ CRealizesFrame K q nt F c := by
  obtain ⟨_, hbody⟩ := hFR
  cases hsp : F.onSpine
  · rw [hsp] at hbody; simpa using hbody
  · rw [hsp] at hbody
    simp only [↓reduceIte] at hbody
    obtain ⟨⟨c, hc⟩, hall⟩ := hbody
    exact ⟨c, hc, hall c hc⟩

/-- Relates the packed gain and weight accumulators to valid constraints. -/
def AccValid (K q nt : ℕ) (v : Fin K → ℕ) (F : Frame) (gAcc wAcc : ℕ) : Prop :=
  wAcc ≤ 63 ∧
  ∃ g : ℕ → ℕ,
    (∀ j < nt, g j ≤ wAcc) ∧
    gAcc = packChunks 8 nt g ∧
    ∀ c, InOrb K q v c → CRealizesFrame K q nt F c →
      wAcc ≤ ∑ y ∈ classSet q c \ selSet nt F.sel, g (y - 1)

theorem accValid_zero (K q nt : ℕ) (v : Fin K → ℕ) (F : Frame) :
    AccValid K q nt v F 0 0 :=
  ⟨by norm_num, fun _ => 0, fun _ _ => le_refl 0, (packBytes_zero nt).symm,
    fun _ _ _ => Nat.zero_le _⟩

/-- Unit scaling inside `InOrb`. -/
private theorem inOrb_smul_unit {K q : ℕ} (hq : q.Prime) {v : Fin K → ℕ}
    {c : Fin K → ℤ} (hc : InOrb K q v c)
    {u z : ℕ} (hu1 : 1 ≤ u) (huq : u < q) (hz : z ∈ classSet q c)
    (huz : SpecVM.foldedMod q (u * z) = 1) :
    ∃ c', InOrb K q v c' ∧
      ∀ w ∈ classSet q c, SpecVM.foldedMod q (u * w) ∈ classSet q c' := by
  obtain ⟨a, ha1, haq, rfl, _⟩ := hc
  set a' := (u * a) % q
  have hnd_u : ¬ q ∣ u := fun hd => by have := Nat.le_of_dvd hu1 hd; omega
  have hnd_a : ¬ q ∣ a := fun hd => by have := Nat.le_of_dvd ha1 hd; omega
  have hnd_ua : ¬ q ∣ u * a := fun hd => (hq.dvd_mul.mp hd).elim hnd_u hnd_a
  have ha'1 : 1 ≤ a' := Nat.pos_of_ne_zero (fun h0 => hnd_ua (Nat.dvd_of_mod_eq_zero h0))
  have ha'q : a' < q := Nat.mod_lt _ hq.pos
  let c' : Fin K → ℤ := fun i => (a' : ℤ) * (v i : ℤ)
  have himg : ∀ w ∈ classSet q (fun i => (a : ℤ) * (v i : ℤ)),
      SpecVM.foldedMod q (u * w) ∈ classSet q c' := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hcong : ((a' : ℤ) * (v i : ℤ)) ≡ ((u : ℤ) * ((a : ℤ) * (v i : ℤ))) [ZMOD (q : ℤ)] := by
      have h1 : ((a' : ℤ)) ≡ ((u * a : ℕ) : ℤ) [ZMOD (q : ℤ)] := by
        change (((u * a) % q : ℕ) : ℤ) % (q : ℤ) = ((u * a : ℕ) : ℤ) % (q : ℤ)
        rw [Int.natCast_emod, Int.emod_emod]
      rw [← mul_assoc]
      exact (h1.trans (by push_cast; rfl)).mul_right _
    dsimp only [c']
    rw [classOf_congr hcong, classOf_mul_nat hq.pos u]
    unfold foldedMul
    rw [← vm_foldedMod_eq]
  refine ⟨c', ⟨a', ha'1, ha'q, rfl, ?_⟩, himg⟩
  rw [← huz]
  exact himg z hz

private theorem symKillSpread_go_imp (q invT x : ℕ) :
    ∀ (fuel m acc k : ℕ),
      Nat.testBit (symKillSpread.go q x invT fuel m acc) k = true →
      Nat.testBit acc k = true ∨
        ∃ b, Nat.testBit m b = true ∧ k = 8 * (SpecVM.foldedMod q (x * getInv invT (b + 1)) - 1)
          := by
  intro fuel
  induction fuel with
  | zero => intro _ acc _ ht; exact Or.inl ht
  | succ f ih =>
    intro m acc k ht
    unfold symKillSpread.go at ht
    by_cases hm0 : (m == 0) = true
    · rw [hm0] at ht; simp only [↓reduceIte] at ht; exact Or.inl ht
    · have hm0f : (m == 0) = false := Bool.eq_false_iff.mpr hm0
      rw [hm0f] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
      have hm_ne0 : m ≠ 0 := beq_eq_false_iff_ne.mp hm0f
      set b := Nat.log2 m
      set z := SpecVM.foldedMod q (x * getInv invT (b + 1))
      rcases ih (m ^^^ (1 <<< b)) (acc ||| (1 <<< (8 * (z - 1)))) k ht with hacc | ⟨b', hb', hk⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
        rcases hacc with h0 | hzbit
        · exact Or.inl h0
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hzbit
          exact Or.inr ⟨b, Nat.testBit_log2 hm_ne0, hzbit.symm⟩
      · rw [Nat.testBit_xor] at hb'
        by_cases hbb : b' = b
        · exact Or.inr ⟨b, Nat.testBit_log2 hm_ne0, hbb ▸ hk⟩
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false (Ne.symm hbb),
            Bool.xor_false] at hb'
          exact Or.inr ⟨b', hb', hk⟩

private theorem symKillSpread_packBytes (q nt x invT rootExcl : ℕ)
    (hinv : ∀ y, 1 ≤ y → y ≤ nt → 1 ≤ getInv invT y ∧ getInv invT y ≤ nt)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hnt : nt = (q - 1) / 2)
    (hre : ∀ k, nt ≤ k → Nat.testBit rootExcl k = false)
    (hx1 : 1 ≤ x) (hx2 : x ≤ nt) :
    ∃ kf : ℕ → ℕ, (∀ j < nt, kf j ≤ 1) ∧ symKillSpread q nt x invT rootExcl =
      packChunks 8 nt kf := by
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hgo : ∀ (fuel m acc : ℕ),
      (∀ k, nt ≤ k → Nat.testBit m k = false) →
      (∃ kf : ℕ → ℕ, (∀ j < nt, kf j ≤ 1) ∧ acc = packChunks 8 nt kf) →
      ∃ kf' : ℕ → ℕ, (∀ j < nt, kf' j ≤ 1) ∧ symKillSpread.go q x invT fuel m acc =
        packChunks 8 nt kf' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ hacc; exact hacc
    | succ f ih =>
      intro m acc hm hacc
      unfold symKillSpread.go
      by_cases hm0 : (m == 0) = true
      · rw [hm0]; simp only [↓reduceIte]; exact hacc
      · have hm0f : (m == 0) = false := Bool.eq_false_iff.mpr hm0
        rw [hm0f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hm_ne0 : m ≠ 0 := beq_eq_false_iff_ne.mp hm0f
        set b := Nat.log2 m
        have hmb : Nat.testBit m b = true := Nat.testBit_log2 hm_ne0
        have hb_lt : b < nt := by
          by_contra hge
          rw [hm b (by omega)] at hmb
          exact Bool.false_ne_true hmb
        obtain ⟨hi1, hi2⟩ := hinv (b + 1) (by omega) (by omega)
        have hnd : ¬ q ∣ x * getInv invT (b + 1) := by
          intro hd
          rcases hq.dvd_mul.mp hd with h1 | h2
          · have := Nat.le_of_dvd hx1 h1; omega
          · have := Nat.le_of_dvd hi1 h2; omega
        obtain ⟨hz1, hz2⟩ := vm_foldedMod_bounds hq3 hqodd hnd
        rw [← hnt] at hz2
        obtain ⟨kf, hkf, rfl⟩ := hacc
        refine ih (m ^^^ (1 <<< b)) _ ?_ ?_
        · intro k hk
          rw [Nat.testBit_xor, hm k hk, Nat.one_shiftLeft, Nat.testBit_two_pow,
            decide_eq_false (by omega)]; rfl
        · let sBit : ℕ → ℕ := fun j =>
            if j = SpecVM.foldedMod q (x * getInv invT (b + 1)) - 1 then 1 else 0
          refine ⟨fun j => kf j ||| sBit j, fun j hj => ?_, ?_⟩
          · dsimp only [sBit]
            have hkj := hkf j hj
            split_ifs <;> (rcases (by omega : kf j = 0 ∨ kf j = 1) with h | h <;> rw [h] <;> decide)
          · rw [packBytes_single nt _ (by omega),
              packBytes_or nt kf sBit (fun j hj => by have := hkf j hj; omega)
                (fun j _ => by dsimp [sBit]; split_ifs <;> norm_num)]
  exact hgo nt rootExcl 0 hre ⟨fun _ => 0, fun _ _ => Nat.zero_le 1, (packBytes_zero nt).symm⟩

private theorem mapMaskByUnit_go_imp (q u : ℕ) :
    ∀ (fuel m acc k : ℕ),
      Nat.testBit (mapMaskByUnit.go q u fuel m acc) k = true →
      Nat.testBit acc k = true ∨
        ∃ b, Nat.testBit m b = true ∧ k = SpecVM.foldedMod q (u * (b + 1)) - 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ acc _ ht; exact Or.inl ht
  | succ f ih =>
    intro m acc k ht
    unfold mapMaskByUnit.go at ht
    by_cases hm0 : (m == 0) = true
    · rw [hm0] at ht; simp only [↓reduceIte] at ht; exact Or.inl ht
    · have hm0f : (m == 0) = false := Bool.eq_false_iff.mpr hm0
      rw [hm0f] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
      have hm_ne0 : m ≠ 0 := beq_eq_false_iff_ne.mp hm0f
      set b := Nat.log2 m
      set z := SpecVM.foldedMod q (u * (b + 1))
      rcases ih (m ^^^ (1 <<< b)) (acc ||| (1 <<< (z - 1))) k ht with hacc | ⟨b', hb', hk⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
        rcases hacc with h0 | hzbit
        · exact Or.inl h0
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hzbit
          exact Or.inr ⟨b, Nat.testBit_log2 hm_ne0, hzbit.symm⟩
      · rw [Nat.testBit_xor] at hb'
        by_cases hbb : b' = b
        · exact Or.inr ⟨b, Nat.testBit_log2 hm_ne0, hbb ▸ hk⟩
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false (Ne.symm hbb),
            Bool.xor_false] at hb'
          exact Or.inr ⟨b', hb', hk⟩

private theorem pushCandDFrames_mem (baseW : List ℕ) (sel active : ℕ) :
    ∀ (rem x₀ y : ℕ) (acc : List DFrame),
      x₀ ≤ y → y < x₀ + rem →
      (Nat.testBit sel (y - 1) = true ∨ Nat.testBit active (8 * (y - 1)) = true) →
      ⟨0, baseW ++ [y]⟩ ∈ pushCandDFrames baseW sel active rem x₀ acc := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1 h2 _; omega
  | succ rem ih =>
    intro x₀ y acc h1 h2 hor
    unfold pushCandDFrames
    dsimp only
    have hsub : ∀ (r z : ℕ) (a : List DFrame) (df : DFrame),
        df ∈ a → df ∈ pushCandDFrames baseW sel active r z a := by
      intro r
      induction r with
      | zero => intro _ _ _ hdf; exact hdf
      | succ r' ihr =>
        intro z a df hdf
        unfold pushCandDFrames
        exact ihr (z + 1) _ df (by split_ifs <;> simp [hdf, letList_eq])
    by_cases hyx : y = x₀
    · subst hyx
      rw [shift_and_one_beq, shift_and_one_beq]
      have hcond : (Nat.testBit sel (y - 1) || Nat.testBit active (8 * (y - 1))) = true := by
        rcases hor with h | h <;> simp [h]
      simp only [hcond, ↓reduceIte, letList_eq]
      exact hsub rem (y + 1) _ _ (List.mem_cons_self ..)
    · exact ih (x₀ + 1) y _ (by omega) (by omega) hor

/-- `addPlane` preserves `AccValid`. -/
theorem addPlane_sound {K q nt spT rowMask p gAcc wAcc g' w' : ℕ}
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hq : 0 < q)
    {F : Frame} (hFWF : FrameWF K q nt F)
    (hsp : ∀ t, 1 ≤ t → t ≤ nt →
      getSp spT nt rowMask t =
        packChunks 8 nt (fun j => if isBadClassAt K q (j + 1) t then 1 else 0))
    (hacc : AccValid K q nt v F gAcc wAcc)
    (hadd : addPlane nt F.uncov spT rowMask p gAcc wAcc = (true, g', w')) :
    AccValid K q nt v F g' w' := by
  unfold addPlane at hadd
  dsimp only at hadd
  set w := (p >>> 9) &&& 15
  by_cases hw0 : (w == 0) = true
  · simp only [hw0, ↓reduceIte] at hadd
    rcases Prod.mk.inj hadd with ⟨_, hgw⟩
    rcases Prod.mk.inj hgw with ⟨rfl, rfl⟩
    exact hacc
  · have hw0f : (w == 0) = false := Bool.eq_false_iff.mpr hw0
    simp only [hw0f, Bool.false_eq_true, ↓reduceIte] at hadd
    set t := p &&& 511
    by_cases ht_ok : (decide (1 ≤ t) && decide (t ≤ nt) && (((F.uncov >>> (t - 1)) &&& 1) == 1)) =
      true
    · simp only [ht_ok, ↓reduceIte] at hadd
      by_cases hw_le : wAcc + w ≤ 63
      · simp only [hw_le, ↓reduceIte] at hadd
        rcases Prod.mk.inj hadd with ⟨_, hgw⟩
        rcases Prod.mk.inj hgw with ⟨rfl, rfl⟩
        rw [shift_and_one_beq] at ht_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_ok
        obtain ⟨⟨ht1, ht2⟩, hunc_tb⟩ := ht_ok
        obtain ⟨_, g, hg_le, rfl, hg_sum⟩ := hacc
        rw [hsp t ht1 ht2, packBytes_smul, packBytes_add]
        refine ⟨hw_le, fun j => g j + w * (if isBadClassAt K q (j + 1) t then 1 else 0),
          fun j hj => ?_, rfl, fun c hcIn hcReal => ?_⟩
        · dsimp only
          have := hg_le j hj
          split_ifs <;> omega
        · obtain ⟨a, ha1, haq, rfl, h1mem⟩ := hcIn
          have hWFc : WitnessFree K q (fun i => (a : ℤ) * (v i : ℤ)) :=
            (witnessFree_of_counterexample v hv.2 q).smul (a : ℤ)
          obtain ⟨i, hbad⟩ := hWFc (t : ℤ)
          have hisBad := badAt_imp_isBadClassAt hq hbad
          set y₀ := classOf q ((a : ℤ) * (v i : ℤ))
          have hy₀_mem : y₀ ∈ classSet q (fun i => (a : ℤ) * (v i : ℤ)) :=
            Finset.mem_image_of_mem _ (Finset.mem_univ i)
          have hy₀_not_sel : y₀ ∉ selSet nt F.sel := by
            intro hsel
            have hfalse := hFWF.2.2.2.2 t ht1 ht2 hunc_tb y₀ hsel
            rw [hfalse] at hisBad
            exact Bool.false_ne_true hisBad
          have hy₀_X : y₀ ∈ classSet q (fun i => (a : ℤ) * (v i : ℤ)) \ selSet nt F.sel :=
            Finset.mem_sdiff.mpr ⟨hy₀_mem, hy₀_not_sel⟩
          have hy₀_1 : 1 ≤ y₀ := (hcReal.1 y₀ hy₀_mem).1
          have hw_single : w ≤ ∑ y ∈ classSet q (fun i => (a : ℤ) * (v i : ℤ)) \ selSet nt F.sel,
              w * (if isBadClassAt K q ((y - 1) + 1) t then 1 else 0) := by
            have hle := Finset.single_le_sum
              (f := fun y => w * (if isBadClassAt K q ((y - 1) + 1) t then 1 else 0))
              (fun _ _ => Nat.zero_le _) hy₀_X
            rw [show y₀ - 1 + 1 = y₀ by omega, hisBad] at hle
            simpa using hle
          rw [Finset.sum_add_distrib]
          exact Nat.add_le_add (hg_sum _ ⟨a, ha1, haq, rfl, h1mem⟩ hcReal) hw_single
      · simp [hw_le] at hadd
    · have ht_okf : (decide (1 ≤ t) && decide (t ≤ nt) && (((F.uncov >>> (t - 1)) &&& 1) == 1)) =
        false :=
        Bool.eq_false_iff.mpr ht_ok
      rw [ht_okf] at hadd; simp at hadd

theorem add3Planes_sound {K q nt spT rowMask p1 p2 p3 gAcc wAcc g' w' : ℕ}
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hq : 0 < q)
    {F : Frame} (hFWF : FrameWF K q nt F)
    (hsp : ∀ t, 1 ≤ t → t ≤ nt →
      getSp spT nt rowMask t =
        packChunks 8 nt (fun j => if isBadClassAt K q (j + 1) t then 1 else 0))
    (hacc : AccValid K q nt v F gAcc wAcc)
    (hadd : add3Planes nt F.uncov spT rowMask p1 p2 p3 gAcc wAcc = (true, g', w')) :
    AccValid K q nt v F g' w' := by
  unfold add3Planes at hadd
  rcases h1 : addPlane nt F.uncov spT rowMask p1 gAcc wAcc with ⟨b1, g1, w1⟩
  cases b1 with
  | false => rw [h1] at hadd; simp at hadd
  | true =>
    rw [h1] at hadd
    dsimp only at hadd
    rcases h2 : addPlane nt F.uncov spT rowMask p2 g1 w1 with ⟨b2, g2, w2⟩
    cases b2 with
    | false => rw [h2] at hadd; simp at hadd
    | true =>
      rw [h2] at hadd
      dsimp only at hadd
      exact addPlane_sound hv hq hFWF hsp
        (addPlane_sound hv hq hFWF hsp
          (addPlane_sound hv hq hFWF hsp hacc h1) h2) hadd

/-- Helper bounding `∑ y ∈ X, g (y - 1)` by `s * tau + ∑_{j < nt} (if act j = 1 then g j - tau else
0)`. -/
private theorem lagrangian_upper_of_sdiff {nt s tau : ℕ} {X : Finset ℕ} {g act : ℕ → ℕ}
    (hX_bounds : ∀ y ∈ X, 1 ≤ y ∧ y ≤ nt)
    (hX_act : ∀ y ∈ X, act (y - 1) = 1)
    (hX_card : X.card ≤ s) :
    ∑ y ∈ X, g (y - 1) ≤ s * tau + ∑ j ∈ Finset.range nt, (if act j = 1 then g j - tau else 0) := by
  set X' := X.image (· - 1)
  have hinj : (X : Set ℕ).InjOn (· - 1) := by
    intro y₁ hy₁ y₂ hy₂ heq
    dsimp only at heq
    have h1 := (hX_bounds y₁ hy₁).1
    have h2 := (hX_bounds y₂ hy₂).1
    omega
  have hcard_eq : X'.card = X.card := Finset.card_image_of_injOn hinj
  have hsum_eq : ∑ j ∈ X', g j = ∑ y ∈ X, g (y - 1) := Finset.sum_image hinj
  have hsub : X' ⊆ Finset.range nt := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have := hX_bounds y hy
    exact Finset.mem_range.mpr (by omega)
  have hact_X' : ∀ j ∈ X', act j = 1 := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    exact hX_act y hy
  rw [← hsum_eq]
  calc ∑ j ∈ X', g j
      ≤ ∑ j ∈ X', (tau + (g j - tau)) := Finset.sum_le_sum (fun _ _ => by omega)
    _ = X'.card * tau + ∑ j ∈ X', (g j - tau) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ = X'.card * tau + ∑ j ∈ X', (if act j = 1 then g j - tau else 0) := by
        congr 1
        exact Finset.sum_congr rfl (fun j hj => by simp [hact_X' j hj])
    _ ≤ s * tau + ∑ j ∈ Finset.range nt, (if act j = 1 then g j - tau else 0) :=
        Nat.add_le_add (Nat.mul_le_mul_right tau (by omega))
          (Finset.sum_le_sum_of_subset hsub)

private theorem frameEq_eq {a b : Frame} (h : frameEq a b = true) : a = b := by
  rcases a with ⟨s1, a1, u1, l1, r1, o1⟩
  rcases b with ⟨s2, a2, u2, l2, r2, o2⟩
  unfold frameEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private theorem stackEq_eq : ∀ {s1 s2 : List Frame}, stackEq s1 s2 = true → s1 = s2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [stackEq] at h
  | _ :: _, [], h => by simp [stackEq] at h
  | a :: as, b :: bs, h => by
    unfold stackEq at h
    simp only [Bool.and_eq_true] at h
    rw [frameEq_eq h.1, stackEq_eq h.2]

private theorem runStreamTight_sound {allowTight : Bool} {K q nt spT covT invT rowMask maskEven
  fullTime fullSpread full2K : ℕ}
  {patO : List ℕ} {outStack : List Frame} (hnt_eq : nt = (q - 1) / 2) (hq : Nat.Prime q) {v : Fin
    K → ℕ}
  (htight : allowTight = true → (IsTightLift K q fun i => ↑(v i)) → False) (hq3 : 3 ≤ q) (hqodd :
    q % 2 = 1)
  (fuel' buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (restStack : List Frame)
  (slots active uncov sel rootExcl : ℕ) (onSpine : Bool)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩) :
  let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF;
  let buf' := buf >>> 64;
  let rem' := rem - 1;
  (runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO
    outStack fuel' buf' rem'
          chunks 0 0 0 [] restStack =
        true →
      ¬FrameRealized K q nt v
            ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ →
        ¬(DStackRealized K q dCov [] ∨
            ∃
              F' ∈
                ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
                  restStack,
              FrameRealized K q nt v F')) →
    (if
            (allowTight && gAcc == 0 && wAcc == 0 && slots == 0 && uncov == 0 &&
              decide (1 ≤ rec64 >>> 3 &&& 1023) &&
                decide (rec64 >>> 3 &&& 1023 ≤ nt)) =
              true then
          if
              ((bitsToClasses sel nt 1).length == K && mapMaskByUnit q K (rec64 >>> 3 &&& 1023)
                sel == 1 <<< K - 1) =
                true then
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
              buf' rem' chunks 0 0 0 [] restStack
          else false
        else false) =
        true →
      ¬(DStackRealized K q dCov [] ∨
          ∃
            F ∈
              ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
                restStack,
            FrameRealized K q nt v F) := by
  intro rec64 buf' rem' pop_sound hrun
  set u := (rec64 >>> 3) &&& 1023
  by_cases hg1 : (allowTight && gAcc == 0 && wAcc == 0 && slots == 0 && uncov == 0 &&
      decide (1 ≤ u) && decide (u ≤ nt)) = true
  · simp only [hg1, ↓reduceIte] at hrun
    by_cases hg2 : ((bitsToClasses sel nt 1).length == K &&
        (mapMaskByUnit q K u sel == ((1 <<< K) - 1))) = true
    · simp only [hg2, ↓reduceIte] at hrun
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg1 hg2
      obtain ⟨⟨⟨⟨⟨⟨hallow, _⟩, _⟩, _⟩, _⟩, hu1⟩, _hu2⟩ := hg1
      obtain ⟨hlenK, hmap⟩ := hg2
      refine pop_sound hrun (fun hFR => ?_)
      obtain ⟨c₀, ⟨a₀, ha₀1, ha₀q, rfl, _⟩, hcReal⟩ := frameRealized_exists_c hFR
      obtain ⟨_, hsel_eq, hlen_card⟩ := bitsToClasses_toFinset sel nt
      rw [hlenK] at hlen_card
      have hScard_le : (classSet q (fun i => (a₀ : ℤ) * (v i : ℤ))).card ≤ K := by
        calc (classSet q _).card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
          _ = K := by simp
      have hset_eq : selSet nt sel = classSet q (fun i => (a₀ : ℤ) * (v i : ℤ)) :=
        Finset.eq_of_subset_of_card_le hcReal.2.1 (by omega)
      have hK_le_nt : K ≤ nt := by
        have hsub_icc : selSet nt sel ⊆ Finset.Icc 1 nt := Finset.filter_subset _ _
        have hle := Finset.card_le_card hsub_icc
        rw [Nat.card_Icc, show nt + 1 - 1 = nt by omega, ← hlen_card] at hle
        exact hle
      have hj_hit : ∀ j : Fin K,
          ∃ idx : Fin K, classOf q ((u : ℤ) * ((a₀ : ℤ) * (v idx : ℤ))) = j.val + 1 := by
        intro j
        have hbit1 : Nat.testBit ((1 <<< K) - 1) j.val = true := by
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true j.isLt
        rw [← hmap] at hbit1
        rcases mapMaskByUnit_go_imp q u (K + 2) sel 0 j.val hbit1 with h0 | ⟨b, hb_sel, hj_eq⟩
        · simp at h0
        · have hb_lt : b < nt := by
            by_contra hge
            rw [hFWF.2.1 b (by omega)] at hb_sel
            exact Bool.false_ne_true hb_sel
          have hb_mem : b + 1 ∈ selSet nt sel := by
            simp only [selSet, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, by simpa using hb_sel⟩
          rw [hset_eq] at hb_mem
          obtain ⟨idx, _, hidx_cls⟩ := Finset.mem_image.mp hb_mem
          have hnd_ub : ¬ q ∣ u * (b + 1) := by
            intro hd
            rcases hq.dvd_mul.mp hd with h1 | h2
            · have := Nat.le_of_dvd hu1 h1; omega
            · have := Nat.le_of_dvd (by omega : 1 ≤ b + 1) h2; omega
          have hz1 : 1 ≤ SpecVM.foldedMod q (u * (b + 1)) :=
            (vm_foldedMod_bounds hq3 hqodd hnd_ub).1
          refine ⟨idx, ?_⟩
          rw [classOf_mul_nat hq.pos u, hidx_cls]
          unfold foldedMul
          rw [← vm_foldedMod_eq]
          omega
      choose idxF hidxF using hj_hit
      have hinj_idx : Function.Injective idxF := by
        intro j₁ j₂ heq
        have h1 := hidxF j₁
        have h2 := hidxF j₂
        rw [heq] at h1
        rw [h1] at h2
        exact Fin.ext (by omega)
      let τ : Equiv.Perm (Fin K) :=
        Equiv.ofBijective idxF (Finite.injective_iff_bijective.mp hinj_idx)
      let σ : Equiv.Perm (Fin K) := τ.symm
      have hcls_i : ∀ i : Fin K,
          classOf q ((u : ℤ) * ((a₀ : ℤ) * (v i : ℤ))) =
            classOf q (((σ i : ℕ) : ℤ) + 1) := by
        intro i
        have hτ : idxF (σ i) = i := τ.apply_symm_apply i
        have h1 := hidxF (σ i)
        rw [hτ] at h1
        rw [h1]
        have hle_nt : (σ i).val + 1 ≤ (q - 1) / 2 := by have := (σ i).isLt; omega
        have hcls_small : classOf q (((σ i).val + 1 : ℕ) : ℤ) = (σ i).val + 1 := by
          rw [← Sieve567.clsN_eq_classOf]
          unfold Sieve567.clsN
          rw [Nat.mod_eq_of_lt (by omega), min_eq_left (by omega)]
        push_cast at hcls_small
        exact hcls_small.symm
      have hsign : ∀ i : Fin K, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          (u : ℤ) * ((a₀ : ℤ) * (v i : ℤ)) ≡ ε * (((σ i : ℕ) : ℤ) + 1) [ZMOD (q : ℤ)] :=
        fun i => Sieve567.modEq_sign_of_classOf_eq hq.pos (hcls_i i)
      choose ε hε hεmod using hsign
      have hnd_ua : ¬ q ∣ u * a₀ := by
        intro hd
        rcases hq.dvd_mul.mp hd with h1 | h2
        · have := Nat.le_of_dvd hu1 h1; omega
        · have := Nat.le_of_dvd ha₀1 h2; omega
      obtain ⟨bInv, _, hb_inv⟩ :=
        Nat.exists_mul_mod_eq_one_of_coprime
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd_ua).symm (by omega : 1 < q)
      have hmod1 : (((u * a₀) * bInv : ℕ) : ℤ) ≡ 1 [ZMOD (q : ℤ)] := by
        change (((u * a₀) * bInv : ℕ) : ℤ) % (q : ℤ) = (1 : ℤ) % (q : ℤ)
        rw [← Int.natCast_emod, hb_inv, Int.emod_eq_of_lt (by norm_num) (by omega)]
        rfl
      apply htight hallow
      refine ⟨(bInv : ℤ), ((u * a₀ : ℕ) : ℤ), ε, σ, ?_, hε, fun i => ?_⟩
      · rw [mul_comm]; exact hmod1
      · have hmul1 := (hεmod i).mul_left (bInv : ℤ)
        have hrewL : (bInv : ℤ) * ((u : ℤ) * ((a₀ : ℤ) * (v i : ℤ))) =
            (((u * a₀) * bInv : ℕ) : ℤ) * (v i : ℤ) := by push_cast; ring
        rw [hrewL] at hmul1
        simpa [one_mul] using ((hmod1.mul_right (v i : ℤ)).symm).trans hmul1
    · simp [hg2] at hrun
  · simp [hg1] at hrun

private theorem runStreamUncovered_sound {allowTight : Bool} {K q nt spT covT invT rowMask
  maskEven fullTime fullSpread full2K : ℕ}
  {patO : List ℕ} {outStack : List Frame} (hq : Nat.Prime q)
  (hsp :
    ∀ (t : ℕ),
      1 ≤ t →
        t ≤ nt → getSp spT nt rowMask t = packChunks 8 nt fun j => if isBadClassAt K q (j + 1) t =
          true then 1 else 0)
  {v : Fin K → ℕ} (hv : IsCounterexample v) (fuel' buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov
    : ℕ)
  (restStack : List Frame) (slots active uncov sel rootExcl : ℕ) (onSpine : Bool)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩) :
  let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF;
  let buf' := buf >>> 64;
  let rem' := rem - 1;
  (runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO
    outStack fuel' buf' rem'
          chunks 0 0 0 [] restStack =
        true →
      ¬FrameRealized K q nt v
            ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ →
        ¬(DStackRealized K q dCov [] ∨
            ∃
              F' ∈
                ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
                  restStack,
              FrameRealized K q nt v F')) →
    (if
            (gAcc == 0 && wAcc == 0 && decide (1 ≤ rec64 >>> 3) && decide (rec64 >>> 3 ≤ nt) &&
                uncov >>> (rec64 >>> 3 - 1) &&& 1 == 1) =
              true then
          if (slots == 0 || getSp spT nt rowMask (rec64 >>> 3) &&& active == 0) = true then
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
              buf' rem' chunks 0 0 0 [] restStack
          else false
        else false) =
        true →
      ¬(DStackRealized K q dCov [] ∨
          ∃
            F ∈
              ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
                restStack,
            FrameRealized K q nt v F) := by
  intro rec64 buf' rem' pop_sound hrun
  set t := rec64 >>> 3
  by_cases hg1 : (gAcc == 0 && wAcc == 0 && decide (1 ≤ t) && decide (t ≤ nt) &&
      (((uncov >>> (t - 1)) &&& 1) == 1)) = true
  · simp only [hg1, ↓reduceIte] at hrun
    by_cases hg2 : ((slots == 0) || ((getSp spT nt rowMask t &&& active) == 0)) = true
    · simp only [hg2, ↓reduceIte] at hrun
      rw [shift_and_one_beq] at hg1
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg1 hg2
      obtain ⟨⟨⟨_, ht1⟩, ht2⟩, hunc_tb⟩ := hg1
      refine pop_sound hrun (fun hFR => ?_)
      obtain ⟨c₀, ⟨a₀, _, _, rfl, _⟩, hcReal⟩ := frameRealized_exists_c hFR
      have hWFc : WitnessFree K q (fun i => (a₀ : ℤ) * (v i : ℤ)) :=
        (witnessFree_of_counterexample v hv.2 q).smul (a₀ : ℤ)
      obtain ⟨i, hbad⟩ := hWFc (t : ℤ)
      have hisBad := badAt_imp_isBadClassAt hq.pos hbad
      set y₀ := classOf q ((a₀ : ℤ) * (v i : ℤ))
      have hy₀_mem : y₀ ∈ classSet q (fun i => (a₀ : ℤ) * (v i : ℤ)) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hy₀_not_sel : y₀ ∉ selSet nt sel := by
        intro hsel
        rw [hFWF.2.2.2.2 t ht1 ht2 hunc_tb y₀ hsel] at hisBad
        exact Bool.false_ne_true hisBad
      have hy₀_X : y₀ ∈ classSet q (fun i => (a₀ : ℤ) * (v i : ℤ)) \ selSet nt sel :=
        Finset.mem_sdiff.mpr ⟨hy₀_mem, hy₀_not_sel⟩
      rcases hg2 with hslots0 | hsp_and0
      · have hcard0 : (classSet q (fun i => (a₀ : ℤ) * (v i : ℤ)) \ selSet nt sel).card ≤ slots :=
          hcReal.2.2.2
        rw [hslots0] at hcard0
        have hpos : 0 < (classSet q (fun i => (a₀ : ℤ) * (v i : ℤ)) \ selSet nt sel).card :=
          Finset.card_pos.mpr ⟨y₀, hy₀_X⟩
        omega
      · obtain ⟨hy1, hy2⟩ := hcReal.1 y₀ hy₀_mem
        have hact_tb : Nat.testBit active (8 * (y₀ - 1)) = true :=
          hcReal.2.2.1 y₀ hy₀_mem hy₀_not_sel
        have hsp_tb : Nat.testBit (getSp spT nt rowMask t) (8 * (y₀ - 1)) = true := by
          rw [hsp t ht1 ht2]
          have h1 := testBit_packBytes nt
            (fun j => if isBadClassAt K q (j + 1) t then 1 else 0)
            (fun _ _ => by split_ifs <;> norm_num) (y₀ - 1) 0 (by omega) (by norm_num)
          rw [add_zero, show y₀ - 1 + 1 = y₀ by omega, hisBad] at h1
          simpa using h1
        have hand_tb := congrArg (fun n => Nat.testBit n (8 * (y₀ - 1))) hsp_and0
        rw [Nat.testBit_and, hsp_tb, hact_tb] at hand_tb
        simp at hand_tb
    · rw [Bool.eq_false_iff.mpr hg2] at hrun; simp at hrun
  · rw [Bool.eq_false_iff.mpr hg1] at hrun; simp at hrun

private theorem runStreamAccumulate_sound {allowTight : Bool} {K q nt spT covT invT rowMask
  maskEven fullTime fullSpread full2K : ℕ}
  {patO : List ℕ} {outStack : List Frame} (hq : Nat.Prime q)
  (hsp :
    ∀ (t : ℕ),
      1 ≤ t →
        t ≤ nt → getSp spT nt rowMask t = packChunks 8 nt fun j => if isBadClassAt K q (j + 1) t =
          true then 1 else 0)
  {v : Fin K → ℕ} (hv : IsCounterexample v) (fuel' : ℕ)
  (ih :
    ∀ (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (dStack : List DFrame) (stack : List
      Frame),
      (∀ F ∈ stack, FrameWF K q nt F) →
        (dStack ≠ [] → gAcc = 0 ∧ wAcc = 0) →
          (dStack = [] → ∀ (F : Frame) (rest : List Frame), stack = F :: rest →
            AccValid K q nt v F gAcc wAcc) →
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
                  buf rem chunks gAcc wAcc dCov dStack stack =
                true →
              ¬(DStackRealized K q dCov dStack ∨ ∃ F ∈ stack, FrameRealized K q nt v F))
  (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (restStack : List Frame) (slots active
    uncov sel rootExcl : ℕ)
  (onSpine : Bool)
  (hstackWF :
    ∀
      F ∈
        ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
          restStack,
      FrameWF K q nt F)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩)
  (hFacc :
    AccValid K q nt v
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ gAcc
      wAcc) :
  let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF;
  let buf' := buf >>> 64;
  let rem' := rem - 1;
  (match
        add3Planes nt uncov spT rowMask (rec64 >>> 3 &&& 8191) (rec64 >>> 16 &&& 8191) (rec64 >>>
          29 &&& 8191) gAcc
          wAcc with
      | (false, _, _) => false
      | (true, g3, w3) =>
        match addPlane nt uncov spT rowMask (rec64 >>> 42 &&& 8191) g3 w3 with
        | (false, _, _) => false
        | (true, g4, w4) =>
          runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
            patO outStack fuel' buf'
            rem' chunks g4 w4 0 []
            (⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
              restStack)) =
      true →
    ¬(DStackRealized K q dCov [] ∨
        ∃
          F ∈
            ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
              restStack,
          FrameRealized K q nt v F) := by
  intro rec64 buf' rem' hrun
  set p1 := (rec64 >>> 3) &&& 8191
  set p2 := (rec64 >>> 16) &&& 8191
  set p3 := (rec64 >>> 29) &&& 8191
  set p4 := (rec64 >>> 42) &&& 8191
  rcases h3 : add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with ⟨b3, g3, w3⟩
  cases b3 with
  | false => rw [h3] at hrun; simp at hrun
  | true =>
    rw [h3] at hrun
    dsimp only at hrun
    rcases h4 : addPlane nt uncov spT rowMask p4 g3 w3 with ⟨b4, g4, w4⟩
    cases b4 with
    | false => rw [h4] at hrun; simp at hrun
    | true =>
      rw [h4] at hrun
      dsimp only at hrun
      have hacc4 := addPlane_sound hv hq.pos hFWF hsp
        (add3Planes_sound hv hq.pos hFWF hsp hFacc h3) h4
      exact ih buf' rem' chunks g4 w4 0 []
        (⟨slots, active, uncov, sel, rootExcl, onSpine⟩ :: restStack)
        hstackWF (fun h => (h rfl).elim)
        (fun _ F' _ hst => by injection hst with hFeq _; rw [← hFeq]; exact hacc4)
        hrun

private theorem runStreamExcess_sound {allowTight : Bool} {K q nt spT covT invT rowMask maskEven
  fullTime fullSpread full2K : ℕ}
  {patO : List ℕ} {outStack : List Frame} (hq : Nat.Prime q) (hnt_hi : nt < 255)
  (hsp :
    ∀ (t : ℕ),
      1 ≤ t →
        t ≤ nt → getSp spT nt rowMask t = packChunks 8 nt fun j => if isBadClassAt K q (j + 1) t =
          true then 1 else 0)
  (hmaskEven : maskEven = packChunks 16 ((nt + 1) / 2) fun _ => 255) {v : Fin K →
    ℕ} (hv : IsCounterexample v)
  (fuel' buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (restStack : List Frame)
  (slots active uncov sel rootExcl : ℕ) (onSpine : Bool)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩)
  (hFacc :
    AccValid K q nt v
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ gAcc
      wAcc) :
  let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF;
  let buf' := buf >>> 64;
  let rem' := rem - 1;
  (runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO
    outStack fuel' buf' rem'
          chunks 0 0 0 [] restStack =
        true →
      ¬FrameRealized K q nt v
            ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ →
        ¬(DStackRealized K q dCov [] ∨
            ∃
              F' ∈
                ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
                  restStack,
              FrameRealized K q nt v F')) →
    (match
          add3Planes nt uncov spT rowMask (rec64 >>> 10 &&& 8191) (rec64 >>> 23 &&& 8191) (rec64
            >>> 36 &&& 8191) gAcc
            wAcc with
        | (false, _, _) => false
        | (true, gTot, wTot) =>
          if (decide (1 ≤ wTot) && decide (wTot ≤ 63) && decide (rec64 >>> 3 &&& 127 ≤ 64)) =
            true then
            if slots * (rec64 >>> 3 &&& 127) + lagrangianExcess gTot active maskEven (rec64 >>> 3
              &&& 127) < wTot then
              runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                full2K patO outStack fuel'
                buf' rem' chunks 0 0 0 [] restStack
            else false
          else false) =
        true →
      ¬(DStackRealized K q dCov [] ∨
          ∃
            F ∈
              ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
                restStack,
            FrameRealized K q nt v F) := by
  intro rec64 buf' rem' pop_sound hrun
  set tau := (rec64 >>> 3) &&& 127
  set p1 := (rec64 >>> 10) &&& 8191
  set p2 := (rec64 >>> 23) &&& 8191
  set p3 := (rec64 >>> 36) &&& 8191
  rcases h3 : add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with ⟨b3, gTot, wTot⟩
  cases b3 with
  | false => rw [h3] at hrun; simp at hrun
  | true =>
    rw [h3] at hrun
    dsimp only at hrun
    have haccT := add3Planes_sound hv hq.pos hFWF hsp hFacc h3
    by_cases hbounds : (decide (1 ≤ wTot) && decide (wTot ≤ 63) && decide (tau ≤ 64)) = true
    · simp only [hbounds, ↓reduceIte] at hrun
      by_cases hprune : slots * tau + lagrangianExcess gTot active maskEven tau < wTot
      · simp only [hprune, ↓reduceIte] at hrun
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
        obtain ⟨⟨_, hw63⟩, htau64⟩ := hbounds
        refine pop_sound hrun (fun hFR => ?_)
        obtain ⟨c₀, hcIn, hcReal⟩ := frameRealized_exists_c hFR
        obtain ⟨_, g, hg_le, hgTot, hg_sum⟩ := haccT
        obtain ⟨act, hact01, hact_eq⟩ := hFWF.1
        dsimp only at hact_eq
        have hex_eq := lagrangianExcess_eq hnt_hi htau64
          (fun j hj => le_trans (hg_le j hj) hw63) hact01 hgTot hact_eq hmaskEven
        have hlo : wTot ≤ ∑ y ∈ classSet q c₀ \ selSet nt sel, g (y - 1) :=
          hg_sum c₀ hcIn hcReal
        have hX_act : ∀ y ∈ classSet q c₀ \ selSet nt sel, act (y - 1) = 1 := by
          intro y hy
          rcases Finset.mem_sdiff.mp hy with ⟨hyS, hy_not⟩
          obtain ⟨hy1, hy2⟩ := hcReal.1 y hyS
          have htb : Nat.testBit active (8 * (y - 1)) = true := hcReal.2.2.1 y hyS hy_not
          rw [hact_eq, ← add_zero (8 * (y - 1)),
            testBit_packBytes nt act (fun j hj => by have := hact01 j hj; omega)
              (y - 1) 0 (by omega) (by norm_num)] at htb
          have ha_le := hact01 (y - 1) (by omega)
          rcases (by omega : act (y - 1) = 0 ∨ act (y - 1) = 1) with h0 | h1
          · simp [h0] at htb
          · exact h1
        have hcard_le : (classSet q c₀ \ selSet nt sel).card ≤ slots := hcReal.2.2.2
        have hhi := lagrangian_upper_of_sdiff (tau := tau) (g := g)
          (fun y hy => hcReal.1 y (Finset.mem_sdiff.mp hy).1)
          hX_act hcard_le
        rw [← hex_eq] at hhi
        omega
      · simp [hprune] at hrun
    · simp [hbounds] at hrun

private theorem runStreamEliminate_sound {allowTight : Bool} {K q nt spT covT invT rowMask
  maskEven fullTime fullSpread full2K : ℕ}
  {patO : List ℕ} {outStack : List Frame} (hq : Nat.Prime q) (hnt_hi : nt < 255)
  (hsp :
    ∀ (t : ℕ),
      1 ≤ t →
        t ≤ nt → getSp spT nt rowMask t = packChunks 8 nt fun j => if isBadClassAt K q (j + 1) t =
          true then 1 else 0)
  (hmaskEven : maskEven = packChunks 16 ((nt + 1) / 2) fun _ => 255) {v : Fin K →
    ℕ} (hv : IsCounterexample v)
  (fuel' : ℕ)
  (ih :
    ∀ (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (dStack : List DFrame) (stack : List
      Frame),
      (∀ F ∈ stack, FrameWF K q nt F) →
        (dStack ≠ [] → gAcc = 0 ∧ wAcc = 0) →
          (dStack = [] → ∀ (F : Frame) (rest : List Frame), stack = F :: rest →
            AccValid K q nt v F gAcc wAcc) →
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
                  buf rem chunks gAcc wAcc dCov dStack stack =
                true →
              ¬(DStackRealized K q dCov dStack ∨ ∃ F ∈ stack, FrameRealized K q nt v F))
  (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (restStack : List Frame)
  (hrestWF : ∀ F' ∈ restStack, FrameWF K q nt F') (slots active uncov sel rootExcl : ℕ) (onSpine :
    Bool)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩)
  (hFacc :
    AccValid K q nt v
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ gAcc
      wAcc) :
  let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF;
  let buf' := buf >>> 64;
  let rem' := rem - 1;
  (match
        add3Planes nt uncov spT rowMask (rec64 >>> 17 &&& 8191) (rec64 >>> 30 &&& 8191) (rec64 >>>
          43 &&& 8191) gAcc
          wAcc with
      | (false, _, _) => false
      | (true, gTot, wTot) =>
        if
            (decide (1 ≤ slots) && decide (1 ≤ wTot) && decide (wTot ≤ 63) &&
              decide (rec64 >>> 3 &&& 127 ≤ 64) &&
                  decide (1 ≤ rec64 >>> 10 &&& 127) &&
                decide (rec64 >>> 10 &&& 127 ≤ 64)) =
              true then
          if
              (slots - 1) * (rec64 >>> 3 &&& 127) + lagrangianExcess gTot active maskEven (rec64
                >>> 3 &&& 127) +
                  (rec64 >>> 10 &&& 127) ≤
                wTot then
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
              buf' rem' chunks 0 0 0 []
              ({ slots := slots,
                  active := ((gTot &&& 127 * active) + (128 - (rec64 >>> 10 &&& 127)) * active)
                    >>> 7 &&& active,
                  uncov := uncov, sel := sel, rootExcl := rootExcl, onSpine := onSpine } ::
                restStack)
          else false
        else false) =
      true →
    ¬(DStackRealized K q dCov [] ∨
        ∃
          F ∈
            ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
              restStack,
          FrameRealized K q nt v F) := by
  intro rec64 buf' rem' hrun
  set tau1 := (rec64 >>> 3) &&& 127
  set req := (rec64 >>> 10) &&& 127
  set p1 := (rec64 >>> 17) &&& 8191
  set p2 := (rec64 >>> 30) &&& 8191
  set p3 := (rec64 >>> 43) &&& 8191
  rcases h3 : add3Planes nt uncov spT rowMask p1 p2 p3 gAcc wAcc with ⟨b3, gTot, wTot⟩
  cases b3 with
  | false => rw [h3] at hrun; simp at hrun
  | true =>
    rw [h3] at hrun
    dsimp only at hrun
    have haccT := add3Planes_sound hv hq.pos hFWF hsp hFacc h3
    by_cases hbounds : (decide (1 ≤ slots) && decide (1 ≤ wTot) && decide (wTot ≤ 63) &&
        decide (tau1 ≤ 64) && decide (1 ≤ req) && decide (req ≤ 64)) = true
    · simp only [hbounds, ↓reduceIte] at hrun
      by_cases hdom : (slots - 1) * tau1 + lagrangianExcess gTot active maskEven tau1 + req ≤ wTot
      · simp only [hdom, ↓reduceIte] at hrun
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
        obtain ⟨⟨⟨⟨⟨hslots1, _⟩, hw63⟩, htau64⟩, hreq1⟩, hreq64⟩ := hbounds
        set dReq := (gTot &&& (127 * active)) + (128 - req) * active
        set act' := (dReq >>> 7) &&& active
        let F' : Frame := ⟨slots, act', uncov, sel, rootExcl, onSpine⟩
        obtain ⟨_, g, hg_le, hgTot, hg_sum⟩ := haccT
        obtain ⟨act, hact01, hact_eq⟩ := hFWF.1
        dsimp only at hact_eq
        have hg63 : ∀ j < nt, g j ≤ 63 := fun j hj => le_trans (hg_le j hj) hw63
        have hg256 : ∀ j < nt, g j < 256 := fun j hj => by have := hg63 j hj; omega
        let dFun : ℕ → ℕ := fun j => (g j &&& (127 * act j)) + (128 - req) * act j
        have hdFun_val : ∀ j < nt, dFun j = if act j = 1 then g j + 128 - req else 0 := by
          intro j hj
          dsimp only [dFun]
          have ha := hact01 j hj
          have hgj := hg63 j hj
          rcases (by omega : act j = 0 ∨ act j = 1) with h0 | h1
          · simp [h0]
          · rw [h1, mul_one, mul_one]
            have hand127 : g j &&& 127 = g j := by
              rw [show (127 : ℕ) = 2 ^ 7 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hand127]; simp; omega
        have hdFun_lt : ∀ j < nt, dFun j < 256 := fun j hj => by
          rw [hdFun_val j hj]; have := hg63 j hj; split_ifs <;> omega
        have hact'_pack : act' = packChunks 8 nt (fun j => (dFun j / 128) &&& act j) := by
          have hd_eq : dReq = packChunks 8 nt dFun := by
            dsimp only [dReq, dFun]
            rw [hgTot, hact_eq, packBytes_smul, packBytes_smul,
              packBytes_and nt g _ hg256 (fun j hj => by have := hact01 j hj; omega),
              packBytes_add]
          dsimp only [act']
          rw [hd_eq, hact_eq]
          exact packBytes_shift7_and_act nt dFun act hdFun_lt hact01
        have hF'WF : FrameWF K q nt F' := by
          refine ⟨⟨fun j => (dFun j / 128) &&& act j,
            fun j hj => le_trans Nat.and_le_right (hact01 j hj), hact'_pack⟩,
            hFWF.2.1, fun j hj hsel => ?_, hFWF.2.2.2.1, hFWF.2.2.2.2⟩
          dsimp only [F', act']
          have h0 : Nat.testBit active (8 * j) = false := hFWF.2.2.1 j hj hsel
          rw [Nat.testBit_and, h0, Bool.and_false]
        have hC_step : ∀ c, InOrb K q v c →
            CRealizesFrame K q nt ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ c →
            CRealizesFrame K q nt F' c := by
          intro c hcIn hcReal
          refine ⟨hcReal.1, hcReal.2.1, fun y₀ hy₀S hy₀_not => ?_, hcReal.2.2.2⟩
          obtain ⟨hy₀1, hy₀2⟩ := hcReal.1 y₀ hy₀S
          have hX_act : ∀ y ∈ classSet q c \ selSet nt sel, act (y - 1) = 1 := by
            intro y hy
            rcases Finset.mem_sdiff.mp hy with ⟨hyS, hy_not⟩
            obtain ⟨hy1, hy2⟩ := hcReal.1 y hyS
            have htb : Nat.testBit active (8 * (y - 1)) = true := hcReal.2.2.1 y hyS hy_not
            rw [hact_eq, ← add_zero (8 * (y - 1)),
              testBit_packBytes nt act (fun j hj => by have := hact01 j hj; omega)
                (y - 1) 0 (by omega) (by norm_num)] at htb
            have := hact01 (y - 1) (by omega)
            rcases (by omega : act (y - 1) = 0 ∨ act (y - 1) = 1) with h0 | h1
            · simp [h0] at htb
            · exact h1
          have hy₀_X : y₀ ∈ classSet q c \ selSet nt sel :=
            Finset.mem_sdiff.mpr ⟨hy₀S, hy₀_not⟩
          have hact_y₀ : act (y₀ - 1) = 1 := hX_act y₀ hy₀_X
          have hreq_le : req ≤ g (y₀ - 1) := by
            by_contra hlt_req
            have hex_eq := lagrangianExcess_eq hnt_hi htau64 hg63 hact01
              hgTot hact_eq hmaskEven
            have hlo : wTot ≤ ∑ y ∈ classSet q c \ selSet nt sel, g (y - 1) :=
              hg_sum c hcIn hcReal
            have hsplit : ∑ y ∈ classSet q c \ selSet nt sel, g (y - 1) =
                g (y₀ - 1) + ∑ y ∈ (classSet q c \ selSet nt sel).erase y₀, g (y - 1) :=
              (Finset.add_sum_erase _ (fun y => g (y - 1)) hy₀_X).symm
            have herase_card : ((classSet q c \ selSet nt sel).erase y₀).card ≤ slots - 1 := by
              rw [Finset.card_erase_of_mem hy₀_X]
              have hcard_c : (classSet q c \ selSet nt sel).card ≤ slots := hcReal.2.2.2
              omega
            have hhi := lagrangian_upper_of_sdiff (tau := tau1) (g := g)
              (fun y hy => hcReal.1 y (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy)).1)
              (fun y hy => hX_act y (Finset.mem_of_mem_erase hy))
              herase_card
            rw [← hex_eq] at hhi
            omega
          dsimp only [F']
          rw [hact'_pack, ← add_zero (8 * (y₀ - 1)),
            testBit_packBytes nt _ (fun j hj => by
              have : ((dFun j / 128) &&& act j) ≤ 1 :=
                le_trans Nat.and_le_right (hact01 j hj)
              omega) (y₀ - 1) 0 (by omega) (by norm_num),
            hdFun_val (y₀ - 1) (by omega), hact_y₀]
          simp only [↓reduceIte]
          have hdiv1 : (g (y₀ - 1) + 128 - req) / 128 = 1 :=
            Nat.div_eq_of_lt_le (by omega) (by have := hg63 (y₀ - 1) (by omega); omega)
          rw [hdiv1]; rfl
        have hnot' := ih buf' rem' chunks 0 0 0 [] (F' :: restStack)
          (fun F'' hmem => by
            rcases List.mem_cons.mp hmem with rfl | hr
            · exact hF'WF
            · exact hrestWF F'' hr)
          (fun h => (h rfl).elim)
          (fun _ F'' _ _ => accValid_zero K q nt v F'')
          hrun
        rintro (hds | ⟨F'', hmem, hFR⟩)
        · exact hds
        · rcases List.mem_cons.mp hmem with rfl | hr
          · apply hnot' (Or.inr ⟨F', List.mem_cons_self .., ?_⟩)
            obtain ⟨hre_orb, hbody⟩ := hFR
            refine ⟨hre_orb, ?_⟩
            dsimp only [F']
            cases onSpine
            · simp only [Bool.false_eq_true, ↓reduceIte] at hbody ⊢
              obtain ⟨c, hcIn, hcReal⟩ := hbody
              exact ⟨c, hcIn, hC_step c hcIn hcReal⟩
            · simp only [↓reduceIte] at hbody ⊢
              exact ⟨hbody.1, fun c hcIn => hC_step c hcIn (hbody.2 c hcIn)⟩
          · exact hnot' (Or.inr ⟨F'', List.mem_cons_of_mem _ hr, hFR⟩)
      · simp [hdom] at hrun
    · simp [hbounds] at hrun

private theorem streamIncludeFrame_wellFormed {K q nt covT invT fullTime fullSpread : ℕ}
  (hcov :
    ∀ (x : ℕ),
      1 ≤ x →
        x ≤ nt →
          getCov covT nt fullTime x = packChunks 1 nt fun t0 => if isBadClassAt K q x (t0 + 1) =
            true then 1 else 0)
  (hfullTime : fullTime = 1 <<< nt - 1) (hfullSpread : fullSpread = packChunks 8 nt fun _ => 1)
  (x slots active uncov sel rootExcl : ℕ) (onSpine : Bool)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩) (hx2 : 2 ≤ x) :
  let laneBit := 1 <<< (8 * (x - 1));
  x ≤ nt →
    sel.testBit (x - 1) = false →
      let actBase := active ^^^ laneBit;
      let killInc := if (rootExcl == 0) = true then 0 else symKillSpread q nt x invT rootExcl;
      let actInc := actBase &&& (fullSpread ^^^ killInc);
      let uncInc := uncov &&& (fullTime ^^^ getCov covT nt fullTime x);
      let selInc := sel ||| 1 <<< (x - 1);
      let incF :=
        { slots := slots - 1, active := actInc, uncov := uncInc, sel := selInc, rootExcl :=
          rootExcl,
          onSpine := false };
      ∀ (actB : ℕ → ℕ),
        (∀ j < nt, actB j ≤ 1) →
          actBase = packChunks 8 nt actB →
            actBase.testBit (8 * (x - 1)) = false →
              ∀ (kf : ℕ → ℕ),
                (∀ j < nt, kf j ≤ 1) →
                  killInc = packChunks 8 nt kf →
                    selSet nt selInc = insert x (selSet nt sel) → FrameWF K q nt incF := by
  intro laneBit hxnt hsel_x_false actBase killInc actInc uncInc selInc incF actB hactB01 hactB_eq
    hactBase_x_false kf hkf01 hkf_eq hselInc_eq
  refine ⟨?_, ?_, ?_, hFWF.2.2.2.1, ?_⟩
  · refine ⟨fun j => actB j &&& (1 ^^^ kf j), fun j hj => ?_, ?_⟩
    · exact le_trans Nat.and_le_left (hactB01 j hj)
    · dsimp only [incF, actInc]
      rw [hactB_eq, hfullSpread, hkf_eq,
        packBytes_xor nt _ _ (fun _ _ => by norm_num)
          (fun j hj => by have := hkf01 j hj; omega),
        packBytes_and nt _ _ (fun j hj => by have := hactB01 j hj; omega)
          (fun j hj => by
            have := hkf01 j hj
            rcases (by omega : kf j = 0 ∨ kf j = 1) with h | h <;> simp [h])]
  · intro k hk
    dsimp only [incF, selInc]
    have h0 : Nat.testBit sel k = false := hFWF.2.1 k hk
    rw [Nat.testBit_or, h0, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_false (by omega)]
    rfl
  · intro j hj hsel_j
    dsimp only [incF, selInc, actInc] at hsel_j ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq] at hsel_j
    rw [Nat.testBit_and]
    rcases hsel_j with hold | rfl
    · have h0 : Nat.testBit active (8 * j) = false := hFWF.2.2.1 j hj hold
      have hne : x - 1 ≠ j := fun h => by
        rw [← h] at hold; rw [hsel_x_false] at hold; exact Bool.false_ne_true hold
      dsimp only [actBase, laneBit]
      rw [Nat.testBit_xor, h0, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_false (by omega)]
      rfl
    · rw [hactBase_x_false, Bool.false_and]
  · intro t ht1 ht2 hunc_t y hy
    dsimp only [incF] at hunc_t hy
    rw [hselInc_eq, Finset.mem_insert] at hy
    dsimp only [uncInc] at hunc_t
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor] at hunc_t
    obtain ⟨hunc_old, hnot_x⟩ := hunc_t
    rcases hy with hy_eq | hold
    · subst y
      have hft : Nat.testBit fullTime (t - 1) = true := by
        rw [hfullTime, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      rw [hft, hcov x (by omega) hxnt,
        testBit_packBits nt _ (fun _ _ => by split_ifs <;> norm_num) (by omega),
        show t - 1 + 1 = t by omega] at hnot_x
      cases hbad_xt : isBadClassAt K q x t
      · rfl
      · simp [hbad_xt] at hnot_x
    · exact hFWF.2.2.2.2 t ht1 ht2 hunc_old y hold

private theorem streamExcludeFrame_wellFormed {K q nt invT fullSpread : ℕ}
  (hinv :
    ∀ (x : ℕ), 1 ≤ x → x ≤ nt → 1 ≤ getInv invT x ∧ getInv invT x ≤ nt ∧ SpecVM.foldedMod q (x *
      getInv invT x) = 1)
  (hfullSpread : fullSpread = packChunks 8 nt fun _ => 1) (x slots active uncov sel rootExcl : ℕ)
    (onSpine : Bool)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩) (hx2 : 2 ≤ x) :
  let laneBit := 1 <<< (8 * (x - 1));
  x ≤ nt →
    let actBase := active ^^^ laneBit;
    let excPair :=
      if onSpine = true then
        let invX := getInv invT x;
        let invBit := 1 <<< (8 * (invX - 1));
        (actBase &&& (fullSpread ^^^ invBit), rootExcl ||| 1 <<< (x - 1))
      else (actBase, rootExcl);
    let excF :=
      { slots := slots, active := excPair.1, uncov := uncov, sel := sel, rootExcl := excPair.2,
        onSpine := onSpine };
    ∀ (actB : ℕ → ℕ),
      (∀ j < nt, actB j ≤ 1) →
        actBase = packChunks 8 nt actB → actBase.testBit (8 * (x - 1)) = false →
          FrameWF K q nt excF := by
  intro laneBit hxnt actBase excPair excF actB hactB01 hactB_eq hactBase_x_false
  refine ⟨?_, hFWF.2.1, ?_, ?_, hFWF.2.2.2.2⟩
  · dsimp only [excF, excPair]
    cases onSpine
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨actB, hactB01, hactB_eq⟩
    · simp only [↓reduceIte]
      obtain ⟨hinv1, hinv2, _⟩ := hinv x (by omega) hxnt
      let iBit : ℕ → ℕ := fun j => if j = getInv invT x - 1 then 1 else 0
      refine ⟨fun j => actB j &&& (1 ^^^ iBit j),
        fun j hj => le_trans Nat.and_le_left (hactB01 j hj), ?_⟩
      rw [hactB_eq, hfullSpread, packBytes_single nt (getInv invT x - 1) (by omega),
        packBytes_xor nt _ iBit (fun _ _ => by norm_num)
          (fun j _ => by dsimp [iBit]; split_ifs <;> norm_num),
        packBytes_and nt _ _ (fun j hj => by have := hactB01 j hj; omega)
          (fun j _ => by dsimp [iBit]; split_ifs <;> norm_num)]
  · intro j hj hsel_j
    dsimp only [excF, excPair]
    have h0 : Nat.testBit actBase (8 * j) = false := by
      by_cases heq : j = x - 1
      · subst heq; exact hactBase_x_false
      · dsimp only [actBase, laneBit]
        have h1 : Nat.testBit active (8 * j) = false := hFWF.2.2.1 j hj hsel_j
        rw [Nat.testBit_xor, h1, Nat.one_shiftLeft,
          Nat.testBit_two_pow, decide_eq_false (by omega)]
        rfl
    cases onSpine <;> simp [h0]
  · intro k hk
    dsimp only [excF, excPair]
    have hre_k : Nat.testBit rootExcl k = false := hFWF.2.2.2.1 k hk
    cases onSpine
    · exact hre_k
    · have hne_xk : ¬ (x - 1 = k) := by omega
      simp [hre_k, Nat.one_shiftLeft, hne_xk]

private theorem streamIncludeFrame_realized {K q nt covT invT fullTime fullSpread : ℕ} (hq :
  Nat.Prime q)
  (hnt_eq : nt = (q - 1) / 2)
  (hinv :
    ∀ (x : ℕ), 1 ≤ x → x ≤ nt → 1 ≤ getInv invT x ∧ getInv invT x ≤ nt ∧ SpecVM.foldedMod q (x *
      getInv invT x) = 1)
  (hfullSpread : fullSpread = packChunks 8 nt fun _ => 1) {v : Fin K → ℕ} (hq3 : 3 ≤ q) (hqodd : q
    % 2 = 1)
  (x slots active uncov sel rootExcl : ℕ) (onSpine : Bool)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩) (hx2 : 2 ≤ x) (hxnt : x ≤ nt) :
  let laneBit := 1 <<< (8 * (x - 1));
  x ∉ selSet nt sel →
    let actBase := active ^^^ laneBit;
    let killInc := if (rootExcl == 0) = true then 0 else symKillSpread q nt x invT rootExcl;
    let actInc := actBase &&& (fullSpread ^^^ killInc);
    let uncInc := uncov &&& (fullTime ^^^ getCov covT nt fullTime x);
    let selInc := sel ||| 1 <<< (x - 1);
    let incF :=
      { slots := slots - 1, active := actInc, uncov := uncInc, sel := selInc, rootExcl :=
        rootExcl, onSpine := false };
    selSet nt selInc = insert x (selSet nt sel) →
      (∀ (c : Fin K → ℤ), InOrb K q v c → ∀ b < nt, rootExcl.testBit b = true →
        b + 1 ∉ classSet q c) →
        ∀ (c₀ : Fin K → ℤ),
          InOrb K q v c₀ →
            CRealizesFrame K q nt
                ⟨slots, active, uncov, sel, rootExcl, onSpine⟩
                c₀ →
              x ∈ classSet q c₀ → FrameRealized K q nt v incF := by
  intro laneBit hx_not_sel actBase killInc actInc uncInc selInc incF hselInc_eq hre_orb c₀ hc₀In
    hc₀Real hx_c₀
  refine ⟨hre_orb, ?_⟩
  dsimp only [incF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨c₀, hc₀In, hc₀Real.1, ?_, ?_, ?_⟩
  · rw [hselInc_eq]
    exact Finset.insert_subset_iff.mpr ⟨hx_c₀, hc₀Real.2.1⟩
  · intro y hyS hy_not
    rw [hselInc_eq, Finset.mem_insert, not_or] at hy_not
    obtain ⟨hy_ne_x, hy_not_old⟩ := hy_not
    obtain ⟨hy1, hy2⟩ := hc₀Real.1 y hyS
    have hactB_y : Nat.testBit actBase (8 * (y - 1)) = true := by
      dsimp only [actBase, laneBit]
      have h0 : Nat.testBit active (8 * (y - 1)) = true :=
        hc₀Real.2.2.1 y hyS hy_not_old
      rw [Nat.testBit_xor, h0, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_false (by omega)]
      rfl
    have hfs_y : Nat.testBit fullSpread (8 * (y - 1)) = true := by
      rw [hfullSpread, ← add_zero (8 * (y - 1)),
        testBit_packBytes nt (fun _ => 1) (fun _ _ => by norm_num)
          (y - 1) 0 (by omega) (by norm_num)]
      rfl
    have hkill_y : Nat.testBit killInc (8 * (y - 1)) = false := by
      cases hkb : Nat.testBit killInc (8 * (y - 1)) with
      | false => rfl
      | true =>
        exfalso
        dsimp only [killInc] at hkb
        by_cases hre0 : (rootExcl == 0) = true
        · simp [hre0] at hkb
        · have hre0f : (rootExcl == 0) = false := Bool.eq_false_iff.mpr hre0
          simp only [hre0f, Bool.false_eq_true, ↓reduceIte] at hkb
          rcases symKillSpread_go_imp q invT x nt rootExcl 0 (8 * (y - 1)) hkb with
            h0 | ⟨b, hb_re, h8eq⟩
          · simp at h0
          · have hb_lt : b < nt := by
              by_contra hge
              have hre_f : Nat.testBit rootExcl b = false :=
                hFWF.2.2.2.1 b (by omega)
              rw [hre_f] at hb_re
              exact Bool.false_ne_true hb_re
            obtain ⟨hi1, hi2, hi_eq⟩ := hinv (b + 1) (by omega) (by omega)
            set z := SpecVM.foldedMod q (x * getInv invT (b + 1)) with hz_def
            have hnd_xz : ¬ q ∣ x * getInv invT (b + 1) := by
              intro hd
              rcases hq.dvd_mul.mp hd with h1 | h2
              · have := Nat.le_of_dvd (by omega : 1 ≤ x) h1; omega
              · have := Nat.le_of_dvd hi1 h2; omega
            obtain ⟨hz1, hz2⟩ := vm_foldedMod_bounds hq3 hqodd hnd_xz
            rw [← hnt_eq] at hz2
            have hyz : y = z := by omega
            have hz_c₀ : z ∈ classSet q c₀ := hyz ▸ hyS
            obtain ⟨hzInv1, hzInv2, hzInv_eq⟩ := hinv z hz1 hz2
            have hcomm_z : SpecVM.foldedMod q (getInv invT z * z) = 1 := by
              rwa [mul_comm]
            obtain ⟨c', hc'In, hc'Img⟩ :=
              inOrb_smul_unit hq hc₀In hzInv1 (by omega) hz_c₀ hcomm_z
            have hhit := hc'Img x hx_c₀
            have hcancel := foldedMod_inv_cancel hq3 (by omega : 1 ≤ b + 1)
              (by omega : b + 1 ≤ (q - 1) / 2) hi_eq hz_def hzInv_eq
            rw [hcancel] at hhit
            exact hre_orb c' hc'In b hb_lt hb_re hhit
    dsimp only [actInc]
    rw [Nat.testBit_and, hactB_y, Bool.true_and,
      Nat.testBit_xor, hfs_y, hkill_y]
    rfl
  · dsimp only [incF]
    rw [hselInc_eq]
    have hsdiff_eq : classSet q c₀ \ insert x (selSet nt sel) =
        (classSet q c₀ \ selSet nt sel).erase x := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    rw [hsdiff_eq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hx_c₀, hx_not_sel⟩)]
    have hcard_c₀ : (classSet q c₀ \ selSet nt sel).card ≤ slots := hc₀Real.2.2.2
    omega

private theorem runStreamBranch_sound {allowTight : Bool} {K q nt spT covT invT rowMask maskEven
  fullTime fullSpread full2K : ℕ}
  {patO : List ℕ} {outStack : List Frame} (hq : Nat.Prime q) (hnt_eq : nt = (q - 1) / 2)
  (hcov :
    ∀ (x : ℕ),
      1 ≤ x →
        x ≤ nt →
          getCov covT nt fullTime x = packChunks 1 nt fun t0 => if isBadClassAt K q x (t0 + 1) =
            true then 1 else 0)
  (hinv :
    ∀ (x : ℕ), 1 ≤ x → x ≤ nt → 1 ≤ getInv invT x ∧ getInv invT x ≤ nt ∧ SpecVM.foldedMod q (x *
      getInv invT x) = 1)
  (hfullTime : fullTime = 1 <<< nt - 1) (hfullSpread : fullSpread = packChunks 8 nt fun _ =>
    1) {v : Fin K → ℕ}
  (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) (fuel' : ℕ)
  (ih :
    ∀ (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (dStack : List DFrame) (stack : List
      Frame),
      (∀ F ∈ stack, FrameWF K q nt F) →
        (dStack ≠ [] → gAcc = 0 ∧ wAcc = 0) →
          (dStack = [] → ∀ (F : Frame) (rest : List Frame), stack = F :: rest →
            AccValid K q nt v F gAcc wAcc) →
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
                  buf rem chunks gAcc wAcc dCov dStack stack =
                true →
              ¬(DStackRealized K q dCov dStack ∨ ∃ F ∈ stack, FrameRealized K q nt v F))
  (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (restStack : List Frame)
  (hrestWF : ∀ F' ∈ restStack, FrameWF K q nt F') (slots active uncov sel rootExcl : ℕ) (onSpine :
    Bool)
  (hFWF :
    FrameWF K q nt
      ⟨slots, active, uncov, sel, rootExcl, onSpine⟩) :
  let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF;
  let buf' := buf >>> 64;
  let rem' := rem - 1;
  (if
          (gAcc == 0 && wAcc == 0 && decide (1 ≤ slots) && decide (2 ≤ rec64 >>> 3) &&
            decide (rec64 >>> 3 ≤ nt)) =
            true then
        if (active &&& 1 <<< (8 * (rec64 >>> 3 - 1)) == 1 <<< (8 * (rec64 >>> 3 - 1))) = true then
          runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
            patO outStack fuel' buf'
            rem' chunks 0 0 0 []
            ({ slots := slots - 1,
                active :=
                  (active ^^^ 1 <<< (8 * (rec64 >>> 3 - 1))) &&&
                    (fullSpread ^^^
                      if (rootExcl == 0) = true then 0 else symKillSpread q nt (rec64 >>> 3) invT
                        rootExcl),
                uncov := uncov &&& (fullTime ^^^ getCov covT nt fullTime (rec64 >>> 3)),
                sel := sel ||| 1 <<< (rec64 >>> 3 - 1), rootExcl := rootExcl, onSpine := false } ::
              { slots := slots,
                  active :=
                    (if onSpine = true then
                        ((active ^^^ 1 <<< (8 * (rec64 >>> 3 - 1))) &&&
                            (fullSpread ^^^ 1 <<< (8 * (getInv invT (rec64 >>> 3) - 1))),
                          rootExcl ||| 1 <<< (rec64 >>> 3 - 1))
                      else (active ^^^ 1 <<< (8 * (rec64 >>> 3 - 1)), rootExcl)).1,
                  uncov := uncov, sel := sel,
                  rootExcl :=
                    (if onSpine = true then
                        ((active ^^^ 1 <<< (8 * (rec64 >>> 3 - 1))) &&&
                            (fullSpread ^^^ 1 <<< (8 * (getInv invT (rec64 >>> 3) - 1))),
                          rootExcl ||| 1 <<< (rec64 >>> 3 - 1))
                      else (active ^^^ 1 <<< (8 * (rec64 >>> 3 - 1)), rootExcl)).2,
                  onSpine := onSpine } ::
                restStack)
        else false
      else false) =
      true →
    ¬(DStackRealized K q dCov [] ∨
        ∃
          F ∈
            ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
              restStack,
          FrameRealized K q nt v F) := by
  intro rec64 buf' rem' hrun
  set x := rec64 >>> 3
  by_cases hg1 : (gAcc == 0 && wAcc == 0 && decide (1 ≤ slots) && decide (2 ≤ x) &&
    decide (x ≤ nt)) = true
  · simp only [hg1, ↓reduceIte] at hrun
    set laneBit := 1 <<< (8 * (x - 1))
    by_cases hg2 : ((active &&& laneBit) == laneBit) = true
    · simp only [hg2, ↓reduceIte] at hrun
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg1 hg2
      obtain ⟨⟨⟨_, hslots1⟩, hx2⟩, hxnt⟩ := hg1
      have hact_x : Nat.testBit active (8 * (x - 1)) = true := by
        have h1 := congrArg (fun n => Nat.testBit n (8 * (x - 1))) hg2
        dsimp only [laneBit] at h1
        rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow,
          decide_eq_true rfl, Bool.and_true] at h1
        exact h1
      have hsel_x_false : Nat.testBit sel (x - 1) = false := by
        cases hsb : Nat.testBit sel (x - 1) with
        | false => rfl
        | true =>
          have hf : Nat.testBit active (8 * (x - 1)) = false :=
            hFWF.2.2.1 (x - 1) (by omega) hsb
          rw [hact_x] at hf; exact hf
      have hx_not_sel : x ∉ selSet nt sel := by
        simp [selSet, hsel_x_false]
      set actBase := active ^^^ laneBit
      set killInc := if rootExcl == 0 then 0 else symKillSpread q nt x invT rootExcl
      set actInc := actBase &&& (fullSpread ^^^ killInc)
      set uncInc := uncov &&& (fullTime ^^^ getCov covT nt fullTime x)
      set selInc := sel ||| (1 <<< (x - 1))
      let incF : Frame := ⟨slots - 1, actInc, uncInc, selInc, rootExcl, false⟩
      let excPair : ℕ × ℕ :=
        if onSpine then
          let invX := getInv invT x
          let invBit := 1 <<< (8 * (invX - 1))
          (actBase &&& (fullSpread ^^^ invBit), rootExcl ||| (1 <<< (x - 1)))
        else
          (actBase, rootExcl)
      let excF : Frame := ⟨slots, excPair.1, uncov, sel, excPair.2, onSpine⟩
      obtain ⟨act, hact01, hact_eq⟩ := hFWF.1
      dsimp only at hact_eq
      have hactBase_pack : ∃ actB : ℕ → ℕ, (∀ j < nt, actB j ≤ 1) ∧
          actBase = packChunks 8 nt actB := by
        refine ⟨fun j => act j ^^^ (if j = x - 1 then 1 else 0), fun j hj => ?_, ?_⟩
        · dsimp only
          have := hact01 j hj
          split_ifs <;> (rcases (by omega : act j = 0 ∨ act j = 1) with h | h <;> rw [h] <;> decide)
        · dsimp only [actBase, laneBit]
          rw [hact_eq, packBytes_single nt (x - 1) (by omega),
            packBytes_xor nt act _ (fun j hj => by have := hact01 j hj; omega)
              (fun _ _ => by split_ifs <;> norm_num)]
      obtain ⟨actB, hactB01, hactB_eq⟩ := hactBase_pack
      have hactBase_x_false : Nat.testBit actBase (8 * (x - 1)) = false := by
        dsimp only [actBase, laneBit]
        rw [Nat.testBit_xor, hact_x, Nat.one_shiftLeft, Nat.testBit_two_pow,
          decide_eq_true rfl]
        rfl
      have hkill_pack : ∃ kf : ℕ → ℕ, (∀ j < nt, kf j ≤ 1) ∧
          killInc = packChunks 8 nt kf := by
        dsimp only [killInc]
        by_cases hre0 : (rootExcl == 0) = true
        · simp only [hre0, ↓reduceIte]
          exact ⟨fun _ => 0, fun _ _ => Nat.zero_le 1, (packBytes_zero nt).symm⟩
        · have hre0f : (rootExcl == 0) = false := Bool.eq_false_iff.mpr hre0
          simp only [hre0f, Bool.false_eq_true, ↓reduceIte]
          exact symKillSpread_packBytes q nt x invT rootExcl
            (fun y hy1 hy2 => ⟨(hinv y hy1 hy2).1, (hinv y hy1 hy2).2.1⟩)
            hq hq3 hnt_eq hFWF.2.2.2.1 (by omega) hxnt
      obtain ⟨kf, hkf01, hkf_eq⟩ := hkill_pack
      have hselInc_eq : selSet nt selInc = insert x (selSet nt sel) := by
        ext y
        simp only [selSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          selInc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hy1, hy2⟩, hsel_y | heq⟩
          · exact Or.inr ⟨⟨hy1, hy2⟩, hsel_y⟩
          · exact Or.inl (by omega)
        · rintro (rfl | ⟨⟨hy1, hy2⟩, hsel_y⟩)
          · exact ⟨⟨by omega, hxnt⟩, Or.inr rfl⟩
          · exact ⟨⟨hy1, hy2⟩, Or.inl hsel_y⟩
      have hincWF : FrameWF K q nt incF := by
        exact streamIncludeFrame_wellFormed hcov hfullTime hfullSpread x slots active uncov sel
          rootExcl onSpine hFWF hx2 hxnt hsel_x_false actB hactB01 hactB_eq hactBase_x_false kf
          hkf01 hkf_eq hselInc_eq
      have hexcWF : FrameWF K q nt excF := by
        exact streamExcludeFrame_wellFormed hinv hfullSpread x slots active uncov sel rootExcl
          onSpine hFWF hx2 hxnt actB hactB01 hactB_eq hactBase_x_false
      have hinc_of_mem :
          (∀ c, InOrb K q v c → ∀ b < nt, Nat.testBit rootExcl b = true → b + 1 ∉ classSet q c) →
          ∀ c₀, InOrb K q v c₀ →
            CRealizesFrame K q nt ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ c₀ →
            x ∈ classSet q c₀ →
            FrameRealized K q nt v incF := by
        intro hre_orb c₀ hc₀In hc₀Real hx_c₀
        exact streamIncludeFrame_realized hq hnt_eq hinv hfullSpread hq3 hqodd x slots active
          uncov sel rootExcl onSpine hFWF hx2 hxnt hx_not_sel hselInc_eq hre_orb c₀ hc₀In hc₀Real
          hx_c₀
      have hrun' :
          runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
            patO outStack
            fuel' buf' rem' chunks 0 0 0 [] (incF :: excF :: restStack) = true := by
        dsimp only [incF, excF, excPair]
        cases onSpine <;> simpa [letNat_eq] using hrun
      have hnot' := ih buf' rem' chunks 0 0 0 [] (incF :: excF :: restStack)
        (fun F'' hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem2
          · exact hincWF
          · rcases List.mem_cons.mp hmem2 with rfl | hr
            · exact hexcWF
            · exact hrestWF F'' hr)
        (fun h => (h rfl).elim)
        (fun _ F'' _ _ => accValid_zero K q nt v F'')
        hrun'
      rintro (hds | ⟨F'', hmem, hFR⟩)
      · exact hds
      · rcases List.mem_cons.mp hmem with rfl | hr
        · obtain ⟨hre_orb, hbody⟩ := hFR
          dsimp only at hre_orb hbody
          cases onSpine
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbody
            obtain ⟨c₀, hc₀In, hc₀Real⟩ := hbody
            by_cases hx_c₀ : x ∈ classSet q c₀
            · exact hnot' (Or.inr ⟨incF, List.mem_cons_self ..,
                hinc_of_mem hre_orb c₀ hc₀In hc₀Real hx_c₀⟩)
            · refine hnot' (Or.inr ⟨excF, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                hre_orb, ?_⟩)
              dsimp only [excF, excPair]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨c₀, hc₀In, hc₀Real.1, hc₀Real.2.1, fun y hyS hy_not => ?_, hc₀Real.2.2.2⟩
              have hy_ne_x : y ≠ x := fun h => hx_c₀ (h ▸ hyS)
              obtain ⟨hy1, _⟩ := hc₀Real.1 y hyS
              dsimp only [actBase, laneBit]
              have h0 : Nat.testBit active (8 * (y - 1)) = true :=
                hc₀Real.2.2.1 y hyS hy_not
              rw [Nat.testBit_xor, h0, Nat.one_shiftLeft, Nat.testBit_two_pow,
                decide_eq_false (by omega)]
              rfl
          · simp only [↓reduceIte] at hbody
            by_cases hex : ∃ c₀, InOrb K q v c₀ ∧ x ∈ classSet q c₀
            · obtain ⟨c₀, hc₀In, hx_c₀⟩ := hex
              exact hnot' (Or.inr ⟨incF, List.mem_cons_self ..,
                hinc_of_mem hre_orb c₀ hc₀In (hbody.2 c₀ hc₀In) hx_c₀⟩)
            · refine hnot' (Or.inr ⟨excF, List.mem_cons_of_mem _ (List.mem_cons_self ..),
                ?_, ?_⟩)
              · intro c hcIn b hb_lt htb
                dsimp only [excF, excPair] at htb
                simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true,
                  Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at htb
                rcases htb with hre_b | hxb
                · exact hre_orb c hcIn b hb_lt hre_b
                · rw [← hxb, show x - 1 + 1 = x by omega]
                  exact fun hx_c => hex ⟨c, hcIn, hx_c⟩
              · dsimp only [excF, excPair]
                simp only [↓reduceIte]
                refine ⟨hbody.1, fun c hcIn => ?_⟩
                have hcReal := hbody.2 c hcIn
                refine ⟨hcReal.1, hcReal.2.1, fun y hyS hy_not => ?_, hcReal.2.2.2⟩
                obtain ⟨hy1, hy2⟩ := hcReal.1 y hyS
                have hy_ne_x : y ≠ x := fun h => hex ⟨c, hcIn, h ▸ hyS⟩
                obtain ⟨hinv1, hinv2, hinv_eq⟩ := hinv x (by omega) hxnt
                have hy_ne_inv : y ≠ getInv invT x := by
                  intro hyeq
                  have hinv_mem : getInv invT x ∈ classSet q c := hyeq ▸ hyS
                  obtain ⟨c', hc'In, hc'Img⟩ :=
                    inOrb_smul_unit hq hcIn (by omega : 1 ≤ x) (by omega : x < q)
                      hinv_mem hinv_eq
                  have h1_c : 1 ∈ classSet q c := by
                    obtain ⟨_, _, _, _, h1m⟩ := hcIn; exact h1m
                  have hx_c' := hc'Img 1 h1_c
                  rw [mul_one, vm_foldedMod_eq_of_le_half hq.pos (by omega)] at hx_c'
                  exact hex ⟨c', hc'In, hx_c'⟩
                have hactB_y : Nat.testBit actBase (8 * (y - 1)) = true := by
                  dsimp only [actBase, laneBit]
                  have h0 : Nat.testBit active (8 * (y - 1)) = true :=
                    hcReal.2.2.1 y hyS hy_not
                  rw [Nat.testBit_xor, h0, Nat.one_shiftLeft, Nat.testBit_two_pow,
                    decide_eq_false (by omega)]
                  rfl
                have hfs_y : Nat.testBit fullSpread (8 * (y - 1)) = true := by
                  rw [hfullSpread, ← add_zero (8 * (y - 1)),
                    testBit_packBytes nt (fun _ => 1) (fun _ _ => by norm_num)
                      (y - 1) 0 (by omega) (by norm_num)]
                  rfl
                have hinvBit_y : Nat.testBit (1 <<< (8 * (getInv invT x - 1))) (8 * (y - 1)) =
                  false := by
                  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
                  exact decide_eq_false (by omega)
                rw [Nat.testBit_and, hactB_y, Bool.true_and,
                  Nat.testBit_xor, hfs_y, hinvBit_y]
                rfl
        · exact hnot' (Or.inr ⟨F'',
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hFR⟩)
    · simp [hg2] at hrun
  · simp [hg1] at hrun

private theorem runStreamDyadic_sound {allowTight : Bool} {K q nt spT covT invT rowMask maskEven
  fullTime fullSpread full2K : ℕ}
  {patO : List ℕ} {outStack : List Frame} (hnt_eq : nt = (q - 1) / 2) (H : HypH K) (hK : 3 ≤ K)
    (hq : Nat.Prime q)
  (hfull2K : full2K = 1 <<< (1 <<< K) - 1) (hpatO : patO = mkPatO K) {v : Fin K →
    ℕ} (hv : IsCounterexample v)
  (hprim : IsPrimitive v) (hqodd : q % 2 = 1) (fuel' : ℕ)
  (ih :
    ∀ (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (dStack : List DFrame) (stack : List
      Frame),
      (∀ F ∈ stack, FrameWF K q nt F) →
        (dStack ≠ [] → gAcc = 0 ∧ wAcc = 0) →
          (dStack = [] → ∀ (F : Frame) (rest : List Frame), stack = F :: rest →
            AccValid K q nt v F gAcc wAcc) →
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
                  buf rem chunks gAcc wAcc dCov dStack stack =
                true →
              ¬(DStackRealized K q dCov dStack ∨ ∃ F ∈ stack, FrameRealized K q nt v F))
  (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (restStack : List Frame)
  (hrestWF : ∀ F' ∈ restStack, FrameWF K q nt F') (slots active uncov sel rootExcl : ℕ) (onSpine :
    Bool) :
  let rec64 := buf &&& 0xFFFFFFFFFFFFFFFF;
  let buf' := buf >>> 64;
  let rem' := rem - 1;
  (if (gAcc == 0 && wAcc == 0 && slots == 0 && uncov == 0) = true then
        letList (bitsToClasses sel nt 1) fun w =>
          if (w.length == K) = true then
            match stepDyadicRecord K q full2K patO 0 w [] rec64 0 with
            | none => false
            | some (dCov', dStack') =>
              runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                full2K patO outStack fuel'
                buf' rem' chunks 0 0 dCov' dStack' restStack
          else false
      else false) =
      true →
    ¬(DStackRealized K q dCov [] ∨
        ∃
          F ∈
            ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
              restStack,
          FrameRealized K q nt v F) := by
  intro rec64 buf' rem' hrun
  by_cases hg1 : (gAcc == 0 && wAcc == 0 && slots == 0 && uncov == 0) = true
  · simp only [hg1, ↓reduceIte, letList_eq] at hrun
    set w := bitsToClasses sel nt 1
    by_cases hg2 : (w.length == K) = true
    · simp only [hg2, ↓reduceIte] at hrun
      have hwlen : w.length = K := beq_iff_eq.mp hg2
      cases hstep : stepDyadicRecord K q full2K patO 0 w [] rec64 0 with
      | none => rw [hstep] at hrun; simp at hrun
      | some pair =>
        rw [hstep] at hrun
        rcases pair with ⟨dCov', dStack'⟩
        have hnot' := ih buf' rem' chunks 0 0 dCov' dStack' restStack
          hrestWF (fun _ => ⟨rfl, rfl⟩)
          (fun _ F'' _ _ => accValid_zero K q nt v F'')
          hrun
        rintro (hds | ⟨F'', hmem, hFR⟩)
        · exact hds
        · rcases List.mem_cons.mp hmem with rfl | hr
          · obtain ⟨c₀, ⟨a₀, _, _, rfl, _⟩, hcReal⟩ := frameRealized_exists_c hFR
            obtain ⟨hwnd, hwsel, _⟩ := bitsToClasses_toFinset sel nt
            have hwsub : ∀ y ∈ w, y ∈ classSet q (fun i => (a₀ : ℤ) * (v i : ℤ)) :=
              fun y hy => hcReal.2.1 (hwsel ▸ List.mem_toFinset.mpr hy)
            have hfold := foldClasses_eq_ofList_of_subset hwnd hwlen hwsub
            have hwr : ∀ y ∈ w, 1 ≤ y ∧ y ≤ (q - 1) / 2 := by
              intro y hy
              obtain ⟨h1, h2⟩ := hcReal.1 y (hwsub y hy)
              exact ⟨h1, by omega⟩
            have hdf0 := dFrameRealized_zero_of_foldClasses H hq hK hv hprim hwlen hwr hfold
            have hds' := stepDyadicRecord_sound hq.pos hqodd hfull2K hpatO hstep (Or.inl hdf0)
            exact hnot' (Or.inl hds')
          · exact hnot' (Or.inr ⟨F'', hr, hFR⟩)
    · simp [hg2] at hrun
  · simp [hg1] at hrun

private theorem runStreamShortCover_sound {allowTight : Bool} {K q nt spT covT invT rowMask
  maskEven fullTime fullSpread full2K : ℕ}
  {patO : List ℕ} {outStack : List Frame} (hnt_eq : nt = (q - 1) / 2) (H : HypH K) (hK : 3 ≤ K)
    (hq : Nat.Prime q) {v : Fin K → ℕ}
  (hv : IsCounterexample v) (hprim : IsPrimitive v) (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) (fuel' : ℕ)
  (ih :
    ∀ (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (dStack : List DFrame) (stack : List
      Frame),
      (∀ F ∈ stack, FrameWF K q nt F) →
        (dStack ≠ [] → gAcc = 0 ∧ wAcc = 0) →
          (dStack = [] → ∀ (F : Frame) (rest : List Frame), stack = F :: rest →
            AccValid K q nt v F gAcc wAcc) →
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
                  buf rem chunks gAcc wAcc dCov dStack stack =
                true →
              ¬(DStackRealized K q dCov dStack ∨ ∃ F ∈ stack, FrameRealized K q nt v F))
  (buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ) (restStack : List Frame)
  (hrestWF : ∀ F' ∈ restStack, FrameWF K q nt F') (slots active uncov sel rootExcl : ℕ) (onSpine :
    Bool) :
  let buf' := buf >>> 64;
  let rem' := rem - 1;
  (if (gAcc == 0 && wAcc == 0 && slots == 1 && uncov == 0) = true then
        letList (bitsToClasses sel nt 1) fun baseW =>
          if (baseW.length == K - 1) = true then
            runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
              patO outStack fuel'
              buf' rem' chunks 0 0 0 (pushCandDFrames baseW sel active nt 1 []) restStack
          else false
      else false) =
      true →
    ¬(DStackRealized K q dCov [] ∨
        ∃
          F ∈
            ⟨slots, active, uncov, sel, rootExcl, onSpine⟩ ::
              restStack,
          FrameRealized K q nt v F) := by
  intro buf' rem' hrun
  by_cases hg1 : (gAcc == 0 && wAcc == 0 && slots == 1 && uncov == 0) = true
  · simp only [hg1, ↓reduceIte, letList_eq] at hrun
    set baseW := bitsToClasses sel nt 1
    by_cases hg2 : (baseW.length == K - 1) = true
    · simp only [hg2, ↓reduceIte] at hrun
      have hblen : baseW.length = K - 1 := beq_iff_eq.mp hg2
      set dStack' := pushCandDFrames baseW sel active nt 1 []
      have hnot' := ih buf' rem' chunks 0 0 0 dStack' restStack
        hrestWF (fun _ => ⟨rfl, rfl⟩)
        (fun _ F'' _ _ => accValid_zero K q nt v F'')
        hrun
      rintro (hds | ⟨F'', hmem, hFR⟩)
      · exact hds
      · rcases List.mem_cons.mp hmem with rfl | hr
        · obtain ⟨c₀, ⟨a₀, _, _, rfl, _⟩, hcReal⟩ := frameRealized_exists_c hFR
          obtain ⟨hwnd, hwsel, _⟩ := bitsToClasses_toFinset sel nt
          have hwsub : ∀ y ∈ baseW, y ∈ classSet q (fun i => (a₀ : ℤ) * (v i : ℤ)) :=
            fun y hy => hcReal.2.1 (hwsel ▸ List.mem_toFinset.mpr hy)
          have hnd_c₀ : ∀ i : Fin K, ¬ (q : ℤ) ∣ ((a₀ : ℤ) * (v i : ℤ)) := by
            intro i hd
            have h0 : classOf q ((a₀ : ℤ) * (v i : ℤ)) = 0 := by
              unfold classOf
              rw [Int.emod_eq_zero_of_dvd hd]
              simp
            have h1 := (hcReal.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1
            rw [h0] at h1
            omega
          obtain ⟨F_ext, hF_eq, hF_card, _⟩ :=
            exists_mkrows_ext_of_subset hq3 hqodd hnd_c₀ hwnd hwsub
          rw [hblen, show K - (K - 1) = 1 by omega] at hF_card
          obtain ⟨x₀, rfl⟩ := Multiset.card_eq_one.mp hF_card
          have hfold_app : foldClasses q (fun i => (a₀ : ℤ) * (v i : ℤ)) =
              Multiset.ofList (baseW ++ [x₀]) := by
            rw [hF_eq]
            exact (Multiset.coe_add baseW [x₀]).symm
          have hx₀_mem : x₀ ∈ classSet q (fun i => (a₀ : ℤ) * (v i : ℤ)) := by
            have hfm : x₀ ∈ foldClasses q (fun i => (a₀ : ℤ) * (v i : ℤ)) := by
              rw [hF_eq]; simp
            unfold foldClasses at hfm
            obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hfm
            exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          obtain ⟨hx₀1, hx₀2⟩ := hcReal.1 x₀ hx₀_mem
          have hor_bit : Nat.testBit sel (x₀ - 1) = true ∨
              Nat.testBit active (8 * (x₀ - 1)) = true := by
            by_cases hxs : x₀ ∈ selSet nt sel
            · exact Or.inl (Finset.mem_filter.mp hxs).2
            · exact Or.inr (hcReal.2.2.1 x₀ hx₀_mem hxs)
          have hdf_mem : ⟨0, baseW ++ [x₀]⟩ ∈ dStack' :=
            pushCandDFrames_mem baseW sel active nt 1 x₀ [] hx₀1 (by omega) hor_bit
          have hwr_app : ∀ y ∈ baseW ++ [x₀], 1 ≤ y ∧ y ≤ (q - 1) / 2 := by
            intro y hy
            rcases List.mem_append.mp hy with hyB | hyX
            · obtain ⟨h1, h2⟩ := hcReal.1 y (hwsub y hyB)
              exact ⟨h1, by omega⟩
            · rw [List.mem_singleton.mp hyX]
              exact ⟨hx₀1, by omega⟩
          have hdf_real := dFrameRealized_zero_of_foldClasses H hq hK hv hprim
            (by simp [hblen]; omega) hwr_app hfold_app
          exact hnot' (Or.inl ((dStackRealized_zero_iff K q dStack').mpr
            ⟨⟨0, baseW ++ [x₀]⟩, hdf_mem, hdf_real⟩))
        · exact hnot' (Or.inr ⟨F'', hr, hFR⟩)
    · simp [hg2] at hrun
  · simp [hg1] at hrun

/-- Single-induction soundness of `runStream`. -/
theorem runStream_sound
    {allowTight : Bool}
    {K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : ℕ}
    {patO : List ℕ} {outStack : List Frame}
    (H : HypH K) (hK : 3 ≤ K) (hq : q.Prime) (hqK : K + 1 < q)
    (hnt_eq : nt = (q - 1) / 2) (_hnt2 : 2 ≤ nt) (hnt_hi : nt < 255)
    (hsp : ∀ t, 1 ≤ t → t ≤ nt →
      getSp spT nt rowMask t =
        packChunks 8 nt (fun j => if isBadClassAt K q (j + 1) t then 1 else 0))
    (hcov : ∀ x, 1 ≤ x → x ≤ nt →
      getCov covT nt fullTime x =
        packChunks 1 nt (fun t0 => if isBadClassAt K q x (t0 + 1) then 1 else 0))
    (hinv : ∀ x, 1 ≤ x → x ≤ nt →
      1 ≤ getInv invT x ∧ getInv invT x ≤ nt ∧
        SpecVM.foldedMod q (x * getInv invT x) = 1)
    (hfullTime : fullTime = (1 <<< nt) - 1)
    (hfullSpread : fullSpread = packChunks 8 nt (fun _ => 1))
    (hmaskEven : maskEven = packChunks 16 ((nt + 1) / 2) (fun _ => 255))
    (hfull2K : full2K = (1 <<< (1 <<< K)) - 1)
    (hpatO : patO = mkPatO K)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    (htight : allowTight = true → IsTightLift K q (fun i => (v i : ℤ)) → False)
    (hout : ¬ ∃ F' ∈ outStack, FrameRealized K q nt v F') :
    ∀ (fuel buf rem : ℕ) (chunks : List ℕ) (gAcc wAcc dCov : ℕ)
      (dStack : List DFrame) (stack : List Frame),
      (∀ F ∈ stack, FrameWF K q nt F) →
      (dStack ≠ [] → gAcc = 0 ∧ wAcc = 0) →
      (dStack = [] → ∀ F rest, stack = F :: rest → AccValid K q nt v F gAcc wAcc) →
      runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO
        outStack
        fuel buf rem chunks gAcc wAcc dCov dStack stack = true →
      ¬ (DStackRealized K q dCov dStack ∨ ∃ F ∈ stack, FrameRealized K q nt v F) := by
  have hq3 : 3 ≤ q := by omega
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrun
    simp [runStream] at hrun
  | succ fuel' ih =>
    intro buf rem chunks gAcc wAcc dCov dStack stack hstackWF hdnz hacc hrun
    cases dStack with
    | cons df dRest =>
      rcases df with ⟨e, w⟩
      obtain ⟨hg0, hw0⟩ := hdnz (by simp)
      unfold runStream at hrun
      by_cases hrem0 : (rem == 0) = true
      · simp only [hrem0, ↓reduceIte] at hrun
        cases chunks with
        | nil => simp at hrun
        | cons c cs =>
          exact ih c 8 cs gAcc wAcc dCov (⟨e, w⟩ :: dRest) stack hstackWF hdnz
            (fun h => by simp at h) hrun
      · have hremf : (rem == 0) = false := Bool.eq_false_iff.mpr hrem0
        simp only [hremf, Bool.false_eq_true, ↓reduceIte, letNat_eq] at hrun
        set rec64 := buf &&& 0xFFFFFFFFFFFFFFFF
        by_cases hop6 : ((rec64 &&& 7) == 6) = true
        · simp only [hop6, ↓reduceIte] at hrun
          cases hstep : stepDyadicRecord K q full2K patO e w dRest rec64 dCov with
          | none => rw [hstep] at hrun; simp at hrun
          | some pair =>
            rw [hstep] at hrun
            rcases pair with ⟨dCov', dStack'⟩
            have hnot' := ih (buf >>> 64) (rem - 1) chunks gAcc wAcc dCov' dStack' stack
              hstackWF
              (fun _ => ⟨hg0, hw0⟩)
              (fun _ F _ _ => by rw [hg0, hw0]; exact accValid_zero K q nt v F)
              hrun
            rintro (hds | hst)
            · exact hnot' (Or.inl (stepDyadicRecord_sound hq.pos hqodd hfull2K hpatO hstep hds))
            · exact hnot' (Or.inr hst)
        · have hop6f : ((rec64 &&& 7) == 6) = false := Bool.eq_false_iff.mpr hop6
          simp [hop6f] at hrun
    | nil =>
      cases stack with
      | nil =>
        rintro (hds | ⟨_, hmem, _⟩)
        · exact hds
        · simp at hmem
      | cons F restStack =>
        have hFWF : FrameWF K q nt F := hstackWF F (List.mem_cons_self ..)
        have hrestWF : ∀ F' ∈ restStack, FrameWF K q nt F' :=
          fun F' hF' => hstackWF F' (List.mem_cons_of_mem _ hF')
        have hFacc : AccValid K q nt v F gAcc wAcc := hacc rfl F restStack rfl
        rcases F with ⟨slots, active, uncov, sel, rootExcl, onSpine⟩
        unfold runStream at hrun
        by_cases hrem0 : (rem == 0) = true
        · simp only [hrem0, ↓reduceIte] at hrun
          cases chunks with
          | nil =>
            dsimp only at hrun
            simp only [Bool.and_eq_true] at hrun
            have hseq : (⟨slots, active, uncov, sel, rootExcl, onSpine⟩ :: restStack) = outStack :=
              stackEq_eq hrun.1.1.1.1
            rw [hseq]
            rintro (hds | hst)
            · exact hds
            · exact hout hst
          | cons c cs =>
            have hnot' := ih c 8 cs gAcc wAcc 0 []
              (⟨slots, active, uncov, sel, rootExcl, onSpine⟩ :: restStack)
              hstackWF (fun h => (h rfl).elim)
              (fun _ F' _ hst => by
                injection hst with hFeq _
                rw [← hFeq]; exact hFacc)
              hrun
            rintro (hds | hst)
            · exact hds
            · exact hnot' (Or.inr hst)
        · have hremf : (rem == 0) = false := Bool.eq_false_iff.mpr hrem0
          simp only [hremf, Bool.false_eq_true, ↓reduceIte, letNat_eq] at hrun
          set rec64 := buf &&& 0xFFFFFFFFFFFFFFFF
          set buf' := buf >>> 64
          set rem' := rem - 1
          set op := rec64 &&& 7
          -- Helper for leaf/prune transitions popping `F` to `restStack` with `0 0 0 []`:
          have pop_sound :
              runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
                full2K patO outStack
                fuel' buf' rem' chunks 0 0 0 [] restStack = true →
              (¬ FrameRealized K q nt v ⟨slots, active, uncov, sel, rootExcl, onSpine⟩) →
              ¬ (DStackRealized K q dCov [] ∨
                ∃ F' ∈ (⟨slots, active, uncov, sel, rootExcl, onSpine⟩ :: restStack),
                  FrameRealized K q nt v F') := by
            intro hrun_rest hrefute
            have hnot' := ih buf' rem' chunks 0 0 0 [] restStack hrestWF
              (fun h => (h rfl).elim)
              (fun _ F' _ _ => accValid_zero K q nt v F')
              hrun_rest
            rintro (hds | ⟨F', hmem, hFR⟩)
            · exact hds
            · rcases List.mem_cons.mp hmem with rfl | hrest
              · exact hrefute hFR
              · exact hnot' (Or.inr ⟨F', hrest, hFR⟩)
          -- Branch across `op = 0, 1, 4, 2, 5, 3, 6, 7`:
          by_cases hop0 : (op == 0) = true
          · simp only [hop0, ↓reduceIte] at hrun
            exact runStreamTight_sound hnt_eq hq htight hq3 hqodd fuel' buf rem chunks gAcc wAcc
              dCov
              restStack slots active uncov sel rootExcl onSpine hFWF pop_sound hrun
          · have hop0f : (op == 0) = false := Bool.eq_false_iff.mpr hop0
            simp only [hop0f, Bool.false_eq_true, ↓reduceIte] at hrun
            by_cases hop1 : (op == 1) = true
            · simp only [hop1, ↓reduceIte] at hrun
              exact runStreamUncovered_sound hq hsp hv fuel' buf rem chunks gAcc wAcc dCov
                restStack slots active uncov sel rootExcl onSpine hFWF pop_sound hrun
            · have hop1f : (op == 1) = false := Bool.eq_false_iff.mpr hop1
              simp only [hop1f, Bool.false_eq_true, ↓reduceIte] at hrun
              by_cases hop4 : (op == 4) = true
              · simp only [hop4, ↓reduceIte] at hrun
                exact runStreamAccumulate_sound hq hsp hv fuel' ih buf rem chunks gAcc wAcc dCov
                  restStack slots active uncov sel rootExcl onSpine hstackWF hFWF hFacc hrun
              · have hop4f : (op == 4) = false := Bool.eq_false_iff.mpr hop4
                simp only [hop4f, Bool.false_eq_true, ↓reduceIte] at hrun
                by_cases hop2 : (op == 2) = true
                · simp only [hop2, ↓reduceIte] at hrun
                  exact runStreamExcess_sound hq hnt_hi hsp hmaskEven hv fuel' buf rem chunks gAcc
                    wAcc dCov restStack slots active uncov sel rootExcl onSpine hFWF hFacc
                    pop_sound hrun
                · have hop2f : (op == 2) = false := Bool.eq_false_iff.mpr hop2
                  simp only [hop2f, Bool.false_eq_true, ↓reduceIte] at hrun
                  by_cases hop5 : (op == 5) = true
                  · simp only [hop5, ↓reduceIte] at hrun
                    exact runStreamEliminate_sound hq hnt_hi hsp hmaskEven hv fuel' ih buf rem
                      chunks gAcc wAcc dCov restStack hrestWF slots active uncov sel rootExcl
                      onSpine hFWF hFacc hrun
                  · have hop5f : (op == 5) = false := Bool.eq_false_iff.mpr hop5
                    simp only [hop5f, Bool.false_eq_true, ↓reduceIte] at hrun
                    by_cases hop3 : (op == 3) = true
                    · simp only [hop3, ↓reduceIte] at hrun
                      exact runStreamBranch_sound hq hnt_eq hcov hinv hfullTime hfullSpread hq3
                        hqodd fuel' ih buf rem chunks gAcc wAcc dCov restStack hrestWF slots active
                        uncov sel rootExcl onSpine hFWF hrun
                    · have hop3f : (op == 3) = false := Bool.eq_false_iff.mpr hop3
                      simp only [hop3f, Bool.false_eq_true, ↓reduceIte] at hrun
                      by_cases hop6 : (op == 6) = true
                      · simp only [hop6, ↓reduceIte] at hrun
                        exact runStreamDyadic_sound hnt_eq H hK hq hfull2K hpatO hv hprim hqodd
                          fuel' ih
                          buf rem chunks gAcc wAcc dCov restStack hrestWF slots active uncov sel
                          rootExcl onSpine hrun
                      · have hop6f : (op == 6) = false := Bool.eq_false_iff.mpr hop6
                        simp only [hop6f, Bool.false_eq_true, ↓reduceIte] at hrun
                        by_cases hop7 : (op == 7) = true
                        · simp only [hop7, ↓reduceIte] at hrun
                          exact runStreamShortCover_sound hnt_eq H hK hq hv hprim hq3 hqodd fuel'
                            ih buf
                            rem chunks gAcc wAcc dCov restStack hrestWF slots active uncov sel
                            rootExcl onSpine hrun
                        · have hop7f : (op == 7) = false := Bool.eq_false_iff.mpr hop7
                          simp [hop7f] at hrun

private theorem checkDisjointSelAct_spec (sel active : ℕ) :
    ∀ (r j₀ : ℕ), checkDisjointSelAct sel active r j₀ = true →
      ∀ j, j₀ ≤ j → j < j₀ + r → Nat.testBit sel j = true → Nat.testBit active (8 * j) = false
  | 0, _, _, _, hj1, hj2, _ => by omega
  | r + 1, j₀, h, j, hj1, hj2, hsel => by
    unfold checkDisjointSelAct at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases heq : j = j₀
    · subst heq
      have h1 := h.1
      rw [shift_and_one_beq, shift_and_one_beq, hsel, Bool.true_and] at h1
      exact h1
    · exact checkDisjointSelAct_spec sel active r (j₀ + 1) h.2 j (by omega) (by omega) hsel

private theorem checkUncovSel_spec (nt covT fullTime uncov sel : ℕ) :
    ∀ (r x₀ : ℕ), checkUncovSel nt covT fullTime uncov sel r x₀ = true →
      ∀ x, x₀ ≤ x → x < x₀ + r → Nat.testBit sel (x - 1) = true →
        (uncov &&& getCov covT nt fullTime x) = 0
  | 0, _, _, _, hx1, hx2, _ => by omega
  | r + 1, x₀, h, x, hx1, hx2, hsel => by
    unfold checkUncovSel at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : x = x₀
    · subst heq
      have h1 := h.1
      rw [shift_and_one_beq, hsel] at h1
      simpa using h1
    · exact checkUncovSel_spec nt covT fullTime uncov sel r (x₀ + 1) h.2 x (by omega) (by omega)
        hsel

theorem checkFrameWF_sound {K q nt covT fullTime fullSpread : ℕ}
    (hfs : fullSpread = packChunks 8 nt (fun _ => 1))
    (hcov : ∀ x, 1 ≤ x → x ≤ nt →
      getCov covT nt fullTime x =
        packChunks 1 nt (fun t0 => if isBadClassAt K q x (t0 + 1) then 1 else 0))
    {F : Frame} (hchk : checkFrameWF nt covT fullTime fullSpread F = true) :
    FrameWF K q nt F := by
  unfold checkFrameWF at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hact_and, hsel_hi⟩, hdisj⟩, hre_hi⟩, hunc_sel⟩ := hchk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let act : ℕ → ℕ := fun j => if Nat.testBit F.active (8 * j) then 1 else 0
    have hact01 : ∀ j < nt, act j ≤ 1 := fun j _ => by dsimp [act]; split_ifs <;> norm_num
    refine ⟨act, hact01, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro k
    conv_lhs => rw [← hact_and, Nat.testBit_and]
    by_cases hk : k < 8 * nt
    · set j := k / 8
      set r := k % 8
      have hj : j < nt := Nat.div_lt_of_lt_mul (by omega)
      have hr : r < 8 := Nat.mod_lt k (by norm_num)
      have hkeq : k = 8 * j + r := (Nat.div_add_mod k 8).symm
      rw [hkeq, hfs, testBit_packBytes nt (fun _ => 1) (fun _ _ => by norm_num) j r hj hr,
        testBit_packBytes nt act (fun j' hj' => by have := hact01 j' hj'; omega) j r hj hr]
      by_cases hr0 : r = 0
      · rw [hr0, add_zero]
        dsimp only [act]
        cases Nat.testBit F.active (8 * j) <;> rfl
      · have h1r : 1 ≤ r := by omega
        have hpow : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h1r
        have h1_false : Nat.testBit (1 : ℕ) r = false :=
          Nat.testBit_lt_two_pow (by omega)
        have ha_false : Nat.testBit (act j) r = false :=
          Nat.testBit_lt_two_pow (by have := hact01 j hj; omega)
        rw [h1_false, ha_false, Bool.and_false]
    · have hge : 8 * nt ≤ k := by omega
      rw [hfs, testBit_packBytes_ge nt (fun _ => 1) (fun _ _ => by norm_num) hge, Bool.and_false,
        testBit_packBytes_ge nt act (fun j' hj' => by have := hact01 j' hj'; omega) hge]
  · intro k hk
    have h1 : Nat.testBit (F.sel >>> nt) (k - nt) = Nat.testBit F.sel (nt + (k - nt)) :=
      Nat.testBit_shiftRight F.sel
    rw [show nt + (k - nt) = k by omega, hsel_hi, Nat.zero_testBit] at h1
    exact h1.symm
  · intro j hj hsel_j
    exact checkDisjointSelAct_spec F.sel F.active nt 0 hdisj j (Nat.zero_le j) (by omega) hsel_j
  · intro k hk
    have h1 : Nat.testBit (F.rootExcl >>> nt) (k - nt) = Nat.testBit F.rootExcl (nt + (k - nt)) :=
      Nat.testBit_shiftRight F.rootExcl
    rw [show nt + (k - nt) = k by omega, hre_hi, Nat.zero_testBit] at h1
    exact h1.symm
  · intro t ht1 ht2 hunc_t y hy
    simp only [selSet, Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨⟨hy1, hy2⟩, hsel_y⟩ := hy
    have hand0 := checkUncovSel_spec nt covT fullTime F.uncov F.sel nt 1 hunc_sel
      y hy1 (by omega) hsel_y
    have htb0 := congrArg (fun n => Nat.testBit n (t - 1)) hand0
    rw [Nat.testBit_and, hunc_t, Bool.true_and, Nat.zero_testBit,
      hcov y hy1 hy2, testBit_packBits nt _ (fun _ _ => by split_ifs <;> norm_num) (by omega),
      show t - 1 + 1 = t by omega] at htb0
    cases hbad : isBadClassAt K q y t
    · rfl
    · simp [hbad] at htb0

theorem checkStackWF_sound {K q nt covT fullTime fullSpread : ℕ}
    (hfs : fullSpread = packChunks 8 nt (fun _ => 1))
    (hcov : ∀ x, 1 ≤ x → x ≤ nt →
      getCov covT nt fullTime x =
        packChunks 1 nt (fun t0 => if isBadClassAt K q x (t0 + 1) then 1 else 0)) :
    ∀ {st : List Frame}, checkStackWF nt covT fullTime fullSpread st = true →
      ∀ F ∈ st, FrameWF K q nt F
  | [], _, _, hmem => by simp at hmem
  | F :: fs, hchk, F', hmem => by
    unfold checkStackWF at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact checkFrameWF_sound hfs hcov hchk.1
    · exact checkStackWF_sound hfs hcov hchk.2 F' hr

theorem chainSegments_sound
    {K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : ℕ}
    {patO : List ℕ}
    (H : HypH K) (hK : 3 ≤ K) (hq : q.Prime) (hqK : K + 1 < q)
    (hnt_eq : nt = (q - 1) / 2) (hnt2 : 2 ≤ nt) (hnt_hi : nt < 255)
    (hsp : ∀ t, 1 ≤ t → t ≤ nt →
      getSp spT nt rowMask t =
        packChunks 8 nt (fun j => if isBadClassAt K q (j + 1) t then 1 else 0))
    (hcov : ∀ x, 1 ≤ x → x ≤ nt →
      getCov covT nt fullTime x =
        packChunks 1 nt (fun t0 => if isBadClassAt K q x (t0 + 1) then 1 else 0))
    (hinv : ∀ x, 1 ≤ x → x ≤ nt →
      1 ≤ getInv invT x ∧ getInv invT x ≤ nt ∧
        SpecVM.foldedMod q (x * getInv invT x) = 1)
    (hfullTime : fullTime = (1 <<< nt) - 1)
    (hfullSpread : fullSpread = packChunks 8 nt (fun _ => 1))
    (hmaskEven : maskEven = packChunks 16 ((nt + 1) / 2) (fun _ => 255))
    (hfull2K : full2K = (1 <<< (1 <<< K)) - 1)
    (hpatO : patO = mkPatO K)
    {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v)
    {allowTight : Bool}
    (htight : allowTight = true → IsTightLift K q (fun i => (v i : ℤ)) → False) :
    ∀ {st : List Frame},
      ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
        patO st →
      ¬ (∃ F ∈ st, FrameRealized K q nt v F) := by
  intro st hchain
  induction hchain with
  | done =>
    rintro ⟨_, hmem, _⟩; simp at hmem
  | @step inStack outStack nRecs chunks hseg _ ih =>
    unfold verifySegment at hseg
    by_cases hwf : checkStackWF nt covT fullTime fullSpread inStack = true
    · simp only [hwf, ↓reduceIte, letList_eq] at hseg
      have hinWF := checkStackWF_sound (K := K) (q := q) hfullSpread hcov hwf
      have hnot := runStream_sound H hK hq hqK hnt_eq hnt2 hnt_hi
        hsp hcov hinv hfullTime hfullSpread hmaskEven hfull2K hpatO hv hprim htight ih
        (nRecs + chunks.length + 16) 0 0 chunks 0 0 0 [] inStack
        hinWF (fun h => (h rfl).elim) (fun _ F' _ _ => accValid_zero K q nt v F') hseg
      exact fun hex => hnot (Or.inr hex)
    · simp [hwf] at hseg

end LaneFarkasBridge

/-! ## §5  Top-Level `verifyPrimeGate` and `SegmentedPrimeGate` Divisibility Theorems -/

open LaneFarkasBridge in
/-- **Master Segmented Soundness Theorem (`prime_dvd_of_segmentedPrimeGate`).**
Whenever `SpecVM.SegmentedPrimeGate ...` holds for a prime `q > K + 1` (`K ≥ 3`) with
`HypH K` and tight-orbit refutation `htight`, every primitive counterexample `v : Fin K → ℕ`
satisfies `q ∣ ∏ i, v i`. -/
private theorem prime_dvd_of_segmentedPrimeGate_spec
    {allowTight : Bool}
    {K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : ℕ}
    {patO : List ℕ}
    (H : HypH K) (hK : 3 ≤ K) (hq : q.Prime) (hqK : K + 1 < q)
    (htight : allowTight = true → ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      IsTightLift K q (fun i => (v i : ℤ)) → False)
    (hsegGate : SpecVM.SegmentedPrimeGate allowTight K q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO) :
    ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i := by
  intro v hv hprim
  by_contra hnd_prod
  have hq3 : 3 ≤ q := by omega
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨hhdr, hchain⟩ := hsegGate
  unfold SpecVM.verifyGateHeader at hhdr
  rcases htab : SpecVM.expectedTables K q nt with ⟨eSp, eCov, eInv⟩
  rw [htab] at hhdr
  dsimp only at hhdr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhdr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnt_eq, hnt2⟩, hnt_hi⟩, hsp_eq⟩, hcov_eq⟩, hinv_eq⟩,
    hrow_eq⟩, hft_eq⟩, hfs_eq⟩, hme_eq⟩, hf2K_eq⟩, hpat_eq⟩, hinitU_eq⟩, hinitA_eq⟩ := hhdr
  have hspec := expectedTables_spec (K := K) hq hq3 hnt_eq hnt2 hnt_hi
  rw [htab] at hspec
  dsimp only at hspec
  obtain ⟨hsp_s, hcov_s, hinv_s⟩ := hspec
  rw [← hsp_eq, ← hrow_eq] at hsp_s
  rw [← hcov_eq, ← hft_eq] at hcov_s
  rw [← hinv_eq] at hinv_s
  rw [mkSpread_eq_packBytes] at hfs_eq
  rw [mkEven_eq_packChunks] at hme_eq
  let root : SpecVM.Frame := ⟨K - 1, initAct, initUncov, 1, 0, true⟩
  have hsel1 : selSet nt 1 = {1} := by
    ext y
    simp only [selSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hy1, _⟩, htb⟩
      rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at htb
      omega
    · rintro rfl
      exact ⟨⟨le_refl 1, by omega⟩, rfl⟩
  have hinitA_pack : initAct = packChunks 8 nt (fun j => if j = 0 then 0 else 1) := by
    have h1_pack : (1 : ℕ) = packChunks 8 nt (fun j => if j = 0 then 1 else 0) := by
      simpa using packBytes_single nt 0 (by omega)
    rw [hinitA_eq, hfs_eq]
    conv_lhs => rhs; rw [h1_pack]
    rw [packBytes_xor nt (fun _ => 1) (fun j => if j = 0 then 1 else 0)
      (fun _ _ => by norm_num) (fun _ _ => by split_ifs <;> norm_num)]
    apply packChunks_congr 8 nt
    intro j _
    by_cases hj0 : j = 0 <;> simp [hj0]
  have hnot := chainSegments_sound H hK hq hqK hnt_eq hnt2 hnt_hi
    hsp_s hcov_s hinv_s hft_eq hfs_eq hme_eq hf2K_eq hpat_eq hv hprim (fun ha =>
      htight ha v hv hprim) hchain
  apply hnot ⟨root, List.mem_singleton_self _, ?_⟩
  refine ⟨fun _ _ _ _ htb => by simp [root] at htb, ?_⟩
  dsimp only [root]
  simp only [↓reduceIte]
  have hnd_i : ∀ i : Fin K, ¬ (q : ℤ) ∣ (v i : ℤ) := by
    intro i hd
    exact hnd_prod ((Int.natCast_dvd_natCast.mp hd).trans
      (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  obtain ⟨a₀, ha₀1, ha₀q, _, _, hmem1⟩ :=
    exists_unit_smul_mem_one (by omega) hq hq3 hnd_i (witnessFree_of_counterexample v hv.2 q)
  refine ⟨⟨fun i => (a₀ : ℤ) * (v i : ℤ), a₀, ha₀1, ha₀q, rfl, hmem1⟩, fun c hcIn => ?_⟩
  obtain ⟨a, ha1, haq, rfl, h1c⟩ := hcIn
  have hnd_a : ¬ (q : ℤ) ∣ (a : ℤ) := by
    intro hd
    have hdN : q ∣ a := Int.natCast_dvd_natCast.mp hd
    have := Nat.le_of_dvd ha1 hdN; omega
  have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hnd_av : ∀ i : Fin K, ¬ (q : ℤ) ∣ (a : ℤ) * (v i : ℤ) := by
    intro i hd
    rcases hpZ.dvd_or_dvd hd with h1 | h2
    · exact hnd_a h1
    · exact hnd_i i h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hnt_eq]
    exact classOf_bounds_of_not_dvd hq3 hqodd (hnd_av i)
  · rw [hsel1, Finset.singleton_subset_iff]
    exact h1c
  · intro y hyS hy_not
    rw [hsel1, Finset.mem_singleton] at hy_not
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
    dsimp only at hy_not ⊢
    obtain ⟨hy1, hy2⟩ := classOf_bounds_of_not_dvd hq3 hqodd (hnd_av i)
    rw [← hnt_eq] at hy2
    have htb := testBit_packBytes nt (fun j => if j = 0 then 0 else 1)
      (fun _ _ => by split_ifs <;> norm_num)
      (classOf q ((a : ℤ) * (v i : ℤ)) - 1) 0 (by omega) (by norm_num)
    rw [add_zero, ← hinitA_pack] at htb
    rw [htb]
    have hne0 : classOf q ((a : ℤ) * (v i : ℤ)) - 1 ≠ 0 := by omega
    simp [hne0]
  · dsimp only [root]
    rw [hsel1]
    have hsdiff_eq : classSet q (fun i => (a : ℤ) * (v i : ℤ)) \ {1} =
        (classSet q (fun i => (a : ℤ) * (v i : ℤ))).erase 1 := by
      ext y; simp [Finset.mem_erase, and_comm]
    rw [hsdiff_eq, Finset.card_erase_of_mem h1c]
    have hle : (classSet q (fun i => (a : ℤ) * (v i : ℤ))).card ≤ K := by
      calc (classSet q _).card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
        _ = K := by simp
    omega

open LaneFarkasBridge in
/-- **Master Soundness Theorem (`prime_dvd_of_verifyPrimeGate`).** -/
private theorem prime_dvd_of_verifyPrimeGate_spec
    {K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct nRecords :
      ℕ}
    {patO chunks : List ℕ}
    (H : HypH K) (hK : 3 ≤ K) (hq : q.Prime) (hqK : K + 1 < q)
    (htight : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      IsTightLift K q (fun i => (v i : ℤ)) → False)
    (hgate : SpecVM.verifyPrimeGate K q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO nRecords chunks = true) :
    ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i := by
  intro v hv hprim
  by_contra hnd_prod
  have hq3 : 3 ≤ q := by omega
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  unfold SpecVM.verifyPrimeGate at hgate
  by_cases hhdr : SpecVM.verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO = true
  · simp only [hhdr, ↓reduceIte, letList_eq] at hgate
    unfold SpecVM.verifyGateHeader at hhdr
    rcases htab : SpecVM.expectedTables K q nt with ⟨eSp, eCov, eInv⟩
    rw [htab] at hhdr
    dsimp only at hhdr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhdr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnt_eq, hnt2⟩, hnt_hi⟩, hsp_eq⟩, hcov_eq⟩, hinv_eq⟩,
      hrow_eq⟩, hft_eq⟩, hfs_eq⟩, hme_eq⟩, hf2K_eq⟩, hpat_eq⟩, hinitU_eq⟩, hinitA_eq⟩ := hhdr
    have hspec := expectedTables_spec (K := K) hq hq3 hnt_eq hnt2 hnt_hi
    rw [htab] at hspec
    dsimp only at hspec
    obtain ⟨hsp_s, hcov_s, hinv_s⟩ := hspec
    rw [← hsp_eq, ← hrow_eq] at hsp_s
    rw [← hcov_eq, ← hft_eq] at hcov_s
    rw [← hinv_eq] at hinv_s
    rw [mkSpread_eq_packBytes] at hfs_eq
    rw [mkEven_eq_packChunks] at hme_eq
    let root : SpecVM.Frame := ⟨K - 1, initAct, initUncov, 1, 0, true⟩
    have hsel1 : selSet nt 1 = {1} := by
      ext y
      simp only [selSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hy1, _⟩, htb⟩
        rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at htb
        omega
      · rintro rfl
        exact ⟨⟨le_refl 1, by omega⟩, rfl⟩
    have hinitA_pack : initAct = packChunks 8 nt (fun j => if j = 0 then 0 else 1) := by
      have h1_pack : (1 : ℕ) = packChunks 8 nt (fun j => if j = 0 then 1 else 0) := by
        simpa using packBytes_single nt 0 (by omega)
      rw [hinitA_eq, hfs_eq]
      conv_lhs => rhs; rw [h1_pack]
      rw [packBytes_xor nt (fun _ => 1) (fun j => if j = 0 then 1 else 0)
        (fun _ _ => by norm_num) (fun _ _ => by split_ifs <;> norm_num)]
      apply packChunks_congr 8 nt
      intro j _
      by_cases hj0 : j = 0 <;> simp [hj0]
    have hrootWF : FrameWF K q nt root := by
      refine ⟨⟨fun j => if j = 0 then 0 else 1, fun j _ => by dsimp; split_ifs <;> norm_num,
        hinitA_pack⟩,
        ?_, ?_, fun _ _ => Nat.zero_testBit _, ?_⟩
      · intro k hk
        dsimp only [root]
        rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      · intro j hj hsel_j
        dsimp only [root] at hsel_j ⊢
        rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hsel_j
        subst j
        have htb0 := testBit_packBytes nt (fun j => if j = 0 then 0 else 1)
          (fun _ _ => by split_ifs <;> norm_num) 0 0 (by omega) (by norm_num)
        simpa [hinitA_pack] using htb0
      · intro t ht1 ht2 hunc_t y hy
        dsimp only [root] at hunc_t hy
        rw [hsel1, Finset.mem_singleton] at hy
        subst hy
        rw [hinitU_eq, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hunc_t
        obtain ⟨hft_t, hnot1⟩ := hunc_t
        rw [hft_t, hcov_s 1 (le_refl 1) (by omega),
          testBit_packBits nt _ (fun _ _ => by split_ifs <;> norm_num) (by omega),
          show t - 1 + 1 = t by omega] at hnot1
        cases hbad1 : isBadClassAt K q 1 t
        · rfl
        · simp [hbad1] at hnot1
    have hnot := runStream_sound H hK hq hqK hnt_eq hnt2 hnt_hi
      hsp_s hcov_s hinv_s hft_eq hfs_eq hme_eq hf2K_eq hpat_eq hv hprim (fun _ => htight v hv hprim)
      (by simp)
      (nRecords + chunks.length + 16) 0 0 chunks 0 0 0 [] [root]
      (fun F hmem => by rw [List.mem_singleton.mp hmem]; exact hrootWF)
      (fun h => (h rfl).elim)
      (fun _ F' _ _ => accValid_zero K q nt v F')
      hgate
    apply hnot (Or.inr ⟨root, List.mem_singleton_self _, ?_⟩)
    refine ⟨fun _ _ _ _ htb => by simp [root] at htb, ?_⟩
    dsimp only [root]
    simp only [↓reduceIte]
    have hnd_i : ∀ i : Fin K, ¬ (q : ℤ) ∣ (v i : ℤ) := by
      intro i hd
      exact hnd_prod ((Int.natCast_dvd_natCast.mp hd).trans
        (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
    obtain ⟨a₀, ha₀1, ha₀q, _, _, hmem1⟩ :=
      exists_unit_smul_mem_one (by omega) hq hq3 hnd_i (witnessFree_of_counterexample v hv.2 q)
    refine ⟨⟨fun i => (a₀ : ℤ) * (v i : ℤ), a₀, ha₀1, ha₀q, rfl, hmem1⟩, fun c hcIn => ?_⟩
    obtain ⟨a, ha1, haq, rfl, h1c⟩ := hcIn
    have hnd_a : ¬ (q : ℤ) ∣ (a : ℤ) := by
      intro hd
      have hdN : q ∣ a := Int.natCast_dvd_natCast.mp hd
      have := Nat.le_of_dvd ha1 hdN; omega
    have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hnd_av : ∀ i : Fin K, ¬ (q : ℤ) ∣ (a : ℤ) * (v i : ℤ) := by
      intro i hd
      rcases hpZ.dvd_or_dvd hd with h1 | h2
      · exact hnd_a h1
      · exact hnd_i i h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hnt_eq]
      exact classOf_bounds_of_not_dvd hq3 hqodd (hnd_av i)
    · rw [hsel1, Finset.singleton_subset_iff]
      exact h1c
    · intro y hyS hy_not
      rw [hsel1, Finset.mem_singleton] at hy_not
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
      dsimp only at hy_not ⊢
      obtain ⟨hy1, hy2⟩ := classOf_bounds_of_not_dvd hq3 hqodd (hnd_av i)
      rw [← hnt_eq] at hy2
      have htb := testBit_packBytes nt (fun j => if j = 0 then 0 else 1)
        (fun _ _ => by split_ifs <;> norm_num)
        (classOf q ((a : ℤ) * (v i : ℤ)) - 1) 0 (by omega) (by norm_num)
      rw [add_zero, ← hinitA_pack] at htb
      rw [htb]
      have hne0 : classOf q ((a : ℤ) * (v i : ℤ)) - 1 ≠ 0 := by omega
      simp [hne0]
    · dsimp only [root]
      rw [hsel1]
      have hsdiff_eq : classSet q (fun i => (a : ℤ) * (v i : ℤ)) \ {1} =
          (classSet q (fun i => (a : ℤ) * (v i : ℤ))).erase 1 := by
        ext y; simp [Finset.mem_erase, and_comm]
      rw [hsdiff_eq, Finset.card_erase_of_mem h1c]
      have hle : (classSet q (fun i => (a : ℤ) * (v i : ℤ))).card ≤ K := by
        calc (classSet q _).card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
          _ = K := by simp
      omega
  · simp [hhdr] at hgate


/-! ## §6  Exact Functional Equivalence Between Primitive-`Nat` `LaneFarkasVM` and `SpecVM` -/

section VMEquiv

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem nat_succ_eq (a : Nat) : Nat.succ a = a + 1 := rfl
private theorem nat_land_eq (a b : Nat) : Nat.land a b = (a &&& b) := rfl
private theorem nat_lor_eq (a b : Nat) : Nat.lor a b = (a ||| b) := rfl
private theorem nat_xor_eq (a b : Nat) : Nat.xor a b = (a ^^^ b) := rfl
private theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = (a <<< b) := rfl
private theorem nat_shr_eq (a b : Nat) : Nat.shiftRight a b = (a >>> b) := rfl
private theorem nat_beq_eq (a b : Nat) : Nat.beq a b = (a == b) := rfl
private theorem bool_beq_eq (a b : Bool) : Bool.beq a b = (a == b) := rfl

private theorem vm_letNat_eq {α : Type} (x : Nat) (k : Nat → α) :
    LaneFarkasVM.letNat x k = k x := by
  cases x <;> rfl

private theorem spec_letNat_eq {α : Type} (x : Nat) (k : Nat → α) :
    SpecVM.letNat x k = k x := by
  cases x <;> rfl

private theorem vm_letList_eq {α : Type} : ∀ (xs : List Nat) (k : List Nat → α),
    LaneFarkasVM.letList xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by
    simp only [LaneFarkasVM.letList, vm_letNat_eq]
    exact vm_letList_eq xs (fun vxs => k (x :: vxs))

private theorem nat_ble_decide (a b : Nat) :
    Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, decide_eq_true h]
  · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))
    rw [hf, decide_eq_false h]

private theorem vm_foldedMod_eq_spec (q a : Nat) :
    LaneFarkasVM.foldedMod q a = SpecVM.foldedMod q a := by
  unfold LaneFarkasVM.foldedMod SpecVM.foldedMod
  dsimp only
  simp only [nat_mod_eq, nat_sub_eq, nat_ble_decide]
  by_cases h : a % q ≤ q - a % q <;> simp [h]

private theorem vm_expectedTables_loopX_eq (q N curT : Nat) :
    ∀ (x rowSp : Nat),
      LaneFarkasVM.expectedTables.loopT.loopX q N curT x rowSp =
        SpecVM.expectedTables.loopT.loopX q N curT x rowSp
  | 0, _ => rfl
  | x' + 1, rowSp => by
    unfold LaneFarkasVM.expectedTables.loopT.loopX SpecVM.expectedTables.loopT.loopX
    dsimp only
    simp only [vm_foldedMod_eq_spec]
    exact vm_expectedTables_loopX_eq q N curT x' _

private theorem vm_expectedTables_loopT_eq (q nt N : Nat) :
    ∀ (t spAcc : Nat),
      LaneFarkasVM.expectedTables.loopT q nt N t spAcc =
        SpecVM.expectedTables.loopT q nt N t spAcc
  | 0, _ => rfl
  | t' + 1, spAcc => by
    unfold LaneFarkasVM.expectedTables.loopT SpecVM.expectedTables.loopT
    dsimp only
    rw [vm_expectedTables_loopX_eq]
    exact vm_expectedTables_loopT_eq q nt N t' _

private theorem vm_expectedTables_loopTc_eq (q N curX : Nat) :
    ∀ (t cMask : Nat),
      LaneFarkasVM.expectedTables.loopXI.loopTc q N curX t cMask =
        SpecVM.expectedTables.loopXI.loopTc q N curX t cMask
  | 0, _ => rfl
  | t' + 1, cMask => by
    unfold LaneFarkasVM.expectedTables.loopXI.loopTc SpecVM.expectedTables.loopXI.loopTc
    dsimp only
    simp only [vm_foldedMod_eq_spec]
    exact vm_expectedTables_loopTc_eq q N curX t' _

private theorem vm_expectedTables_loopXI_eq (q nt N : Nat) :
    ∀ (x covAcc invAcc : Nat),
      LaneFarkasVM.expectedTables.loopXI q nt N x covAcc invAcc =
        SpecVM.expectedTables.loopXI q nt N x covAcc invAcc
  | 0, _, _ => rfl
  | x' + 1, covAcc, invAcc => by
    unfold LaneFarkasVM.expectedTables.loopXI SpecVM.expectedTables.loopXI
    dsimp only
    have hpm : LaneFarkasVM.powMod (x' + 1) (q - 2) q = SpecVM.powMod (x' + 1) (q - 2) q := rfl
    rw [vm_expectedTables_loopTc_eq, hpm, vm_foldedMod_eq_spec]
    exact vm_expectedTables_loopXI_eq q nt N x' _ _

private theorem vm_expectedTables_eq_spec (K q nt : Nat) :
    LaneFarkasVM.expectedTables K q nt = SpecVM.expectedTables K q nt := by
  unfold LaneFarkasVM.expectedTables SpecVM.expectedTables
  dsimp only
  rw [vm_expectedTables_loopXI_eq, vm_expectedTables_loopT_eq]

private theorem vm_getSp_eq (spT nt rowMask t : Nat) :
    LaneFarkasVM.getSp spT nt rowMask t = SpecVM.getSp spT nt rowMask t := rfl

private theorem vm_getCov_eq (covT nt fullTime x : Nat) :
    LaneFarkasVM.getCov covT nt fullTime x = SpecVM.getCov covT nt fullTime x := rfl

private theorem vm_getInv_eq (invT x : Nat) :
    LaneFarkasVM.getInv invT x = SpecVM.getInv invT x := rfl

private theorem vm_lagrangianExcess_eq (gAcc active maskEven tau : Nat) :
    LaneFarkasVM.lagrangianExcess gAcc active maskEven tau =
      SpecVM.lagrangianExcess gAcc active maskEven tau := rfl

private theorem vm_addPlane_eq (nt uncov spT rowMask p g wTot : Nat) :
    LaneFarkasVM.addPlane nt uncov spT rowMask p g wTot =
      SpecVM.addPlane nt uncov spT rowMask p g wTot := by
  unfold LaneFarkasVM.addPlane SpecVM.addPlane
  dsimp only
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_land_eq, nat_shr_eq, nat_beq_eq,
    nat_ble_decide, vm_getSp_eq, Bool.and_assoc]
  cases (((p >>> 9) &&& 15) == 0) <;> simp only [↓reduceIte, Bool.false_eq_true]
  cases (decide (1 ≤ (p &&& 511)) && (decide ((p &&& 511) ≤ nt) && (((uncov >>> ((p &&& 511) - 1))
    &&& 1) == 1))) <;>
    simp only [↓reduceIte, Bool.false_eq_true]
  by_cases h : wTot + ((p >>> 9) &&& 15) ≤ 63 <;> simp [h]

private theorem vm_add3Planes_eq (nt uncov spT rowMask p1 p2 p3 g wTot : Nat) :
    LaneFarkasVM.add3Planes nt uncov spT rowMask p1 p2 p3 g wTot =
      SpecVM.add3Planes nt uncov spT rowMask p1 p2 p3 g wTot := by
  unfold LaneFarkasVM.add3Planes SpecVM.add3Planes
  rw [vm_addPlane_eq]
  rcases SpecVM.addPlane nt uncov spT rowMask p1 g wTot with ⟨b1, g1, w1⟩
  cases b1
  · rfl
  · dsimp only
    rw [vm_addPlane_eq]
    rcases SpecVM.addPlane nt uncov spT rowMask p2 g1 w1 with ⟨b2, g2, w2⟩
    cases b2
    · rfl
    · dsimp only
      exact vm_addPlane_eq nt uncov spT rowMask p3 g2 w2

private theorem vm_symKillSpreadGo_eq (q x invT fuel : Nat) :
    ∀ (m acc : Nat),
      LaneFarkasVM.symKillSpreadGo q x invT fuel m acc = SpecVM.symKillSpread.go q x invT fuel m
        acc := by
  unfold LaneFarkasVM.symKillSpreadGo
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro m acc
    unfold SpecVM.symKillSpread.go
    dsimp only at ih ⊢
    simp only [nat_beq_eq, nat_mul_eq, nat_succ_eq, nat_xor_eq, nat_lor_eq, nat_shl_eq,
      nat_sub_eq, vm_getInv_eq, vm_foldedMod_eq_spec] at ih ⊢
    cases (m == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih _ _
    · rfl

private theorem vm_symKillSpread_eq (q nt x invT rootExcl : Nat) :
    LaneFarkasVM.symKillSpread q nt x invT rootExcl =
      SpecVM.symKillSpread q nt x invT rootExcl :=
  vm_symKillSpreadGo_eq q x invT nt rootExcl 0

private theorem vm_mapMaskByUnitGo_eq (q u fuel : Nat) :
    ∀ (m acc : Nat),
      LaneFarkasVM.mapMaskByUnitGo q u fuel m acc = SpecVM.mapMaskByUnit.go q u fuel m acc := by
  unfold LaneFarkasVM.mapMaskByUnitGo
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro m acc
    unfold SpecVM.mapMaskByUnit.go
    dsimp only at ih ⊢
    simp only [nat_beq_eq, nat_mul_eq, nat_succ_eq, nat_xor_eq, nat_lor_eq, nat_shl_eq,
      nat_sub_eq, vm_foldedMod_eq_spec] at ih ⊢
    cases (m == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih _ _
    · rfl

private theorem vm_mapMaskByUnit_eq (q K u sel : Nat) :
    LaneFarkasVM.mapMaskByUnit q K u sel = SpecVM.mapMaskByUnit q K u sel :=
  vm_mapMaskByUnitGo_eq q u (K + 2) sel 0

private theorem vm_bitsToClasses_eq (sel rem : Nat) :
    ∀ (x : Nat), LaneFarkasVM.bitsToClasses sel rem x = SpecVM.bitsToClasses sel rem x := by
  unfold LaneFarkasVM.bitsToClasses
  induction rem with
  | zero => intro _; rfl
  | succ r ih =>
    intro x
    unfold SpecVM.bitsToClasses
    dsimp only at ih ⊢
    simp only [nat_succ_eq, nat_beq_eq, nat_land_eq, nat_shr_eq, nat_sub_eq] at ih ⊢
    rw [ih (x + 1)]
    cases (((sel >>> (x - 1)) &&& 1) == 1) <;> rfl

private theorem vm_dKillMaskAux_eq (K M2 N full2K T : Nat) :
    ∀ (ws ps : List Nat) (acc : Nat),
      LaneFarkasVM.dKillMaskAux K M2 N full2K T ws ps acc =
        SpecVM.dKillMaskAux K M2 N full2K T ws ps acc
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: ws, p :: ps, acc => by
    unfold LaneFarkasVM.dKillMaskAux SpecVM.dKillMaskAux
    dsimp only
    simp only [vm_letNat_eq, spec_letNat_eq, nat_succ_eq, nat_mul_eq, nat_add_eq,
      nat_xor_eq, nat_lor_eq, nat_land_eq, nat_beq_eq, vm_foldedMod_eq_spec, nat_ble_decide]
    by_cases h0 : (K + 1) * SpecVM.foldedMod M2 (T * a) < M2
    · have hle0 : ¬ (M2 ≤ (K + 1) * SpecVM.foldedMod M2 (T * a)) := Nat.not_le.mpr h0
      simp only [h0, hle0, decide_false, ↓reduceIte]
      by_cases h1 : (K + 1) * SpecVM.foldedMod M2 (T * (a + N)) < M2
      · have hle1 : ¬ (M2 ≤ (K + 1) * SpecVM.foldedMod M2 (T * (a + N))) := Nat.not_le.mpr h1
        simp only [h1, hle1, decide_false, ↓reduceIte]
        rfl
      · have hle1 : M2 ≤ (K + 1) * SpecVM.foldedMod M2 (T * (a + N)) := Nat.le_of_not_lt h1
        simp only [h1, hle1, decide_true, ↓reduceIte]
        cases ((0 ||| p) == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact vm_dKillMaskAux_eq K M2 N full2K T ws ps _
        · rfl
    · have hle0 : M2 ≤ (K + 1) * SpecVM.foldedMod M2 (T * a) := Nat.le_of_not_lt h0
      simp only [h0, hle0, decide_true, ↓reduceIte]
      by_cases h1 : (K + 1) * SpecVM.foldedMod M2 (T * (a + N)) < M2
      · have hle1 : ¬ (M2 ≤ (K + 1) * SpecVM.foldedMod M2 (T * (a + N))) := Nat.not_le.mpr h1
        simp only [h1, hle1, decide_false, ↓reduceIte]
        cases (((full2K ^^^ p) ||| 0) == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact vm_dKillMaskAux_eq K M2 N full2K T ws ps _
        · rfl
      · have hle1 : M2 ≤ (K + 1) * SpecVM.foldedMod M2 (T * (a + N)) := Nat.le_of_not_lt h1
        simp only [h1, hle1, decide_true, ↓reduceIte]
        cases (((full2K ^^^ p) ||| p) == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact vm_dKillMaskAux_eq K M2 N full2K T ws ps _
        · rfl

private theorem vm_addDWit_eq (K M2 N full2K : Nat) (w patO : List Nat) (T cov : Nat) :
    LaneFarkasVM.addDWit K M2 N full2K w patO T cov =
      SpecVM.addDWit K M2 N full2K w patO T cov := by
  unfold LaneFarkasVM.addDWit SpecVM.addDWit
  simp only [nat_beq_eq, nat_lor_eq, vm_dKillMaskAux_eq]
  cases (T == 0) <;> rfl

private theorem vm_add4DWits_eq (K M2 N full2K : Nat) (w patO : List Nat) (t1 t2 t3 t4 cov : Nat) :
    LaneFarkasVM.add4DWits K M2 N full2K w patO t1 t2 t3 t4 cov =
      SpecVM.add4DWits K M2 N full2K w patO t1 t2 t3 t4 cov := by
  unfold LaneFarkasVM.add4DWits SpecVM.add4DWits
  simp only [vm_letNat_eq, spec_letNat_eq, vm_addDWit_eq]

private theorem vm_parityBits_eq : ∀ (ws : List Nat) (j : Nat),
    LaneFarkasVM.parityBits ws j = SpecVM.parityBits ws j
  | [], _ => rfl
  | a :: ws, j => by
    unfold LaneFarkasVM.parityBits SpecVM.parityBits
    dsimp only
    simp only [nat_beq_eq, nat_mod_eq, nat_shl_eq, nat_lor_eq, nat_succ_eq]
    rw [vm_parityBits_eq ws (j + 1)]
    cases (a % 2 == 1) <;> rfl

private theorem vm_odd1Neighbors_eq (δev r : Nat) : ∀ (j : Nat),
    LaneFarkasVM.odd1Neighbors δev r j = SpecVM.odd1Neighbors δev r j := by
  unfold LaneFarkasVM.odd1Neighbors
  induction r with
  | zero => intro _; rfl
  | succ r' ih =>
    intro j
    unfold SpecVM.odd1Neighbors
    dsimp only at ih ⊢
    simp only [nat_lor_eq, nat_shl_eq, nat_xor_eq, nat_succ_eq] at ih ⊢
    rw [ih (j + 1)]

private theorem vm_freeEvenOdd1Mask_eq (K e : Nat) (w : List Nat) :
    LaneFarkasVM.freeEvenOdd1Mask K e w = SpecVM.freeEvenOdd1Mask K e w := by
  unfold LaneFarkasVM.freeEvenOdd1Mask SpecVM.freeEvenOdd1Mask
  dsimp only
  simp only [nat_beq_eq, nat_lor_eq, nat_shl_eq, vm_parityBits_eq, vm_odd1Neighbors_eq]
  cases (e == 0) <;> rfl

private theorem vm_childOf_eq (N δ : Nat) : ∀ (ws : List Nat) (j : Nat),
    LaneFarkasVM.childOf N δ ws j = SpecVM.childOf N δ ws j
  | [], _ => rfl
  | a :: ws, j => by
    unfold LaneFarkasVM.childOf SpecVM.childOf
    dsimp only
    simp only [nat_beq_eq, nat_land_eq, nat_shr_eq, nat_add_eq, nat_succ_eq]
    rw [vm_childOf_eq N δ ws (j + 1)]
    cases (((δ >>> j) &&& 1) == 1) <;> simp

private theorem vm_stackEq_eq : ∀ (as bs : List LaneFarkasVM.Frame),
    LaneFarkasVM.stackEq as bs = SpecVM.stackEq as bs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold LaneFarkasVM.stackEq SpecVM.stackEq LaneFarkasVM.frameEq SpecVM.frameEq
    dsimp only
    rw [vm_stackEq_eq as bs]
    simp only [nat_beq_eq, bool_beq_eq, Bool.and_assoc]

private theorem vm_checkDisjointSelAct_eq (sel active r : Nat) : ∀ (j : Nat),
    LaneFarkasVM.checkDisjointSelAct sel active r j = SpecVM.checkDisjointSelAct sel active r j :=
      by
  unfold LaneFarkasVM.checkDisjointSelAct
  induction r with
  | zero => intro _; rfl
  | succ r' ih =>
    intro j
    unfold SpecVM.checkDisjointSelAct
    dsimp only at ih ⊢
    simp only [nat_beq_eq, nat_land_eq, nat_shr_eq, nat_mul_eq, nat_succ_eq] at ih ⊢
    rw [ih (j + 1)]

private theorem vm_checkUncovSel_eq (nt covT fullTime uncov sel r : Nat) : ∀ (x : Nat),
    LaneFarkasVM.checkUncovSel nt covT fullTime uncov sel r x =
      SpecVM.checkUncovSel nt covT fullTime uncov sel r x := by
  unfold LaneFarkasVM.checkUncovSel
  induction r with
  | zero => intro _; rfl
  | succ r' ih =>
    intro x
    unfold SpecVM.checkUncovSel
    dsimp only at ih ⊢
    simp only [nat_beq_eq, nat_land_eq, nat_shr_eq, nat_sub_eq, nat_succ_eq, vm_getCov_eq] at ih ⊢
    rw [ih (x + 1)]
    cases (((sel >>> (x - 1)) &&& 1) == 1) <;> rfl

private theorem vm_checkStackWF_eq (nt covT fullTime fullSpread : Nat) :
    ∀ (st : List LaneFarkasVM.Frame),
      LaneFarkasVM.checkStackWF nt covT fullTime fullSpread st =
        SpecVM.checkStackWF nt covT fullTime fullSpread st
  | [] => rfl
  | F :: fs => by
    unfold LaneFarkasVM.checkStackWF SpecVM.checkStackWF LaneFarkasVM.checkFrameWF
      SpecVM.checkFrameWF
    rw [vm_checkStackWF_eq nt covT fullTime fullSpread fs,
      vm_checkDisjointSelAct_eq, vm_checkUncovSel_eq]
    simp only [nat_beq_eq, nat_land_eq, nat_shr_eq, Bool.and_assoc]

private theorem vm_pushRemChildren_eq (e1 N : Nat) (w : List Nat) (fuel : Nat) :
    ∀ (rem : Nat) (acc : List LaneFarkasVM.DFrame),
      LaneFarkasVM.pushRemChildren e1 N w fuel rem acc =
        SpecVM.pushRemChildren e1 N w fuel rem acc := by
  unfold LaneFarkasVM.pushRemChildren
  induction fuel with
  | zero =>
    intro rem acc
    unfold SpecVM.pushRemChildren
    change (match rem == 0 with | true => some acc | false => none) = _
    cases (rem == 0) <;> simp
  | succ f ih =>
    intro rem acc
    unfold SpecVM.pushRemChildren
    dsimp only at ih ⊢
    simp only [nat_beq_eq, nat_xor_eq, nat_shl_eq, vm_letNat_eq, vm_letList_eq,
      spec_letNat_eq, LaneFarkasBridge.letList_eq, vm_childOf_eq] at ih ⊢
    cases (rem == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih _ _
    · rfl

private theorem vm_pushCandDFrames_eq (baseW : List Nat) (sel active rem : Nat) :
    ∀ (x : Nat) (acc : List LaneFarkasVM.DFrame),
      LaneFarkasVM.pushCandDFrames baseW sel active rem x acc =
        SpecVM.pushCandDFrames baseW sel active rem x acc := by
  unfold LaneFarkasVM.pushCandDFrames
  induction rem with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro x acc
    unfold SpecVM.pushCandDFrames
    dsimp only at ih ⊢
    simp only [nat_sub_eq, nat_beq_eq, nat_land_eq, nat_shr_eq, nat_mul_eq, nat_succ_eq,
      vm_letList_eq, LaneFarkasBridge.letList_eq] at ih ⊢
    rw [ih (x + 1)]
    cases ((((sel >>> (x - 1)) &&& 1) == 1) || (((active >>> (8 * (x - 1))) &&& 1) == 1)) <;> rfl

private theorem vm_stepDyadicRecord_eq
    (K q full2K : Nat) (patO : List Nat)
    (e : Nat) (w : List Nat) (dRest : List LaneFarkasVM.DFrame)
    (rec64 dCov : Nat) :
    LaneFarkasVM.stepDyadicRecord K q full2K patO e w dRest rec64 dCov =
      SpecVM.stepDyadicRecord K q full2K patO e w dRest rec64 dCov := by
  unfold LaneFarkasVM.stepDyadicRecord SpecVM.stepDyadicRecord
  dsimp only
  simp only [nat_beq_eq, nat_land_eq, nat_shr_eq, nat_mul_eq, nat_shl_eq, nat_xor_eq,
    nat_lor_eq, nat_succ_eq, vm_letNat_eq, spec_letNat_eq, vm_add4DWits_eq,
    vm_freeEvenOdd1Mask_eq, vm_pushRemChildren_eq, nat_ble_decide]
  cases (((rec64 >>> 3) &&& 1) == 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases ((full2K &&& (full2K ^^^ (_ ||| _))) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases he : e ≤ 12
      · have he13 : e < 13 := by omega
        simp only [he, he13, decide_true, ↓reduceIte]; rfl
      · have he13 : ¬ e < 13 := by omega
        simp only [he, he13, decide_false, ↓reduceIte]
    · rfl
  · rfl

private theorem vm_runStream_eq
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) (outStack : List LaneFarkasVM.Frame) :
    ∀ (fuel buf rem : Nat) (chunks : List Nat) (gAcc wAcc dCov : Nat)
      (dStack : List LaneFarkasVM.DFrame) (stack : List LaneFarkasVM.Frame),
      LaneFarkasVM.runStream allowTight K q nt spT covT invT rowMask maskEven
        fullTime fullSpread full2K
        patO outStack fuel buf rem chunks gAcc wAcc dCov dStack stack =
      SpecVM.runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
        patO outStack fuel buf rem chunks gAcc wAcc dCov dStack stack
  | 0, _, _, _, _, _, _, _, _ => rfl
  | fuel' + 1, buf, rem, chunks, gAcc, wAcc, dCov, dStack, stack => by
    let cfg : LaneFarkasVM.GateCfg :=
      ⟨allowTight, K, q, nt, spT, covT, invT, rowMask, maskEven, fullTime, fullSpread, full2K, patO⟩
    have ih : LaneFarkasVM.runStreamCfg cfg outStack fuel' =
        SpecVM.runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
          patO outStack fuel' := by
      funext b r cs g w dc ds st
      exact vm_runStream_eq allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
        full2K
        patO outStack fuel' b r cs g w dc ds st
    change LaneFarkasVM.stepStream cfg outStack (LaneFarkasVM.runStreamCfg cfg outStack fuel')
      buf rem chunks gAcc wAcc dCov dStack stack = _
    rw [ih]
    unfold LaneFarkasVM.stepStream LaneFarkasVM.stepStreamWith
    conv_rhs => unfold SpecVM.runStream
    cases dStack with
    | cons df dRest =>
      rcases df with ⟨e, w⟩
      dsimp only
      simp only [nat_beq_eq, nat_land_eq, nat_shr_eq, nat_sub_eq, vm_letNat_eq, spec_letNat_eq,
        vm_stepDyadicRecord_eq]
      cases (rem == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (((buf &&& 0xFFFFFFFFFFFFFFFF) &&& 7) == 6) <;> rfl
      · simp only [↓reduceIte]; cases chunks <;> rfl
    | nil =>
      cases stack with
      | nil =>
        dsimp only
        rw [vm_stackEq_eq]
        simp only [id_eq, nat_beq_eq, Bool.and_assoc]
      | cons F restStack =>
        rcases F with ⟨slots, active, uncov, sel, rootExcl, onSpine⟩
        dsimp only
        simp only [nat_beq_eq, nat_land_eq, nat_shr_eq, nat_sub_eq, vm_letNat_eq, spec_letNat_eq]
        cases (rem == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          unfold LaneFarkasVM.stepNormalDisp
          dsimp only
          simp only [nat_land_eq]
          set rec64 := buf &&& 0xFFFFFFFFFFFFFFFF
          have hop_lt : (rec64 &&& 7) < 8 := by
            rw [show (7 : Nat) = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (by decide)
          rcases (by omega : (rec64 &&& 7) = 0 ∨ (rec64 &&& 7) = 1 ∨ (rec64 &&& 7) = 2 ∨
              (rec64 &&& 7) = 3 ∨ (rec64 &&& 7) = 4 ∨ (rec64 &&& 7) = 5 ∨ (rec64 &&& 7) = 6 ∨
              (rec64 &&& 7) = 7) with hop | hop | hop | hop | hop | hop | hop | hop
          · -- op = 0
            rw [hop]; dsimp only
            unfold LaneFarkasVM.stepOp0
            dsimp only [cfg]
            simp only [nat_land_eq, nat_shr_eq, nat_beq_eq, nat_sub_eq, nat_shl_eq,
              nat_ble_decide, vm_bitsToClasses_eq, vm_mapMaskByUnit_eq, Bool.and_assoc]
            cases allowTight <;> cases (gAcc == 0) <;> cases (wAcc == 0) <;>
              cases (slots == 0) <;> cases (uncov == 0) <;>
              cases decide (1 ≤ ((rec64 >>> 3) &&& 1023)) <;>
              cases decide (((rec64 >>> 3) &&& 1023) ≤ nt) <;>
              cases ((SpecVM.bitsToClasses sel nt 1).length == K) <;>
              cases (SpecVM.mapMaskByUnit q K ((rec64 >>> 3) &&& 1023) sel == (1 <<< K) - 1) <;> rfl
          · -- op = 1
            rw [hop]; dsimp only
            unfold LaneFarkasVM.stepOp1
            dsimp only [cfg]
            simp only [nat_shr_eq, nat_beq_eq, nat_land_eq, nat_sub_eq, nat_ble_decide,
              vm_getSp_eq, Bool.and_assoc]
            cases (gAcc == 0) <;> cases (wAcc == 0) <;>
              cases decide (1 ≤ (rec64 >>> 3)) <;> cases decide ((rec64 >>> 3) ≤ nt) <;>
              cases (((uncov >>> ((rec64 >>> 3) - 1)) &&& 1) == 1) <;>
              cases (slots == 0) <;>
              cases ((SpecVM.getSp spT nt rowMask (rec64 >>> 3) &&& active) == 0) <;> rfl
          · -- op = 2
            rw [hop]; dsimp only
            unfold LaneFarkasVM.stepOp2
            dsimp only [cfg]
            simp only [nat_land_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, vm_add3Planes_eq,
              vm_lagrangianExcess_eq, nat_ble_decide, Bool.and_assoc]
            rcases SpecVM.add3Planes nt uncov spT rowMask ((rec64 >>> 10) &&& 8191)
              ((rec64 >>> 23) &&& 8191) ((rec64 >>> 36) &&& 8191) gAcc wAcc with ⟨b3, gTot, wTot⟩
            cases b3
            · rfl
            · dsimp only
              cases (decide (1 ≤ wTot) && (decide (wTot ≤ 63) && decide (((rec64 >>> 3) &&& 127) ≤
                64)))
              · rfl
              · simp only [↓reduceIte]
                by_cases hlt : slots * ((rec64 >>> 3) &&& 127) +
                    SpecVM.lagrangianExcess gTot active maskEven ((rec64 >>> 3) &&& 127) < wTot
                · simp [hlt, Nat.not_le.mpr hlt]
                · simp [hlt, Nat.le_of_not_lt hlt]
          · -- op = 3
            rw [hop]; dsimp only
            unfold LaneFarkasVM.stepOp3
            dsimp only [cfg]
            simp only [nat_shr_eq, nat_beq_eq, nat_sub_eq, nat_shl_eq, nat_mul_eq, nat_land_eq,
              nat_xor_eq, nat_lor_eq, nat_ble_decide, vm_letNat_eq,
              vm_symKillSpread_eq, vm_getCov_eq, vm_getInv_eq, Bool.and_assoc]
            cases ((gAcc == 0) && ((wAcc == 0) && (decide (1 ≤ slots) &&
              (decide (2 ≤ (rec64 >>> 3)) && decide ((rec64 >>> 3) ≤ nt)))))
            · rfl
            · simp only [↓reduceIte]
              cases ((active &&& (1 <<< (8 * ((rec64 >>> 3) - 1)))) == (1 <<< (8 * ((rec64 >>> 3)
                - 1))))
              · rfl
              · simp only [↓reduceIte]
                cases (rootExcl == 0) <;> cases onSpine <;> rfl
          · -- op = 4
            rw [hop]; dsimp only
            unfold LaneFarkasVM.stepOp4
            dsimp only [cfg]
            simp only [nat_land_eq, nat_shr_eq, vm_add3Planes_eq]
            rcases SpecVM.add3Planes nt uncov spT rowMask ((rec64 >>> 3) &&& 8191)
              ((rec64 >>> 16) &&& 8191) ((rec64 >>> 29) &&& 8191) gAcc wAcc with ⟨b3, g3, w3⟩
            cases b3
            · rfl
            · dsimp only
              rw [vm_addPlane_eq]
              rcases SpecVM.addPlane nt uncov spT rowMask ((rec64 >>> 42) &&& 8191) g3 w3 with
                ⟨b4, g4, w4⟩
              cases b4
              · rfl
              · simp [vm_letNat_eq]
          · -- op = 5
            rw [hop]; dsimp only
            unfold LaneFarkasVM.stepOp5
            dsimp only [cfg]
            simp only [nat_land_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_sub_eq,
              vm_add3Planes_eq, vm_lagrangianExcess_eq, vm_letNat_eq,
              nat_ble_decide, Bool.and_assoc]
            rcases SpecVM.add3Planes nt uncov spT rowMask ((rec64 >>> 17) &&& 8191)
              ((rec64 >>> 30) &&& 8191) ((rec64 >>> 43) &&& 8191) gAcc wAcc with ⟨b3, gTot, wTot⟩
            cases b3
            · rfl
            · dsimp only
              cases (decide (1 ≤ slots) && (decide (1 ≤ wTot) && (decide (wTot ≤ 63) &&
                (decide (((rec64 >>> 3) &&& 127) ≤ 64) && (decide (1 ≤ ((rec64 >>> 10) &&& 127)) &&
                  decide (((rec64 >>> 10) &&& 127) ≤ 64))))))
              · rfl
              · simp only [↓reduceIte]
                by_cases hle : (slots - 1) * ((rec64 >>> 3) &&& 127) +
                    SpecVM.lagrangianExcess gTot active maskEven ((rec64 >>> 3) &&& 127) +
                    ((rec64 >>> 10) &&& 127) ≤ wTot <;> simp [hle]
          · -- op = 6
            rw [hop]; dsimp only
            unfold LaneFarkasVM.stepOp6
            dsimp only [cfg]
            simp only [nat_beq_eq, vm_letList_eq, LaneFarkasBridge.letList_eq,
              vm_bitsToClasses_eq, vm_stepDyadicRecord_eq, Bool.and_assoc]
            cases ((gAcc == 0) && ((wAcc == 0) && ((slots == 0) && (uncov == 0))))
            · rfl
            · simp only [↓reduceIte]
              cases ((SpecVM.bitsToClasses sel nt 1).length == K) <;> rfl
          · -- op = 7
            rw [hop]; dsimp only
            unfold LaneFarkasVM.stepOp7
            dsimp only [cfg]
            simp only [nat_beq_eq, nat_sub_eq, vm_letList_eq, LaneFarkasBridge.letList_eq,
              vm_bitsToClasses_eq, vm_pushCandDFrames_eq, Bool.and_assoc]
            cases ((gAcc == 0) && ((wAcc == 0) && ((slots == 1) && (uncov == 0))))
            · rfl
            · simp only [↓reduceIte]
              cases ((SpecVM.bitsToClasses sel nt 1).length == K - 1) <;> rfl
        · simp only [↓reduceIte]
          cases chunks
          · dsimp only
            rw [vm_stackEq_eq]
            simp only [id_eq, Bool.and_assoc]
          · rfl

private theorem vm_verifyGateHeader_eq
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) :
    LaneFarkasVM.verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
      initUncov initAct patO =
    SpecVM.verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
      initUncov initAct patO := by
  unfold LaneFarkasVM.verifyGateHeader SpecVM.verifyGateHeader
  rw [vm_expectedTables_eq_spec]
  rfl

private theorem vm_verifyPrimeGate_eq
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) (nRecords : Nat) (chunks : List Nat) :
    LaneFarkasVM.verifyPrimeGate K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
      initUncov initAct patO nRecords chunks =
    SpecVM.verifyPrimeGate K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
      initUncov initAct patO nRecords chunks := by
  unfold LaneFarkasVM.verifyPrimeGate SpecVM.verifyPrimeGate
  rw [vm_verifyGateHeader_eq]
  cases SpecVM.verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
    initUncov initAct patO
  · rfl
  · simp only [↓reduceIte, nat_sub_eq, nat_add_eq, vm_letList_eq, LaneFarkasBridge.letList_eq]
    exact vm_runStream_eq true K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
      patO [] (nRecords + chunks.length + 16) 0 0 chunks 0 0 0 []
      [⟨K - 1, initAct, initUncov, 1, 0, true⟩]

private theorem vm_verifySegment_eq
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) (inStack outStack : List LaneFarkasVM.Frame)
    (nRecords : Nat) (chunks : List Nat) :
    LaneFarkasVM.verifySegment allowTight K q nt spT covT invT rowMask maskEven
      fullTime fullSpread full2K
      patO inStack outStack nRecords chunks =
    SpecVM.verifySegment allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
      patO inStack outStack nRecords chunks := by
  unfold LaneFarkasVM.verifySegment SpecVM.verifySegment
  rw [vm_checkStackWF_eq]
  cases SpecVM.checkStackWF nt covT fullTime fullSpread inStack
  · rfl
  · simp only [↓reduceIte, nat_add_eq, vm_letList_eq, LaneFarkasBridge.letList_eq]
    exact vm_runStream_eq allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread
      full2K
      patO outStack (nRecords + chunks.length + 16) 0 0 chunks 0 0 0 [] inStack

private theorem vm_chainSegments_to_spec
    {allowTight : Bool}
    {K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat}
    {patO : List Nat} {st : List LaneFarkasVM.Frame}
    (h : LaneFarkasVM.ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K patO st) :
    SpecVM.ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K patO st := by
  induction h with
  | done => exact SpecVM.ChainSegments.done
  | step hseg _ ih =>
    rw [vm_verifySegment_eq] at hseg
    exact SpecVM.ChainSegments.step hseg ih

private theorem vm_segmentedPrimeGate_to_spec
    {allowTight : Bool}
    {K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat}
    {patO : List Nat}
    (h : LaneFarkasVM.SegmentedPrimeGate allowTight K q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO) :
    SpecVM.SegmentedPrimeGate allowTight K q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO :=
  ⟨by rw [← vm_verifyGateHeader_eq]; exact h.1, vm_chainSegments_to_spec h.2⟩

end VMEquiv

/-- **Master Segmented Soundness Theorem (`prime_dvd_of_segmentedPrimeGate`).** -/
theorem prime_dvd_of_segmentedPrimeGate
    {allowTight : Bool}
    {K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : ℕ}
    {patO : List ℕ}
    (H : HypH K) (hK : 3 ≤ K) (hq : q.Prime) (hqK : K + 1 < q)
    (htight : allowTight = true → ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      IsTightLift K q (fun i => (v i : ℤ)) → False)
    (hsegGate : LaneFarkasVM.SegmentedPrimeGate allowTight K q nt spT covT invT rowMask maskEven
      fullTime
      fullSpread full2K initUncov initAct patO) :
    ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i :=
  prime_dvd_of_segmentedPrimeGate_spec H hK hq hqK htight (vm_segmentedPrimeGate_to_spec hsegGate)

/-- **Master Soundness Theorem (`prime_dvd_of_verifyPrimeGate`).** -/
theorem prime_dvd_of_verifyPrimeGate
    {K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct nRecords :
      ℕ}
    {patO chunks : List ℕ}
    (H : HypH K) (hK : 3 ≤ K) (hq : q.Prime) (hqK : K + 1 < q)
    (htight : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      IsTightLift K q (fun i => (v i : ℤ)) → False)
    (hgate : LaneFarkasVM.verifyPrimeGate K q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO nRecords chunks = true) :
    ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i :=
  prime_dvd_of_verifyPrimeGate_spec H hK hq hqK htight (by rwa [← vm_verifyPrimeGate_eq])

/-- Specialized segmented prime-gate bridge for `K = 7` (`N = 8 = 2^3`, `allowTight = false`). -/
theorem prime_dvd_P7_of_segGate
    {q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : ℕ}
    {patO : List ℕ}
    (hq : q.Prime) (hqK : 8 < q) (H7 : HypH 7)
    (hgate : LaneFarkasVM.SegmentedPrimeGate false 7 q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO) :
    ∀ v : Fin 7 → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i :=
  prime_dvd_of_segmentedPrimeGate H7 (by decide) hq hqK (fun h => Bool.noConfusion h) hgate

/-- Specialized segmented prime-gate bridge for `K = 8` (`q ∈ P8`). -/
theorem prime_dvd_P8_of_segGate
    {q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : ℕ}
    {patO : List ℕ}
    (hqP8 : q ∈ P8) (hqK : 9 < q) (H8 : HypH 8)
    (hgate : LaneFarkasVM.SegmentedPrimeGate true 8 q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO) :
    ∀ v : Fin 8 → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i :=
  prime_dvd_of_segmentedPrimeGate H8 (by decide) (P8_prime q hqP8) hqK
    (fun _ _ hv hprim hlift => tight_contra_P8 hqP8 H8 hv hprim hlift) hgate

/-- Specialized segmented prime-gate bridge for `K = 9` (`q ∈ P9`). -/
theorem prime_dvd_P9_of_segGate
    {q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : ℕ}
    {patO : List ℕ}
    (hqP9 : q ∈ P9) (hqK : 10 < q) (H9 : HypH 9)
    (hgate : LaneFarkasVM.SegmentedPrimeGate true 9 q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO) :
    ∀ v : Fin 9 → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i :=
  prime_dvd_of_segmentedPrimeGate H9 (by decide) (P9_prime q hqP9) hqK
    (fun _ _ hv hprim hlift => tight_contra_P9 hqP9 H9 hv hprim hlift) hgate

/-- Specialized prime-gate bridge for `K = 8` (`q ∈ P8`). -/
theorem prime_dvd_P8_of_gate
    {q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct nRecords : ℕ}
    {patO chunks : List ℕ}
    (hqP8 : q ∈ P8) (hqK : 9 < q) (H8 : HypH 8)
    (hgate : LaneFarkasVM.verifyPrimeGate 8 q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO nRecords chunks = true) :
    ∀ v : Fin 8 → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i :=
  prime_dvd_of_verifyPrimeGate H8 (by decide) (P8_prime q hqP8) hqK
    (fun _ hv hprim hlift => tight_contra_P8 hqP8 H8 hv hprim hlift) hgate

/-- Specialized prime-gate bridge for `K = 9` (`q ∈ P9`). -/
theorem prime_dvd_P9_of_gate
    {q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct nRecords : ℕ}
    {patO chunks : List ℕ}
    (hqP9 : q ∈ P9) (hqK : 10 < q) (H9 : HypH 9)
    (hgate : LaneFarkasVM.verifyPrimeGate 9 q nt spT covT invT rowMask maskEven fullTime
      fullSpread full2K initUncov initAct patO nRecords chunks = true) :
    ∀ v : Fin 9 → ℕ, IsCounterexample v → IsPrimitive v → q ∣ ∏ i, v i :=
  prime_dvd_of_verifyPrimeGate H9 (by decide) (P9_prime q hqP9) hqK
    (fun _ hv hprim hlift => tight_contra_P9 hqP9 H9 hv hprim hlift) hgate

end LonelyRunner
