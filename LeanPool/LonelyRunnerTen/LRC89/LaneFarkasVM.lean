/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

@[expose] public section

/-!
# Zero-Mathlib Pure-Kernel 8-Bit Lane-Packed Farkas + Inline Dyadic VM (`LaneFarkasVM.lean`)

Depends ONLY on Lean 4 `Init` (zero `Mathlib` imports) so per-prime certificate shard modules
(`LRC89.LRC7.P*`, `LRC89.LRC8.P*`, `LRC89.LRC9.P*`) load in `< 0.2s` and verify purely inside
Lean's kernel via `decide +kernel` (`0 sorry`, `0 axiom`, `0 native_decide`).

Engineered for minimal WHNF `Expr` allocation across both Lean's kernel and external kernel
verifiers (`nanoda_bin`, `con-ron`, `leanchecker`):
- Direct primitive `Nat` kernel operations (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.mod`,
  `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.beq`, `Nat.ble`,
  `Nat.succ`) and `Bool` match trees eliminate all `HAdd`/`HMul`/`HAnd`/`BEq`/`Decidable`
  typeclass projection chains during WHNF reduction.
- Direct `@Nat.rec` structural recursion with top-level per-opcode helpers (`stepOp0`..`stepOp7`,
  `stepNormalDisp`, `stepStream`) eliminates `Nat.brecOn` `PProd` closure towers and untaken-branch
  lambda instantiation.
- Strict Call-By-Value `Nat` / `List Nat` forcing (`letNat`, `letList`) at frame and dyadic
  boundaries prevents unreduced AST re-evaluation.

Mathematical soundness is proved in `LRC89.LaneFarkasBridge`.
-/

namespace LonelyRunner

namespace LaneFarkasVM

/-- Evaluates a natural number before passing it to its continuation. -/
@[inline] def letNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  @Nat.casesOn (fun _ => α) x (k 0) (fun n => k (Nat.succ n))

/-- Evaluates the entries of a list before passing it to its continuation. -/
def letList {α : Type} : List Nat → (List Nat → α) → α
  | [] => fun k => k []
  | x :: xs => fun k =>
    letNat x (fun vx => letList xs (fun vxs => k (vx :: vxs)))

/-- Gives the least natural representative of a residue up to sign. -/
def foldedMod (q a : Nat) : Nat :=
  let r := Nat.mod a q
  let qr := Nat.sub q r
  match Nat.ble r qr with
  | true => r
  | false => qr

/-- Modular inverse `x^(q - 2) mod q` by binary exponentiation (`q` prime). -/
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

/-- `O(K)` block-shift cylinder masks on `2^K` parity lifts (`patO[j]` has bit `δ` set iff bit `j` of `δ` is `1`). -/
def dBlockMask (L v : Nat) : Nat :=
  ((1 <<< L) - 1) <<< (v * L)

/-- Repeats a mask at a fixed bit stride to encode coordinate blocks. -/
def dRepMask : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, L, mask => mask ||| (dRepMask k L mask <<< L)

/-- Builds a mask for a dyadic coordinate with a fixed bit value. -/
def dFastPat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, a, v =>
    if a < m then dRepMask 2 (1 <<< m) (dFastPat m a v)
    else if a == m then dBlockMask (1 <<< m) v
    else 0

/-- Builds the odd-coordinate pattern masks for the dyadic checker. -/
def mkPatO (K : Nat) : List Nat :=
  let rec /-- Builds the pattern masks starting at the given coordinate. -/
    go (rem j : Nat) : List Nat :=
    match rem with
    | 0 => []
    | r + 1 => dFastPat K j 1 :: go r (j + 1)
  go K 0

/-- Extracts the byte-spaced spread row for time `t` from the packed table. -/
@[inline] def getSp (spT nt rowMask t : Nat) : Nat :=
  Nat.land (Nat.shiftRight spT (Nat.mul (Nat.mul 8 nt) (Nat.sub t 1))) rowMask

/-- Extracts the mask of times covered by residue class `x`. -/
@[inline] def getCov (covT nt fullTime x : Nat) : Nat :=
  Nat.land (Nat.shiftRight covT (Nat.mul nt (Nat.sub x 1))) fullTime

/-- Extracts the folded inverse of residue class `x` from the packed table. -/
@[inline] def getInv (invT x : Nat) : Nat :=
  Nat.land (Nat.shiftRight invT (Nat.mul 16 (Nat.sub x 1))) 65535

/-- Sums the positive parts of active lane gains above the threshold. -/
@[inline] def lagrangianExcess (gAcc active maskEven tau : Nat) : Nat :=
  let d := Nat.add (Nat.land gAcc (Nat.mul 127 active)) (Nat.mul (Nat.sub 128 tau) active)
  let hb := Nat.land (Nat.shiftRight d 7) active
  let e := Nat.land d (Nat.mul hb 127)
  let e1 := Nat.add (Nat.land e maskEven) (Nat.land (Nat.shiftRight e 8) maskEven)
  Nat.mod e1 65535

/-- Checks a weighted uncovered time and adds its spread row to the gains. -/
def addPlane (nt uncov spT rowMask p g wTot : Nat) : Bool × Nat × Nat :=
  let w := Nat.land (Nat.shiftRight p 9) 15
  match Nat.beq w 0 with
  | true => (true, g, wTot)
  | false =>
    let t := Nat.land p 511
    match Bool.and (Bool.and (Nat.ble 1 t) (Nat.ble t nt))
            (Nat.beq (Nat.land (Nat.shiftRight uncov (Nat.sub t 1)) 1) 1) with
    | true =>
      let wTot' := Nat.add wTot w
      match Nat.ble wTot' 63 with
      | true => (true, Nat.add g (Nat.mul w (getSp spT nt rowMask t)), wTot')
      | false => (false, 0, 0)
    | false => (false, 0, 0)

/-- Validates and accumulates three packed weighted time constraints. -/
def add3Planes (nt uncov spT rowMask p1 p2 p3 g wTot : Nat) : Bool × Nat × Nat :=
  match addPlane nt uncov spT rowMask p1 g wTot with
  | (false, _, _) => (false, 0, 0)
  | (true, g1, w1) =>
    match addPlane nt uncov spT rowMask p2 g1 w1 with
    | (false, _, _) => (false, 0, 0)
    | (true, g2, w2) => addPlane nt uncov spT rowMask p3 g2 w2

/-- Popcount-bounded set-bit iteration via kernel-accelerated `Nat.log2`. -/
def symKillSpreadGo (q x invT fuel : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat)
    (fun _ acc => acc)
    (fun _ ih m acc =>
      match Nat.beq m 0 with
      | true => acc
      | false =>
        let b := Nat.log2 m
        let z := foldedMod q (Nat.mul x (getInv invT (Nat.succ b)))
        ih (Nat.xor m (Nat.shiftLeft 1 b)) (Nat.lor acc (Nat.shiftLeft 1 (Nat.mul 8 (Nat.sub z 1)))))
    fuel

/-- Marks the active classes excluded by symmetry after choosing a class. -/
def symKillSpread (q nt x invT : Nat) (rootExcl : Nat) : Nat :=
  symKillSpreadGo q x invT nt rootExcl 0

/-- Accumulates the images of selected classes under the given unit. -/
def mapMaskByUnitGo (q u fuel : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat)
    (fun _ acc => acc)
    (fun _ ih m acc =>
      match Nat.beq m 0 with
      | true => acc
      | false =>
        let b := Nat.log2 m
        let z := foldedMod q (Nat.mul u (Nat.succ b))
        ih (Nat.xor m (Nat.shiftLeft 1 b)) (Nat.lor acc (Nat.shiftLeft 1 (Nat.sub z 1))))
    fuel

/-- Maps the selected residue classes under multiplication by a unit. -/
def mapMaskByUnit (q K u sel : Nat) : Nat :=
  mapMaskByUnitGo q u (Nat.add K 2) sel 0

/-- Extract selected classes `x ∈ [1, nt]` from 0-indexed bitmask `sel` in ascending order. -/
def bitsToClasses (sel rem : Nat) : Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih x =>
      let rest := ih (Nat.succ x)
      match Nat.beq (Nat.land (Nat.shiftRight sel (Nat.sub x 1)) 1) 1 with
      | true => x :: rest
      | false => rest)
    rem

/-- Bitmask `< 2^(2^K)` of lifts `δ < 2^K` of `w` (`|w| = K`, mod `N`) killed at time `T` on `M2 = 2 * N`. -/
def dKillMaskAux (K M2 N full2K T : Nat) : List Nat → List Nat → Nat → Nat
  | [] => fun ps acc =>
    match ps with
    | [] => acc
    | _ :: _ => 0
  | a :: ws => fun ps acc =>
    match ps with
    | [] => 0
    | p :: ps' =>
      let K1 := Nat.succ K
      let m0 := match Nat.ble M2 (Nat.mul K1 (foldedMod M2 (Nat.mul T a))) with
                | true => Nat.xor full2K p
                | false => 0
      let m1 := match Nat.ble M2 (Nat.mul K1 (foldedMod M2 (Nat.mul T (Nat.add a N)))) with
                | true => p
                | false => 0
      let cur := Nat.lor m0 m1
      match Nat.beq cur 0 with
      | true => 0
      | false => letNat (Nat.land acc cur) (fun acc' => dKillMaskAux K M2 N full2K T ws ps' acc')

/-- Adds dyadic lifts covered by the witness time to the coverage mask. -/
def addDWit (K M2 N full2K : Nat) (w patO : List Nat) (T cov : Nat) : Nat :=
  match Nat.beq T 0 with
  | true => cov
  | false => Nat.lor cov (dKillMaskAux K M2 N full2K T w patO full2K)

/-- Adds the coverage from four witness times to a dyadic coverage mask. -/
def add4DWits (K M2 N full2K : Nat) (w patO : List Nat) (t1 t2 t3 t4 cov : Nat) : Nat :=
  letNat (addDWit K M2 N full2K w patO t1 cov) fun c1 =>
  letNat (addDWit K M2 N full2K w patO t2 c1) fun c2 =>
  letNat (addDWit K M2 N full2K w patO t3 c2) fun c3 =>
  addDWit K M2 N full2K w patO t4 c3

/-- Lift index `δ_ev < 2^K` whose bit `j` equals `w[j] % 2` (making `w[j] + q * δ_j` even for odd `q`). -/
def parityBits : List Nat → Nat → Nat
  | [] => fun _ => 0
  | a :: ws => fun j =>
    let bit := match Nat.beq (Nat.mod a 2) 1 with
               | true => Nat.shiftLeft 1 j
               | false => 0
    Nat.lor bit (parityBits ws (Nat.succ j))

/-- Marks the parity patterns differing from a given pattern in one position. -/
def odd1Neighbors (δev r : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat)
    (fun _ => 0)
    (fun _ ih j => Nat.lor (Nat.shiftLeft 1 (Nat.xor δev (Nat.shiftLeft 1 j))) (ih (Nat.succ j)))
    r

/-- At the root, marks the all-even pattern and its one-odd neighbors. -/
def freeEvenOdd1Mask (K e : Nat) (w : List Nat) : Nat :=
  match Nat.beq e 0 with
  | true =>
    let δev := parityBits w 0
    Nat.lor (Nat.shiftLeft 1 δev) (odd1Neighbors δev K 0)
  | false => 0

/-- Lifts a tuple by adding the current modulus at the selected coordinates. -/
def childOf (N δ : Nat) : List Nat → Nat → List Nat
  | [] => fun _ => []
  | a :: ws => fun j =>
    let addN := match Nat.beq (Nat.land (Nat.shiftRight δ j) 1) 1 with
                | true => Nat.add a N
                | false => a
    addN :: childOf N δ ws (Nat.succ j)

/-- A pending residue-cover case with its selected and remaining classes. -/
structure Frame where
  /-- The number of classes still to select. -/
  slots    : Nat
  /-- The remaining classes encoded as byte-spaced lanes. -/
  active   : Nat
  /-- The mask of times still uncovered by the selected classes. -/
  uncov    : Nat
  /-- The bit mask of the selected residue classes. -/
  sel      : Nat
  /-- The root-spine exclusions used to break scaling symmetry. -/
  rootExcl : Nat
  /-- Whether root-spine symmetry checks still apply. -/
  onSpine  : Bool
  deriving DecidableEq

/-- Checks equality of the two search frames field by field. -/
def frameEq (a b : Frame) : Bool :=
  Bool.and (Nat.beq a.slots b.slots)
    (Bool.and (Nat.beq a.active b.active)
      (Bool.and (Nat.beq a.uncov b.uncov)
        (Bool.and (Nat.beq a.sel b.sel)
          (Bool.and (Nat.beq a.rootExcl b.rootExcl) (Bool.beq a.onSpine b.onSpine)))))

/-- Checks that two certificate search stacks coincide. -/
def stackEq : List Frame → List Frame → Bool
  | [] => fun bs =>
    match bs with
    | [] => true
    | _ :: _ => false
  | a :: as => fun bs =>
    match bs with
    | [] => false
    | b :: bs' => Bool.and (frameEq a b) (stackEq as bs')

/-- Checks that no selected class occurs in the active lane mask. -/
def checkDisjointSelAct (sel active r : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool)
    (fun _ => true)
    (fun _ ih j =>
      Bool.and
        (Bool.not (Bool.and (Nat.beq (Nat.land (Nat.shiftRight sel j) 1) 1)
                            (Nat.beq (Nat.land (Nat.shiftRight active (Nat.mul 8 j)) 1) 1)))
        (ih (Nat.succ j)))
    r

/-- Checks that each marked uncovered time is uncovered by the selected classes. -/
def checkUncovSel (nt covT fullTime uncov sel r : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool)
    (fun _ => true)
    (fun _ ih x =>
      let ok := match Nat.beq (Nat.land (Nat.shiftRight sel (Nat.sub x 1)) 1) 1 with
                | true => Nat.beq (Nat.land uncov (getCov covT nt fullTime x)) 0
                | false => true
      Bool.and ok (ih (Nat.succ x)))
    r

/-- Checks mask bounds and the selected-class invariants of a search frame. -/
def checkFrameWF (nt covT fullTime fullSpread : Nat) (F : Frame) : Bool :=
  Bool.and (Nat.beq (Nat.land F.active fullSpread) F.active)
    (Bool.and (Nat.beq (Nat.shiftRight F.sel nt) 0)
      (Bool.and (checkDisjointSelAct F.sel F.active nt 0)
        (Bool.and (Nat.beq (Nat.shiftRight F.rootExcl nt) 0)
          (checkUncovSel nt covT fullTime F.uncov F.sel nt 1))))

/-- Checks well-formedness of every frame in a search stack. -/
def checkStackWF (nt covT fullTime fullSpread : Nat) : List Frame → Bool
  | [] => true
  | F :: fs =>
    Bool.and (checkFrameWF nt covT fullTime fullSpread F)
      (checkStackWF nt covT fullTime fullSpread fs)

/-- A pending lift at a fixed dyadic depth. -/
structure DFrame where
  /-- The exponent of two in the current lifting modulus. -/
  e : Nat
  /-- The coordinates of the current lift, in list order. -/
  w : List Nat
  deriving DecidableEq

/-- Pushes the dyadic children indicated by the remaining lift mask. -/
def pushRemChildren (e1 N : Nat) (w : List Nat) (fuel : Nat) : Nat → List DFrame → Option (List DFrame) :=
  @Nat.rec (fun _ => Nat → List DFrame → Option (List DFrame))
    (fun rem acc => match Nat.beq rem 0 with | true => some acc | false => none)
    (fun _ ih rem acc =>
      match Nat.beq rem 0 with
      | true => some acc
      | false =>
        letNat (Nat.log2 rem) fun δ =>
        letNat (Nat.xor rem (Nat.shiftLeft 1 δ)) fun rem' =>
        letList (childOf N δ w 0) fun cw =>
        ih rem' (⟨e1, cw⟩ :: acc))
    fuel

/-- Pushes dyadic roots obtained by adding an active class to a candidate. -/
def pushCandDFrames (baseW : List Nat) (sel active rem : Nat) : Nat → List DFrame → List DFrame :=
  @Nat.rec (fun _ => Nat → List DFrame → List DFrame)
    (fun _ acc => acc)
    (fun _ ih x acc =>
      let x1 := Nat.sub x 1
      let inSel := Nat.beq (Nat.land (Nat.shiftRight sel x1) 1) 1
      let inAct := Nat.beq (Nat.land (Nat.shiftRight active (Nat.mul 8 x1)) 1) 1
      let acc' := match Bool.or inSel inAct with
                  | true => letList (baseW ++ [x]) (fun wx => ⟨0, wx⟩ :: acc)
                  | false => acc
      ih (Nat.succ x) acc')
    rem

/-- Fixed table and mask parameters used during one prime-gate replay. -/
structure GateCfg where
  /-- Whether the stream may discharge a tight residue case. -/
  allowTight : Bool
  /-- The number of moving runners. -/
  K          : Nat
  /-- The modulus of the prime gate. -/
  q          : Nat
  /-- The number of positive folded residues modulo the gate prime. -/
  nt         : Nat
  /-- The packed spread table indexed by time. -/
  spT        : Nat
  /-- The packed time coverage table indexed by residue class. -/
  covT       : Nat
  /-- The packed folded inverse table. -/
  invT       : Nat
  /-- The mask for a row of packed byte lanes. -/
  rowMask    : Nat
  /-- The mask used to sum alternating byte lanes separately. -/
  maskEven   : Nat
  /-- The mask containing every time index. -/
  fullTime   : Nat
  /-- The mask containing every byte-spaced residue lane. -/
  fullSpread : Nat
  /-- The mask containing every dyadic lift pattern. -/
  full2K     : Nat
  /-- The masks of dyadic patterns with an odd value in each coordinate. -/
  patO       : List Nat

/-- Verifies a dyadic witness record and updates the pending lifts. -/
def stepDyadicRecord
    (K q full2K : Nat) (patO : List Nat)
    (e : Nat) (w : List Nat) (dRest : List DFrame)
    (rec64 dCov : Nat) : Option (Nat × List DFrame) :=
  let hasMore := Nat.beq (Nat.land (Nat.shiftRight rec64 3) 1) 1
  let t1 := Nat.land (Nat.shiftRight rec64 4) 16383
  let t2 := Nat.land (Nat.shiftRight rec64 18) 16383
  let t3 := Nat.land (Nat.shiftRight rec64 32) 16383
  let t4 := Nat.land (Nat.shiftRight rec64 46) 16383
  let N := Nat.mul (Nat.shiftLeft 1 e) q
  let M2 := Nat.mul 2 N
  letNat (add4DWits K M2 N full2K w patO t1 t2 t3 t4 dCov) fun dCov' =>
  match hasMore with
  | true => some (dCov', ⟨e, w⟩ :: dRest)
  | false =>
    let freeM := freeEvenOdd1Mask K e w
    letNat (Nat.land full2K (Nat.xor full2K (Nat.lor dCov' freeM))) fun rem =>
    match Nat.beq rem 0 with
    | true => some (0, dRest)
    | false =>
      match Nat.ble e 12 with
      | true =>
        match pushRemChildren (Nat.succ e) N w 128 rem dRest with
        | none => none
        | some dStack' => some (0, dStack')
      | false => none

/-- Discharges a tight case by checking its scaling and selected classes. -/
def stepOp0 (cfg : GateCfg) (rec64 gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  let u := Nat.land (Nat.shiftRight rec64 3) 1023
  match Bool.and cfg.allowTight
          (Bool.and (Nat.beq gAcc 0)
            (Bool.and (Nat.beq wAcc 0)
              (Bool.and (Nat.beq F.slots 0)
                (Bool.and (Nat.beq F.uncov 0)
                  (Bool.and (Nat.ble 1 u) (Nat.ble u cfg.nt)))))) with
  | true =>
    match Bool.and (Nat.beq (bitsToClasses F.sel cfg.nt 1).length cfg.K)
            (Nat.beq (mapMaskByUnit cfg.q cfg.K u F.sel) (Nat.sub (Nat.shiftLeft 1 cfg.K) 1)) with
    | true => cont 0 0 0 [] restStack
    | false => fail
  | false => fail

/-- Discharges a frame using an uncovered time that no completion can cover. -/
def stepOp1 (cfg : GateCfg) (rec64 gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  let t := Nat.shiftRight rec64 3
  match Bool.and (Nat.beq gAcc 0)
          (Bool.and (Nat.beq wAcc 0)
            (Bool.and (Nat.ble 1 t)
              (Bool.and (Nat.ble t cfg.nt)
                (Nat.beq (Nat.land (Nat.shiftRight F.uncov (Nat.sub t 1)) 1) 1)))) with
  | true =>
    match Bool.or (Nat.beq F.slots 0) (Nat.beq (Nat.land (getSp cfg.spT cfg.nt cfg.rowMask t) F.active) 0) with
    | true => cont 0 0 0 [] restStack
    | false => fail
  | false => fail

/-- Adds weighted time constraints to the current search frame. -/
def stepOp4 (cfg : GateCfg) (rec64 gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  let p1 := Nat.land (Nat.shiftRight rec64 3) 8191
  let p2 := Nat.land (Nat.shiftRight rec64 16) 8191
  let p3 := Nat.land (Nat.shiftRight rec64 29) 8191
  let p4 := Nat.land (Nat.shiftRight rec64 42) 8191
  match add3Planes cfg.nt F.uncov cfg.spT cfg.rowMask p1 p2 p3 gAcc wAcc with
  | (false, _, _) => fail
  | (true, g3, w3) =>
    match addPlane cfg.nt F.uncov cfg.spT cfg.rowMask p4 g3 w3 with
    | (false, _, _) => fail
    | (true, g4, w4) =>
      letNat g4 fun vg4 => letNat w4 fun vw4 =>
      cont vg4 vw4 0 [] (F :: restStack)

/-- Discharges a frame with a Lagrangian upper bound on achievable coverage. -/
def stepOp2 (cfg : GateCfg) (rec64 gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  let tau := Nat.land (Nat.shiftRight rec64 3) 127
  let p1  := Nat.land (Nat.shiftRight rec64 10) 8191
  let p2  := Nat.land (Nat.shiftRight rec64 23) 8191
  let p3  := Nat.land (Nat.shiftRight rec64 36) 8191
  match add3Planes cfg.nt F.uncov cfg.spT cfg.rowMask p1 p2 p3 gAcc wAcc with
  | (false, _, _) => fail
  | (true, gTot, wTot) =>
    match Bool.and (Nat.ble 1 wTot) (Bool.and (Nat.ble wTot 63) (Nat.ble tau 64)) with
    | true =>
      let ex := lagrangianExcess gTot F.active cfg.maskEven tau
      match Nat.ble wTot (Nat.add (Nat.mul F.slots tau) ex) with
      | false => cont 0 0 0 [] restStack
      | true => fail
    | false => fail

/-- Eliminates classes whose gains are too small for a covering completion. -/
def stepOp5 (cfg : GateCfg) (rec64 gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  let tau1 := Nat.land (Nat.shiftRight rec64 3) 127
  let req  := Nat.land (Nat.shiftRight rec64 10) 127
  let p1   := Nat.land (Nat.shiftRight rec64 17) 8191
  let p2   := Nat.land (Nat.shiftRight rec64 30) 8191
  let p3   := Nat.land (Nat.shiftRight rec64 43) 8191
  match add3Planes cfg.nt F.uncov cfg.spT cfg.rowMask p1 p2 p3 gAcc wAcc with
  | (false, _, _) => fail
  | (true, gTot, wTot) =>
    match Bool.and (Nat.ble 1 F.slots)
            (Bool.and (Nat.ble 1 wTot)
              (Bool.and (Nat.ble wTot 63)
                (Bool.and (Nat.ble tau1 64)
                  (Bool.and (Nat.ble 1 req) (Nat.ble req 64))))) with
    | true =>
      let ex1 := lagrangianExcess gTot F.active cfg.maskEven tau1
      match Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.sub F.slots 1) tau1) ex1) req) wTot with
      | true =>
        let dReq := Nat.add (Nat.land gTot (Nat.mul 127 F.active)) (Nat.mul (Nat.sub 128 req) F.active)
        letNat (Nat.land (Nat.shiftRight dReq 7) F.active) fun act' =>
        cont 0 0 0 [] (⟨F.slots, act', F.uncov, F.sel, F.rootExcl, F.onSpine⟩ :: restStack)
      | false => fail
    | false => fail

/-- Branches on whether to select the specified active residue class. -/
def stepOp3 (cfg : GateCfg) (rec64 gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  let x := Nat.shiftRight rec64 3
  match Bool.and (Nat.beq gAcc 0)
          (Bool.and (Nat.beq wAcc 0)
            (Bool.and (Nat.ble 1 F.slots)
              (Bool.and (Nat.ble 2 x) (Nat.ble x cfg.nt)))) with
  | true =>
    let x1 := Nat.sub x 1
    let laneBit := Nat.shiftLeft 1 (Nat.mul 8 x1)
    match Nat.beq (Nat.land F.active laneBit) laneBit with
    | true =>
      let actBase := Nat.xor F.active laneBit
      let killInc := match Nat.beq F.rootExcl 0 with
                     | true => 0
                     | false => symKillSpread cfg.q cfg.nt x cfg.invT F.rootExcl
      let actInc := Nat.land actBase (Nat.xor cfg.fullSpread killInc)
      let uncInc := Nat.land F.uncov (Nat.xor cfg.fullTime (getCov cfg.covT cfg.nt cfg.fullTime x))
      let selInc := Nat.lor F.sel (Nat.shiftLeft 1 x1)
      let (actExc, rExclExc) :=
        match F.onSpine with
        | true =>
          let invX := getInv cfg.invT x
          let invBit := Nat.shiftLeft 1 (Nat.mul 8 (Nat.sub invX 1))
          (Nat.land actBase (Nat.xor cfg.fullSpread invBit), Nat.lor F.rootExcl (Nat.shiftLeft 1 x1))
        | false =>
          (actBase, F.rootExcl)
      letNat (Nat.sub F.slots 1) fun sInc =>
      letNat actInc fun vActInc =>
      letNat uncInc fun vUncInc =>
      letNat selInc fun vSelInc =>
      letNat actExc fun vActExc =>
      letNat rExclExc fun vRExclExc =>
      cont 0 0 0 []
        (⟨sInc, vActInc, vUncInc, vSelInc, F.rootExcl, false⟩ ::
         ⟨F.slots, vActExc, F.uncov, F.sel, vRExclExc, F.onSpine⟩ :: restStack)
    | false => fail
  | false => fail

/-- Starts verification of dyadic lifts of a complete residue tuple. -/
def stepOp6 (cfg : GateCfg) (rec64 gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  match Bool.and (Nat.beq gAcc 0)
          (Bool.and (Nat.beq wAcc 0)
            (Bool.and (Nat.beq F.slots 0) (Nat.beq F.uncov 0))) with
  | true =>
    letList (bitsToClasses F.sel cfg.nt 1) fun w =>
    match Nat.beq w.length cfg.K with
    | true =>
      match stepDyadicRecord cfg.K cfg.q cfg.full2K cfg.patO 0 w [] rec64 0 with
      | none => fail
      | some (dCov', dStack') => cont 0 0 dCov' dStack' restStack
    | false => fail
  | false => fail

/-- Starts dyadic checks for completions that need one more residue class. -/
def stepOp7 (cfg : GateCfg) (gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  match Bool.and (Nat.beq gAcc 0)
          (Bool.and (Nat.beq wAcc 0)
            (Bool.and (Nat.beq F.slots 1) (Nat.beq F.uncov 0))) with
  | true =>
    letList (bitsToClasses F.sel cfg.nt 1) fun baseW =>
    match Nat.beq baseW.length (Nat.sub cfg.K 1) with
    | true =>
      let dStack' := pushCandDFrames baseW F.sel F.active cfg.nt 1 []
      cont 0 0 0 dStack' restStack
    | false => fail
  | false => fail

/-- Dispatches a record in a residue search frame by its opcode. -/
def stepNormalDisp (cfg : GateCfg) (rec64 gAcc wAcc : Nat) (F : Frame) (restStack : List Frame)
    {α : Type} (cont : Nat → Nat → Nat → List DFrame → List Frame → α) (fail : α) : α :=
  let op := Nat.land rec64 7
  match Nat.ble op 3 with
  | true =>
    match Nat.ble op 1 with
    | true =>
      match Nat.beq op 0 with
      | true => stepOp0 cfg rec64 gAcc wAcc F restStack cont fail
      | false => stepOp1 cfg rec64 gAcc wAcc F restStack cont fail
    | false =>
      match Nat.beq op 2 with
      | true => stepOp2 cfg rec64 gAcc wAcc F restStack cont fail
      | false => stepOp3 cfg rec64 gAcc wAcc F restStack cont fail
  | false =>
    match Nat.ble op 5 with
    | true =>
      match Nat.beq op 4 with
      | true => stepOp4 cfg rec64 gAcc wAcc F restStack cont fail
      | false => stepOp5 cfg rec64 gAcc wAcc F restStack cont fail
    | false =>
      match Nat.beq op 6 with
      | true => stepOp6 cfg rec64 gAcc wAcc F restStack cont fail
      | false => stepOp7 cfg gAcc wAcc F restStack cont fail

/-! The continuation lets the kernel check a replay in smaller parts. -/

/-- Consumes a record using separate continuations for stopping and advancing. -/
def stepStreamWith {α : Type} (cfg : GateCfg) (outStack : List Frame)
    (done : Bool → α)
    (next : Nat → Nat → List Nat → Nat → Nat → Nat → List DFrame → List Frame → α)
    (buf rem : Nat) (chunks : List Nat) (gAcc wAcc dCov : Nat)
    (dStack : List DFrame) (stack : List Frame) : α :=
  match dStack with
  | ⟨e, w⟩ :: dRest =>
    match Nat.beq rem 0 with
    | true =>
      match chunks with
      | [] => done false
      | c :: cs => next c 8 cs gAcc wAcc dCov (⟨e, w⟩ :: dRest) stack
    | false =>
      let rec64 := Nat.land buf 0xFFFFFFFFFFFFFFFF
      letNat (Nat.shiftRight buf 64) fun buf' =>
      match Nat.beq (Nat.land rec64 7) 6 with
      | true =>
        match stepDyadicRecord cfg.K cfg.q cfg.full2K cfg.patO e w dRest rec64 dCov with
        | none => done false
        | some (dCov', dStack') => next buf' (Nat.sub rem 1) chunks gAcc wAcc dCov' dStack' stack
      | false => done false
  | [] =>
    match stack with
    | [] =>
      done (Bool.and (stackEq [] outStack)
        (Bool.and (Nat.beq buf 0)
          (Bool.and chunks.isEmpty
            (Bool.and (Nat.beq gAcc 0) (Bool.and (Nat.beq wAcc 0) (Nat.beq dCov 0))))))
    | F :: restStack =>
      match Nat.beq rem 0 with
      | true =>
        match chunks with
        | [] =>
          done (Bool.and (stackEq (F :: restStack) outStack)
            (Bool.and (Nat.beq buf 0)
              (Bool.and (Nat.beq gAcc 0) (Bool.and (Nat.beq wAcc 0) (Nat.beq dCov 0)))))
        | c :: cs => next c 8 cs gAcc wAcc 0 [] (F :: restStack)
      | false =>
        let rec64 := Nat.land buf 0xFFFFFFFFFFFFFFFF
        letNat (Nat.shiftRight buf 64) fun buf' =>
        stepNormalDisp cfg rec64 gAcc wAcc F restStack (next buf' (Nat.sub rem 1) chunks) (done false)

/-- Consumes one certificate record in a Boolean checker. -/
def stepStream (cfg : GateCfg) (outStack : List Frame)
    (next : Nat → Nat → List Nat → Nat → Nat → Nat → List DFrame → List Frame → Bool)
    (buf rem : Nat) (chunks : List Nat) (gAcc wAcc dCov : Nat)
    (dStack : List DFrame) (stack : List Frame) : Bool :=
  stepStreamWith cfg outStack id next buf rem chunks gAcc wAcc dCov dStack stack

/-- Replays a certificate stream under a fixed configuration and record budget. -/
def runStreamCfg (cfg : GateCfg) (outStack : List Frame) (fuel : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat → List DFrame → List Frame → Bool :=
  @Nat.rec (fun _ => Nat → Nat → List Nat → Nat → Nat → Nat → List DFrame → List Frame → Bool)
    (fun _ _ _ _ _ _ _ _ => false)
    (fun _ next => stepStream cfg outStack next)
    fuel

/-- Runs the certificate stream checker from the given frame and accumulator state. -/
def runStream
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) (outStack : List Frame)
    (fuel : Nat) (buf rem : Nat) (chunks : List Nat) (gAcc wAcc dCov : Nat)
    (dStack : List DFrame) (stack : List Frame) : Bool :=
  runStreamCfg ⟨allowTight, K, q, nt, spT, covT, invT, rowMask, maskEven, fullTime, fullSpread, full2K, patO⟩
    outStack fuel buf rem chunks gAcc wAcc dCov dStack stack

/-- Builds a full spread mask with the low bit of each byte set. -/
def mkSpread : Nat → Nat → Nat
  | 0, acc => acc
  | j' + 1, acc => mkSpread j' (acc ||| (1 <<< (8 * j')))

/-- Builds a mask selecting the even-indexed bytes. -/
def mkEven : Nat → Nat → Nat
  | 0, acc => acc
  | m' + 1, acc => mkEven m' (acc ||| (255 <<< (16 * m')))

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
    let root : Frame := ⟨Nat.sub K 1, initAct, initUncov, 1, 0, true⟩
    letList patO fun vPatO =>
    runStream true K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K vPatO []
      (Nat.add (Nat.add nRecords chunks.length) 16) 0 0 chunks 0 0 0 [] [root]
  else false

/-- Checks a certificate segment against its prescribed input and output stacks. -/
def verifySegment
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) (inStack outStack : List Frame)
    (nRecords : Nat) (chunks : List Nat) : Bool :=
  match checkStackWF nt covT fullTime fullSpread inStack with
  | true =>
    letList patO fun vPatO =>
    runStream allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K vPatO outStack
      (Nat.add (Nat.add nRecords chunks.length) 16) 0 0 chunks 0 0 0 [] inStack
  | false => false

/-- Composes segments whose output and input search stacks agree. -/
inductive ChainSegments
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K : Nat)
    (patO : List Nat) : List Frame → Prop where
  | done : ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO []
  | step {inStack outStack : List Frame} {nRecs : Nat} {chunks : List Nat} :
      verifySegment allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
        patO inStack outStack nRecs chunks = true →
      ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO outStack →
      ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO inStack

/-- Validates a prime gate by checking its header and a chain of segments. -/
def SegmentedPrimeGate
    (allowTight : Bool)
    (K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K initUncov initAct : Nat)
    (patO : List Nat) : Prop :=
  verifyGateHeader K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K
    initUncov initAct patO = true ∧
  ChainSegments allowTight K q nt spT covT invT rowMask maskEven fullTime fullSpread full2K patO
    [⟨K - 1, initAct, initUncov, 1, 0, true⟩]

end LaneFarkasVM

end LonelyRunner
