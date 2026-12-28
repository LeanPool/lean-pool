/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Checker

/-! # Executable tight-orbit certificate checks -/

@[expose] public section

namespace LonelyRunner.Tight89

/-- Encodes a tuple with base-`d` digits, starting at the least significant digit. -/
def encodeTuple (d : Nat) : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, u => encodeTuple d (fun i : Fin m => u i.castSucc) + d ^ m * u (Fin.last m)

/-- Encodes the first `m` list digits, with zero as the default coordinate. -/
def encodeListVec (d m : Nat) (l : List Nat) : Nat :=
  encodeTuple d (fun i : Fin m => l.getD i.val 0)

/-- Marks the block of `L` bits with index `v`. -/
def blockMask (L v : Nat) : Nat :=
  ((1 <<< L) - 1) <<< (v * L)

/-- Repeats a bit mask at stride `L` to encode coordinate blocks. -/
def repMask : (k L mask : Nat) → Nat
  | 0, _, _ => 0
  | k + 1, L, mask => mask ||| (repMask k L mask <<< L)

/-- Builds the mask of encoded tuples with a specified coordinate digit. -/
def fastPat (d : Nat) : (m a v : Nat) → Nat
  | 0, _, _ => 0
  | m + 1, a, v =>
    if a < m then repMask d (d ^ m) (fastPat d m a v)
    else if a == m then blockMask (d ^ m) v
    else 0

/-- Tabulates the tuple masks for each coordinate and digit. -/
def mkPatTable (d m : Nat) : List (List Nat) :=
  (List.range m).map fun a => (List.range d).map fun v => fastPat d m a v

/-- Marks the lifts whose specified coordinate is separated at time `T`. -/
def coordGoodMask (K G q d coord off step T : Nat) (patRow : List Nat) : Nat :=
  (List.range d).foldl (fun acc v =>
    if Sieve567.isBad K G ((coord + 1) + q * (off + step * v)) T then acc
    else acc ||| patRow.getD v 0) 0

/-- Marks the lifts whose coordinates are all separated at time `T`. -/
def killMaskG (K G q d m full coordStart step T : Nat) (offset : List Nat) (pats : List (List Nat)) : Nat :=
  (List.range m).foldl (fun acc a =>
    acc &&& coordGoodMask K G q d (coordStart + a) (offset.getD a 0) step T (pats.getD a [])) full

/-- Checks the mod-three lift certificate for eight moving runners. -/
def checkTight8Prime (q : Nat) (div3Vec : List Nat) (ts3 : List Nat)
    (lifts : List (List Nat × List Nat)) : Bool :=
  let full := (1 <<< 6561) - 1
  let pats := mkPatTable 3 8
  let div3Ok := (div3Vec.length == 8) &&
    (List.range 8).all (fun a =>
      let v := div3Vec.getD a 0
      (v < 3) && (((a + 1) + q * v) % 3 == 0))
  let cov3 := ts3.foldl (fun acc T =>
    acc ||| killMaskG 8 (3 * q) q 3 8 full 0 1 T [0, 0, 0, 0, 0, 0, 0, 0] pats) 0
  let liftMask := lifts.foldl (fun acc (m3, _) => acc ||| (1 <<< encodeListVec 3 8 m3))
    (1 <<< encodeListVec 3 8 div3Vec)
  let stage1Ok := ((cov3 ||| liftMask) &&& full) == full
  let stage2Ok := lifts.all fun (m3, ts9) =>
    (m3.length == 8) && (m3.all (· < 3)) &&
    (((ts9.foldl (fun acc T =>
      acc ||| killMaskG 8 (9 * q) q 3 8 full 0 3 T m3 pats) 0) &&& full) == full)
  div3Ok && stage1Ok && stage2Ok

/-- Marks separated prefixes for the first three coordinates modulo five. -/
def prefix125Mask (q T : Nat) : Nat :=
  let G5 := 5 * q
  (List.range 125).foldl (fun acc p =>
    let u0 := p % 5
    let u1 := (p / 5) % 5
    let u2 := p / 25
    if !Sieve567.isBad 9 G5 (1 + q * u0) T &&
       !Sieve567.isBad 9 G5 (2 + q * u1) T &&
       !Sieve567.isBad 9 G5 (3 + q * u2) T then
      acc ||| (1 <<< p)
    else acc) 0

/-- Checks the joining witnesses for surviving mod-two and mod-five lifts. -/
def checkCRTList (q : Nat) : List (List Nat × List Nat) → List Nat → Bool
  | [], [] => true
  | (m2, m5) :: rest, T10 :: ts =>
    let m10 : List Nat := (List.range 9).map fun a => (5 * m2.getD a 0 + 6 * m5.getD a 0) % 10
    let ok :=
      if T10 == 0 then
        let nd2 := ((List.range 9).filter fun a => ((a + 1) + q * m10.getD a 0) % 2 != 0).length
        let nd5 := ((List.range 9).filter fun a => ((a + 1) + q * m10.getD a 0) % 5 != 0).length
        decide (nd2 ≤ 1) || decide (nd5 ≤ 1)
      else
        (List.range 9).all fun a => !Sieve567.isBad 9 (10 * q) ((a + 1) + q * m10.getD a 0) T10
    ok && checkCRTList q rest ts
  | _, _ => false

/-- Checks the mod-two, mod-five, and joining certificates for nine speeds. -/
def checkTight9Prime (q : Nat) (ts2 : List Nat) (surv2 : List (List Nat))
    (ts5 : List Nat) (surv5 : List (List Nat)) (crtWits : List Nat) : Bool :=
  let full2 := (1 <<< 512) - 1
  let pats2 := mkPatTable 2 9
  let cov2 := ts2.foldl (fun acc T =>
    acc ||| killMaskG 9 (2 * q) q 2 9 full2 0 1 T [0, 0, 0, 0, 0, 0, 0, 0, 0] pats2) 0
  let s2Mask := surv2.foldl (fun acc m2 => acc ||| (1 <<< encodeListVec 2 9 m2)) 0
  let ok2 := (((cov2 ||| s2Mask) &&& full2) == full2) &&
    surv2.all (fun m2 => (m2.length == 9) && m2.all (· < 2))
  let full6 := (1 <<< 15625) - 1
  let pats6 := mkPatTable 5 6
  let tPairs : List (Nat × Nat) := ts5.map fun T =>
    (prefix125Mask q T, killMaskG 9 (5 * q) q 5 6 full6 3 1 T [0, 0, 0, 0, 0, 0] pats6)
  let ok5 := surv5.all (fun m5 => (m5.length == 9) && m5.all (· < 5)) &&
    (List.range 125).all fun p =>
      let covP := tPairs.foldl (fun acc (m125, km6) =>
        if Nat.testBit m125 p then acc ||| km6 else acc) 0
      let s5P := surv5.foldl (fun acc m5 =>
        if m5.getD 0 0 + 5 * m5.getD 1 0 + 25 * m5.getD 2 0 == p then
          acc ||| (1 <<< encodeTuple 5 (fun i : Fin 6 => m5.getD (i.val + 3) 0))
        else acc) 0
      ((covP ||| s5P) &&& full6) == full6
  let pairs := surv2.flatMap fun m2 => surv5.map fun m5 => (m2, m5)
  ok2 && ok5 && checkCRTList q pairs crtWits

end LonelyRunner.Tight89
