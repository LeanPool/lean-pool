/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Probes -/

@[expose] public section

namespace Sun273568.Panels
open Sun273568.Field

/-- Packed numerical data `sqs` for the probes case. -/
def sqs (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sqs p k ||| (1 <<< ((k + 1) ^ 2 % p))

/-- Packed numerical data `hintDir` for the probes case. -/
def hintDir (t k : Nat) : Vec :=
  let a := t >>> (24 * k)
  (↑(a % 256),↑(a / 256 % 256),↑(a / 65536 % 256))

/-- Packed numerical data `hintHit` for the probes case. -/
def hintHit (p t : Nat) (v : Vec) (k : Nat) : Bool :=
  decide (k < p + 1) && (dot (hintDir t k) v % (p:Int) == 0)

/-- Packed numerical data `probeOK` for the probes case. -/
def probeOK (p t : Nat) (v : Vec) (h : Nat) : Bool :=
  let i := h % 256
  let j := h / 256 % 256
  !(sqs p (p - 1)).testBit ((-dot v v % (p:Int)).toNat) ||
    (i != j && hintHit p t v i && hintHit p t v j)

/-- Packed numerical data `checkRow` for the probes case. -/
def checkRow (p t x y hints : Nat) : Bool :=
  (List.range p).all (fun z =>
    probeOK p t (x,y,z) (hints >>> (16 * z)))

/-- Packed numerical data `checkRows` for the probes case. -/
def checkRows (p t : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i,h)::L => checkRow p t 1 i h && checkRows p t L

/-- Packed numerical data `checkSupply` for the probes case. -/
def checkSupply (p : Nat) (D : List Vec) (t top : Nat) (L : List (Nat × Nat)) : Bool :=
  (List.range (p + 1)).map (hintDir t) == D &&
    L.map Prod.fst == List.range p &&
    probeOK p t (0,0,1) (top >>> (16 * p)) &&
    checkRow p t 0 1 top && checkRows p t L

end Sun273568.Panels
