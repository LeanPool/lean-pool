/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_B0b : BandSpec :=
  { name := "B0b"
    dLo  := ⟨1, 100000⟩
    dHi  := ⟨5, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8086, 10000⟩
    lam  := ⟨820, 1000⟩ }

abbrev fn2_B0b := checkReg2Leaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0b.al.toB (B.sub B.one bandC2_B0b.al.toB)))))
abbrev fn3a_B0b := checkReg3aQuadLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
abbrev fn3b_B0b := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB p0a p0b va vb bandC2_B0b.dLo.toB.lowerBall bandC2_B0b.dHi.toB.upperBall tag
abbrev fn3c_B0b := checkReg3cLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB
abbrev fn4a_B0b := checkReg4aLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB
abbrev fn4b_B0b := checkReg4bLeaf bandC2_B0b.al.toB bandC2_B0b.mu.toB bandC2_B0b.lam.toB

end YuHalf.Cert.Data
