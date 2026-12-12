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

def bandC2_B0d : BandSpec :=
  { name := "B0d"
    dLo  := ⟨15, 100000⟩
    dHi  := ⟨3, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8159, 10000⟩
    lam  := ⟨830, 1000⟩ }

abbrev fn2_B0d := checkReg2Leaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0d.al.toB (B.sub B.one bandC2_B0d.al.toB)))))
abbrev fn3a_B0d := checkReg3aQuadLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
abbrev fn3b_B0d := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB p0a p0b va vb bandC2_B0d.dLo.toB.lowerBall bandC2_B0d.dHi.toB.upperBall tag
abbrev fn3c_B0d := checkReg3cLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB
abbrev fn4a_B0d := checkReg4aLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB
abbrev fn4b_B0d := checkReg4bLeaf bandC2_B0d.al.toB bandC2_B0d.mu.toB bandC2_B0d.lam.toB

end YuHalf.Cert.Data
