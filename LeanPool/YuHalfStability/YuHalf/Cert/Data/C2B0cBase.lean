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

def bandC2_B0c : BandSpec :=
  { name := "B0c"
    dLo  := ⟨5, 100000⟩
    dHi  := ⟨15, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8118, 10000⟩
    lam  := ⟨825, 1000⟩ }

abbrev fn2_B0c := checkReg2Leaf bandC2_B0c.al.toB bandC2_B0c.mu.toB bandC2_B0c.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B0c.al.toB (B.sub B.one bandC2_B0c.al.toB)))))
abbrev fn3a_B0c := checkReg3aQuadLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB bandC2_B0c.lam.toB
abbrev fn3b_B0c := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB p0a p0b va vb bandC2_B0c.dLo.toB.lowerBall bandC2_B0c.dHi.toB.upperBall tag
abbrev fn3c_B0c := checkReg3cLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB bandC2_B0c.lam.toB
abbrev fn4a_B0c := checkReg4aLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB
abbrev fn4b_B0c := checkReg4bLeaf bandC2_B0c.al.toB bandC2_B0c.mu.toB bandC2_B0c.lam.toB

end YuHalf.Cert.Data
