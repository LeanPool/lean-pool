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

def bandC2_B2a : BandSpec :=
  { name := "B2a"
    dLo  := ⟨12, 10000⟩
    dHi  := ⟨22, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8334, 10000⟩
    lam  := ⟨860, 1000⟩ }

abbrev fn2_B2a := checkReg2Leaf bandC2_B2a.al.toB bandC2_B2a.mu.toB bandC2_B2a.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B2a.al.toB (B.sub B.one bandC2_B2a.al.toB)))))
abbrev fn3a_B2a := checkReg3aQuadLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB bandC2_B2a.lam.toB
abbrev fn3b_B2a := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB p0a p0b va vb bandC2_B2a.dLo.toB.lowerBall bandC2_B2a.dHi.toB.upperBall tag
abbrev fn3c_B2a := checkReg3cLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB bandC2_B2a.lam.toB
abbrev fn4a_B2a := checkReg4aLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB
abbrev fn4b_B2a := checkReg4bLeaf bandC2_B2a.al.toB bandC2_B2a.mu.toB bandC2_B2a.lam.toB

end YuHalf.Cert.Data
