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

def bandC2_B2b : BandSpec :=
  { name := "B2b"
    dLo  := ⟨22, 10000⟩
    dHi  := ⟨35, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8427, 10000⟩
    lam  := ⟨875, 1000⟩ }

abbrev fn2_B2b := checkReg2Leaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B2b.al.toB (B.sub B.one bandC2_B2b.al.toB)))))
abbrev fn3a_B2b := checkReg3aQuadLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
abbrev fn3b_B2b := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB p0a p0b va vb bandC2_B2b.dLo.toB.lowerBall bandC2_B2b.dHi.toB.upperBall tag
abbrev fn3c_B2b := checkReg3cLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB
abbrev fn4a_B2b := checkReg4aLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB
abbrev fn4b_B2b := checkReg4bLeaf bandC2_B2b.al.toB bandC2_B2b.mu.toB bandC2_B2b.lam.toB

end YuHalf.Cert.Data
