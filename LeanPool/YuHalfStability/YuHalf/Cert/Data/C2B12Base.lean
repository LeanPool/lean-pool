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

def bandC2_B12 : BandSpec :=
  { name := "B12"
    dLo  := ⟨460, 10000⟩
    dHi  := ⟨485, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9682, 10000⟩
    lam  := ⟨985, 1000⟩ }

abbrev fn2_B12 := checkReg2Leaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B12.al.toB (B.sub B.one bandC2_B12.al.toB)))))
abbrev fn3a_B12 := checkReg3aSmoothLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
abbrev fn3c_B12 := checkReg3cLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB
abbrev fn4a_B12 := checkReg4aLeaf bandC2_B12.al.toB bandC2_B12.mu.toB
abbrev fn4b_B12 := checkReg4bLeaf bandC2_B12.al.toB bandC2_B12.mu.toB bandC2_B12.lam.toB

end YuHalf.Cert.Data
