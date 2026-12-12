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

def bandC2_B9 : BandSpec :=
  { name := "B9"
    dLo  := ⟨320, 10000⟩
    dHi  := ⟨370, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9432, 10000⟩
    lam  := ⟨990, 1000⟩ }

abbrev fn2_B9 := checkReg2Leaf bandC2_B9.al.toB bandC2_B9.mu.toB bandC2_B9.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2_B9.al.toB (B.sub B.one bandC2_B9.al.toB)))))
abbrev fn3a_B9 := checkReg3aSmoothLeaf bandC2_B9.al.toB bandC2_B9.mu.toB bandC2_B9.lam.toB
abbrev fn3c_B9 := checkReg3cLeaf bandC2_B9.al.toB bandC2_B9.mu.toB bandC2_B9.lam.toB
abbrev fn4a_B9 := checkReg4aLeaf bandC2_B9.al.toB bandC2_B9.mu.toB
abbrev fn4b_B9 := checkReg4bLeaf bandC2_B9.al.toB bandC2_B9.mu.toB bandC2_B9.lam.toB

end YuHalf.Cert.Data
