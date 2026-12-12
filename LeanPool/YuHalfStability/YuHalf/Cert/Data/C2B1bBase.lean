/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

/-- Parameters for correlation band B1b in Check 2. -/
def bandC2B1b : BandSpec :=
  { name := "B1b"
    dLo  := ⟨6, 10000⟩
    dHi  := ⟨12, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8255, 10000⟩
    lam  := ⟨845, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B1b. -/
abbrev region2B1bLeaf := checkReg2Leaf bandC2B1b.al.toB bandC2B1b.mu.toB bandC2B1b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B1b.al.toB (B.sub B.one bandC2B1b.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B1b. -/
abbrev region3AB1bLeaf := checkReg3aQuadLeaf bandC2B1b.al.toB bandC2B1b.mu.toB bandC2B1b.lam.toB
/-- Check 2 leaf evaluator for region 3b of band B1b. -/
abbrev region3BB1bLeaf := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2B1b.al.toB bandC2B1b.mu.toB p0a p0b va vb bandC2B1b.dLo.toB.lowerBall bandC2B1b.dHi.toB.upperBall tag
/-- Check 2 leaf evaluator for region 3c of band B1b. -/
abbrev region3CB1bLeaf := checkReg3cLeaf bandC2B1b.al.toB bandC2B1b.mu.toB bandC2B1b.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B1b. -/
abbrev region4AB1bLeaf := checkReg4aLeaf bandC2B1b.al.toB bandC2B1b.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B1b. -/
abbrev region4BB1bLeaf := checkReg4bLeaf bandC2B1b.al.toB bandC2B1b.mu.toB bandC2B1b.lam.toB

end YuHalf.Cert.Data
