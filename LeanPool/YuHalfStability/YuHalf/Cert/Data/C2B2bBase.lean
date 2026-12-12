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

/-- Parameters for correlation band B2b in Check 2. -/
def bandC2B2b : BandSpec :=
  { name := "B2b"
    dLo  := ⟨22, 10000⟩
    dHi  := ⟨35, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8427, 10000⟩
    lam  := ⟨875, 1000⟩ }

/-- Check 2 leaf evaluator for region 2 of band B2b. -/
abbrev region2B2bLeaf := checkReg2Leaf bandC2B2b.al.toB bandC2B2b.mu.toB bandC2B2b.lam.toB
  (B.add B.one (B.mul B.two (B.sqrt (B.mul bandC2B2b.al.toB (B.sub B.one bandC2B2b.al.toB)))))
/-- Check 2 leaf evaluator for region 3a of band B2b. -/
abbrev region3AB2bLeaf := checkReg3aQuadLeaf bandC2B2b.al.toB bandC2B2b.mu.toB bandC2B2b.lam.toB
/-- Check 2 leaf evaluator for region 3b of band B2b. -/
abbrev region3BB2bLeaf := fun p0a p0b va vb (_ _ : B) tag =>
  checkReg3bQuadLeaf bandC2B2b.al.toB bandC2B2b.mu.toB p0a p0b va vb bandC2B2b.dLo.toB.lowerBall bandC2B2b.dHi.toB.upperBall tag
/-- Check 2 leaf evaluator for region 3c of band B2b. -/
abbrev region3CB2bLeaf := checkReg3cLeaf bandC2B2b.al.toB bandC2B2b.mu.toB bandC2B2b.lam.toB
/-- Check 2 leaf evaluator for region 4a of band B2b. -/
abbrev region4AB2bLeaf := checkReg4aLeaf bandC2B2b.al.toB bandC2B2b.mu.toB
/-- Check 2 leaf evaluator for region 4b of band B2b. -/
abbrev region4BB2bLeaf := checkReg4bLeaf bandC2B2b.al.toB bandC2B2b.mu.toB bandC2B2b.lam.toB

end YuHalf.Cert.Data
