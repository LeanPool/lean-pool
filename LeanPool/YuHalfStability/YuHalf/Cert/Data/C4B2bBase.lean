/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Eval
public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Fast

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

/-- Parameters for correlation band B2b in Check 4. -/
def bandC4B2b : BandSpec :=
  { name := "B2b"
    dLo  := ⟨22, 10000⟩
    dHi  := ⟨35, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8427, 10000⟩
    lam  := ⟨875, 1000⟩ }

/-- Check 4 leaf evaluator for band B2b, segment 0, strip 0. -/
abbrev check4B2bSegment0Strip0 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 0, strip 1. -/
abbrev check4B2bSegment0Strip1 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 0, strip 2. -/
abbrev check4B2bSegment0Strip2 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 0, strip 3. -/
abbrev check4B2bSegment0Strip3 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 0, strip 4. -/
abbrev check4B2bSegment0Strip4 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 1, strip 0. -/
abbrev check4B2bSegment1Strip0 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 1, strip 1. -/
abbrev check4B2bSegment1Strip1 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 1, strip 2. -/
abbrev check4B2bSegment1Strip2 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 1, strip 3. -/
abbrev check4B2bSegment1Strip3 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 2, strip 0. -/
abbrev check4B2bSegment2Strip0 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B2b, segment 2, strip 1. -/
abbrev check4B2bSegment2Strip1 := checkC4Leaf (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
  bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall

-- Pre-forced Fn4Params
theorem p_fn4_B2b_s0_0 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207668492254918084775220822575, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s0_1 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207670568407480725086407132254, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s0_2 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207674511745379584217461493267, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s0_3 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207681604158333509228482223455, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s0_4 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207694047443497175299308904229, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s1_0 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207715042797338226648965082756, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s1_1 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207748089807383374865770890855, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s1_2 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207773302715627258526389053495, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s1_3 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207792634130279190198097101917, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s2_0 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.zero) (B.ofRat 3 8)
      (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩, ⟨6277101735386680763835789423207807031405258079558173666285, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B2b_s2_1 :
    mkFn4Params (sArb bandC4B2b.dLo.toB) (sArb bandC4B2b.dHi.toB)
      bandC4B2b.al.toB bandC4B2b.mu.toB bandC4B2b.lam.toB (B.zero) (B.ofRat 3 8)
      (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423285418502945532702996126347186, 4, true⟩, ⟨6277101735386680763835789423210366513763207087776190580226, 12, true⟩, ⟨6277101735386680763835789423211050664978643844659667086896, 10, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423346315700502318035252736425985, 1, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩, ⟨6277101735386680763835789423207817029079510478816132501911, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel

end YuHalf.Cert.Data
