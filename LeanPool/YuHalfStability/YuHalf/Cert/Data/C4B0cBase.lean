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

/-- Parameters for correlation band B0c in Check 4. -/
def bandC4B0c : BandSpec :=
  { name := "B0c"
    dLo  := ⟨5, 100000⟩
    dHi  := ⟨15, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8118, 10000⟩
    lam  := ⟨825, 1000⟩ }

/-- Check 4 leaf evaluator for band B0c, segment 0, strip 0. -/
abbrev check4B0cSegment0Strip0 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 0, strip 1. -/
abbrev check4B0cSegment0Strip1 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 0, strip 2. -/
abbrev check4B0cSegment0Strip2 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 0, strip 3. -/
abbrev check4B0cSegment0Strip3 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 0, strip 4. -/
abbrev check4B0cSegment0Strip4 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 1, strip 0. -/
abbrev check4B0cSegment1Strip0 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 1, strip 1. -/
abbrev check4B0cSegment1Strip1 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 1, strip 2. -/
abbrev check4B0cSegment1Strip2 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 1, strip 3. -/
abbrev check4B0cSegment1Strip3 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 2, strip 0. -/
abbrev check4B0cSegment2Strip0 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall

/-- Check 4 leaf evaluator for band B0c, segment 2, strip 1. -/
abbrev check4B0cSegment2Strip1 := checkC4Leaf (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
  bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall

-- Pre-forced Fn4Params
theorem p_fn4_B0c_s0_0 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207668492254918084775220822575, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s0_1 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207670568407480725086407132254, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s0_2 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207674511745379584217461493267, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s0_3 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207681604158333509228482223455, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s0_4 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207694047443497175299308904229, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s1_0 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207715042797338226648965082756, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s1_1 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207748089807383374865770890855, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s1_2 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207773302715627258526389053495, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s1_3 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207792634130279190198097101917, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s2_0 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.zero) (B.ofRat 3 8)
      (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩, ⟨6277101735386680763835789423207807031405258079558173666285, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0c_s2_1 :
    mkFn4Params (sArb bandC4B0c.dLo.toB) (sArb bandC4B0c.dHi.toB)
      bandC4B0c.al.toB bandC4B0c.mu.toB bandC4B0c.lam.toB (B.zero) (B.ofRat 3 8)
      (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286258197527772274568921291424, 5, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423208383976014600054041501982801, 33, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423338392884250891601493382030951, 3, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩, ⟨6277101735386680763835789423207817029079510478816132501911, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel

end YuHalf.Cert.Data
