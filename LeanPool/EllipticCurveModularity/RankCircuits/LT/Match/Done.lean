/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Count
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Cubic
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Dome
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Arch.Symphony
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Done
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Local.Done
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Pad.Law
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Proven
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Geo.Comparison
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Kernel.Done
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Whit.Sent

/-! Supply descent by cyclic trace comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

theorem bundle {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {t : Flight F E} {S a} (h : t.Summit S a) :
    Bundle t S a :=
  bundle_of (Ade.dome E (by norm_num : (0:ℝ)<1)) h (fun _ => Setup.count)

instance descent : Descent where
  descend h := (bundle h).descend
  cubic h hd := (bundle h).cubic h hd

end OAI.NumberTheory.RankCircuits.LT.Match
