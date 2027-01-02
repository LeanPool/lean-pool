/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Mask.Land
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Mask.Pool
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Huge.Cell
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Initial items in a house -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

open scoped Classical in
theorem initial (h : t.House) (A : t.Item) : A.Initial := by
  apply pool h.estate.traffic
  intro p
  let T : Huge.Target t.toDial (site p) := Huge.targetCell _ (t.goodNode _ _)
  let F : Flight t := ⟨_, site p, ⟨_,_,T.eq⟩, t.site_lower _ _, T.good⟩
  exact F.land h A

end Mask
end OAI.NumberTheory.EllipticRank.ANG
