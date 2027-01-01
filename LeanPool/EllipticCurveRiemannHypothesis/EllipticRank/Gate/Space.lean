/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Theater
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Studio

/-! # Studio space of a stage -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory
open ANG Housing

namespace Theater
variable (t : Theater)

/-- The studio over `t`'s scene and kit with prescribed positive constants `D` and `Z`. -/
abbrev spaceAt {D Z : ℝ} (h : 0 < D) (k : 0 < Z) : Studio (Axis t.d) where
  K := t.K
  S := t.scene
  C := t.C
  kit := t.kit
  a := t.frame
  D := D
  D_pos := h
  Z := Z
  Z_pos := k

variable (r : Shard)

/-- The studio space of `r` with `D = t.n` and `Z = t.Z r`. -/
abbrev space := t.spaceAt t.n_pos (t.Z_pos r)
/-- The sample space of the studio space of `r`. -/
abbrev Ω := (t.space r).Ω
/-- LEX pressure lab at stage normalization. -/
abbrev lab := (t.space r).lex

theorem DZ : (t.space r).D / (t.space r).Z = (t.E r)⁻¹ := by
  change (t.n : ℝ) / (t.E r * t.n) = _
  field_simp [t.n_pos.ne']

end Theater
end OAI.NumberTheory.EllipticRank.Gate
