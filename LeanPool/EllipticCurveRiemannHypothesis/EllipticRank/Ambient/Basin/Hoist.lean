/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Raw

/-! # Hoisting printings to plates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Plates
variable (z : Plates true) (h : Printing z.toSheets)

/-- The printing on `z.toSheets` obtained from `h` by supplying the fields `vx`, `vy`, `vy₂`, `ev`,
`br`, `res`, `rad` and their legality proofs from `z`. -/
abbrev stitch : Printing z.toSheets :=
  { h with
    vx := z.vx
    vy := z.vy
    vy₂ := z.vy₂
    ev := z.ev
    br := z.br
    res := z.res
    rad := z.rad
    legal_vx := z.legal_vx
    legal_vy := z.legal_vy
    legal_vy₂ := z.legal_vy₂
    legal_ev := z.legal_ev
    legal_br := z.legal_br
    legal_res := z.legal_res
    legal_rad := z.legal_rad }

/-- The plates `⟨z.toSheets, z.stitch h⟩` formed from the sheets of `z` and the stitched printing.
-/
abbrev hoist : Plates true := ⟨z.toSheets, z.stitch h⟩

theorem hoist_sections [s : SectionPage z] : SectionPage (z.hoist h) := by
  cases s
  constructor <;> assumption

theorem hoist_cold [s : ColdPage z] : ColdPage (z.hoist h) := by
  cases s
  constructor <;> assumption

theorem hoist_plus [s : PlusPage z] : PlusPage (z.hoist h) := by
  cases s
  constructor <;> assumption

end Plates
end OAI.NumberTheory.RankCircuits.Square
