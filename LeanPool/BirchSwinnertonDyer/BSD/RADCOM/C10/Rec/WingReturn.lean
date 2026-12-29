/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Pressure

/-! # Return interface for wing lift -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- A template over an extension of a shifted stage may be brought back to an
extension of the original stage, preserving ranks with control of distance to
any template from that stage. -/
class Kit.WingReturn (s : Kit) : Prop where
  reset {Ω : Samples} {D C : Type} [Finite D] {a : D → C}
    (S : Stage s Ω a) {z : ℝ} (hz : 0 < z)
    {H : Stage s Ω a} (e : (S.shift z hz.le).Ext H) (U : H.Tpl) :
    ∃ (T : Stage s Ω a) (f : S.Ext T) (U' : T.Tpl),
      (∀ Z : HMat D, 0 ≤ Z → T.ρ Z U' = H.ρ Z U) ∧
      ∀ V : S.Tpl, T.dist 0 U' (f.lift V) ≤
        H.dist 0 U (e.lift V) + S.ρ 0 V - S.ρ (z • 1) V

end OAI.NumberTheory.BSD.RADCOM.C10
