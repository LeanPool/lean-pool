/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Degree.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Service.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Degree.BasicProof

/-! # Consequences of `SectionBasic` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Linear KB] [C.Length] {V : C.Ob}
  {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  (g : Grid V I Λ) (A : Atlas I Λ)

variable [C.Complete] [C.Ab]

theorem Grid.dFacts : g.DFacts A := SectionBasic.main g A

omit [Fintype Λ] in
theorem Grid.d_zero [Finite Λ] {Y} (hY : Y ≤ V.full) (hs : ∀ a, (g.σ a).arr.map Y ≤ Y) :
    (g.d 0).Reg Y ∧ (g.d 0).deg Y = 0 := by
  cases nonempty_fintype Λ
  exact SectionBasic.zero g hY hs

end OAI.NumberTheory.BSD.RADCOM.C11
