/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Recovery
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Strong
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Good
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Launched
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB

/-! # Swing service -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy
universe uI uL

/-- There is a path reflecting intervals at the given tests and supporting
recovery of a degree system satisfying the energy inequality and
retaining separating width. -/
class Swing : Prop where
  produce {B : Blocks} {v : Dims B} {O : Orchard.{uI, uL} v}
      {C : Sheet} [C.Length] [C.Complete] [C.Ab] [C.Linear KB]
      {I : Type} [Fintype I] [DecidableEq I] {π : O.Lane → Equiv.Perm I}
      {K γ : ℝ} {n : ℕ} {τ : ℝ}
      (h : O.Good) (hK : 1 ≤ K) (hπ : O.Launched C π K γ n τ)
      (Z : Set (Form v)) (hZ : Z.Countable) :
    ∃ (P : O.Path) (S : O.Band), (∀ X ∈ Z, P.Sees X) ∧
      S.Good ∧ S.Recovery P ∧ S.Strong π K γ n τ

end OAI.NumberTheory.BSD.RADCOM.Orchard
