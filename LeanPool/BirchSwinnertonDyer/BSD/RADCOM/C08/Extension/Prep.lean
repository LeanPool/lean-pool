/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Anchor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Lift
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.PadSupply
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Vertical axis padding (signature)
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag Filter
universe u

/-- Normalize the vertical pitch to literal generic compatibility
and a common shift tending to infinity. Preserve all mixed degrees. -/
class PrepTheory : Prop where
  prepare {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB]
    {G : QGroup} {T : Tower} [T.Laws]
    {L : Joint U W D} [Shifted L]
    {Φ : CoreAction W G} [Φ.Optimal] (pad : Φ.PadSupply)
    {x : ℕ} {K : ZSeq G ι → Pen T D.C} (h : VerticalInput L Φ x K) :
    ∃ K' : ZSeq G ι → Pen T D.C, ∃ A : HMat ℕ → Part L,
      Anchor x K' A ∧
      (∃ c : ι → ℝ, Tendsto c U atTop ∧
        ∀ {u : HMat ℕ}, u.Width {x} → Boost Φ c (A u) (fun z => (K' z).obj u)) ∧
      ∀ {y H g}, PairInput L x K y H g → PairInput L x K' y H g

end OAI.NumberTheory.BSD.RADCOM.Renew
