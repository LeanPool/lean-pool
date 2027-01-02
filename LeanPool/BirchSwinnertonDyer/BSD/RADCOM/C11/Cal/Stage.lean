/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Match.StageA
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Guard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Couple.Pi

/-! # Task class for the step from stage A to stage B -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Filter

/-- Task class producing valid sample sequences with pi data from a valid sequence of guarded
stages. -/
class AtoB : Prop where
  produce {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
      {β : Beta} {u : Ultrafilter ℕ} {G : Guard C} {A : ℕ → StageA C} :
    (u : Filter ℕ) ≤ atTop → G.Valid β →
    StageA.ValidSeq β u A → (∀ i, G.Holds (A i).raw) →
    ∃ (S : Finset TBin) (s : ℕ → Sample C β) (P : (i : ℕ) → PiData (s i).W),
      Nonempty S ∧ Sample.ValidSeq u S s ∧
      (∀ i, (s i).chain.Strict) ∧ (∀ i, G.Holds (s i).raw) ∧
      PiData.ValidSeq u S s P

end OAI.NumberTheory.BSD.RADCOM.C11
