/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Lift

/-!
# Producing books
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.BookData

open OAI.NumberTheory.HeckeWeil.Ent OAI.NumberTheory.HeckeWeil.G

/-- Stages with a Gaussian lift at an integral repetition scale are paged. -/
class Creation : Prop where
  paged {s : Scale} (n : s.idx → ℕ) (h : ∀ i, s.weight i * n i = 1)
    {P : Type} {ν : P → ℝ} {S : Sys s ν} {T : Stage ν}
    (lift : C02.GaussianLift S T) : T.Paged

end OAI.NumberTheory.BSD.RADCOM.BookData
