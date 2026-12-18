/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section1.Categorical

/-! # Categoricity spectrum -/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- The categoricity spectrum of `K` is the class of cardinals in which `K` is categorical. -/
def categoricitySpectrum (K : AbstractElementaryClass.{u}) : Set Cardinal.{u} :=
  {κ | Categorical K κ}

/-- The spectrum is bounded when only boundedly many cardinals lie in it. -/
class SpectrumBounded (K : AbstractElementaryClass.{u}) : Prop where
  bound : ∃ κ : Cardinal.{u}, ∀ μ ∈ categoricitySpectrum K, μ ≤ κ

end
end AEC
