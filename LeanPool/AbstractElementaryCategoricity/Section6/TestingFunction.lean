/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.NaturalParameterLayout

/-! # Testing function -/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- **Proposition 6.3.** A testing function for one fixed natural layout: a monotone cardinal
function `g` with `g(σ) ≥ σ`. Two placed comparisons of tuples of length at most `σ` agree if
and only if they agree on parameter queries of size at most `g(σ)`. -/
structure TestingFunction (_layout : NaturalParameterLayout.{u}) where
  /-- The monotone size increase used to admit the necessary testing data. -/
  g : Cardinal.{u} → Cardinal.{u}
  mono : ∀ ⦃σ τ : Cardinal.{u}⦄, σ ≤ τ → g σ ≤ g τ
  ge_self : ∀ σ : Cardinal.{u}, σ ≤ g σ

end
end AEC
