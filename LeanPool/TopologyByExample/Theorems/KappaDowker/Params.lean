/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Cardinal parameters for Rudin's κ-Dowker spaces

Rudin's construction of a κ-Dowker space uses a strictly increasing family `(λ_α)_{α < κ}` of
regular cardinals above `κ` with `λ_α ^ κ = λ_α`. This file packages these requirements as the
structure `Params κ`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Cardinal

namespace TopologyByExample.KappaDowker

/-- The coordinate index type of the construction: the initial ordinal of `κ`, as a type. -/
abbrev Idx (κ : Cardinal.{0}) : Type := κ.ord.ToType

/-- Cardinal data for Rudin's κ-Dowker space: an infinite cardinal `κ` and a strictly increasing
family of regular cardinals `λ_α > κ`, indexed by `α < κ`, with `λ_α ^ κ = λ_α`. -/
structure Params (κ : Cardinal.{0}) where
  /-- The cardinal `λ_α`. -/
  lam : Idx κ → Cardinal.{0}
  /-- `κ` is infinite. -/
  aleph0_le : ℵ₀ ≤ κ
  /-- The cardinals increase strictly. -/
  lam_strictMono : StrictMono lam
  /-- Each `λ_α` is regular. -/
  lam_isRegular : ∀ α, (lam α).IsRegular
  /-- Each `λ_α` is above `κ`. -/
  lt_lam : ∀ α, κ < lam α
  /-- `λ_α ^ κ = λ_α`. -/
  lam_power : ∀ α, lam α ^ κ = lam α

/-- The stage index type of length `κ⁺` used for transfinite refinements. -/
abbrev Stage (κ : Cardinal.{0}) : Type := (Order.succ κ).ord.ToType

namespace Params

variable {κ : Cardinal.{0}} (P : Params κ)

/-- The regular index type of length `λ_α` used for chains. -/
abbrev Index (α : Idx κ) : Type := (P.lam α).ord.ToType

/-- The top value `λ_α` of the `α`th coordinate, as an ordinal. -/
noncomputable def top (α : Idx κ) : Ordinal.{0} := (P.lam α).ord

end Params

end TopologyByExample.KappaDowker
