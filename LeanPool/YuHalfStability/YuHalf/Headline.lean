/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Spec
public import LeanPool.YuHalfStability.YuHalf.Bridge.Endpoint
public import LeanPool.YuHalfStability.YuHalf.Induction.Main

/-!
# `YuHalf.Headline`: All Nine Headline Theorems of `YuHalf.Spec`

Exports complete proofs (zero `sorry` in this file) of all nine headline `Prop` statements in
the frozen standalone specification `YuHalf/Spec.lean`:

* **Stage H0 (`|ρ| = 1`):** `yuHalfEndpointOne : YuHalfEndpointOne`
* **Stage H1 (`9/10 ≤ |ρ| ≤ 1` / `< 1`):**
  - `yuHalfHighRhoBoolean   : YuHalfHighRhoBoolean`
  - `yuHalfHighRhoBooleanEq : YuHalfHighRhoBooleanEq`
  - `yuHalfHighRhoBounded   : YuHalfHighRhoBounded`
  - `yuHalfHighRhoBoundedEq : YuHalfHighRhoBoundedEq`
* **Stage H2 (Full Unconditional Yu `q = 1/2` Conjecture across all `ρ ∈ [-1, 1]`):**
  - `yuHalfFullBoolean      : YuHalfFullBoolean`
  - `yuHalfFullBooleanEq    : YuHalfFullBooleanEq`
  - `yuHalfFullBounded      : YuHalfFullBounded`
  - `yuHalfFullBoundedEq    : YuHalfFullBoundedEq`

The data modules retain the release’s interval and subdivision witnesses. Lean Pool updated
module paths and identifiers and split some certificate tables and assembly proofs. The pinned
[YuHalf generators](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/generators/README.md)
produce the upstream Check 2, Check 4, and lookup data. QStab’s development generators for the pair,
base, closure, and continuation data were omitted from the release, as explained in its
[source notes](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/SOURCE_COMMENT_NOTES.md).
The certificates are checked by the Lean kernel from the included witnesses.
-/

@[expose] public section

namespace YuHalf

open YuHalf.Spec
open YuHalf.Bridge
open YuHalf.Induction

/-- **H0 (`|ρ| = 1` endpoint):** `0 ≤ deficit ρ f` and `deficit ρ f = 0 ↔ IsBoolean f` for balanced
bounded `f`. -/
theorem yuHalfEndpointOne : YuHalfEndpointOne :=
  YuHalf.Bridge.yuHalfEndpointOne

/-- **H1a:** High-correlation (`9/10 ≤ |ρ| ≤ 1`) balanced Boolean inequality. -/
theorem yuHalfHighRhoBoolean : YuHalfHighRhoBoolean :=
  highRhoBoolean_of_pos highRho_boolean_pos

/-- **H1b:** High-correlation (`9/10 ≤ |ρ| < 1`) balanced Boolean dictator-only equality. -/
theorem yuHalfHighRhoBooleanEq : YuHalfHighRhoBooleanEq :=
  highRhoBooleanEq_of_pos highRho_boolean_pos

/-- **H1c:** High-correlation (`9/10 ≤ |ρ| ≤ 1`) balanced bounded inequality. -/
theorem yuHalfHighRhoBounded : YuHalfHighRhoBounded :=
  highRhoBounded_of_pos highRho_boolean_pos

/-- **H1d:** High-correlation (`9/10 ≤ |ρ| < 1`) balanced bounded dictator-only equality. -/
theorem yuHalfHighRhoBoundedEq : YuHalfHighRhoBoundedEq :=
  highRhoBoundedEq_of_pos highRho_boolean_pos

/-- **H2a:** Full unconditional Yu `q = 1/2` balanced Boolean inequality across all `ρ ∈ [-1, 1]`.
-/
theorem yuHalfFullBoolean : YuHalfFullBoolean :=
  fullBoolean_of_pos highRho_boolean_pos

/-- **H2b:** Full unconditional Yu `q = 1/2` balanced Boolean equality cases across all `0 < |ρ| <
1`. -/
theorem yuHalfFullBooleanEq : YuHalfFullBooleanEq :=
  fullBooleanEq_of_pos highRho_boolean_pos

/-- **H2c:** Full unconditional Yu `q = 1/2` balanced bounded inequality across all `ρ ∈ [-1, 1]`.
-/
theorem yuHalfFullBounded : YuHalfFullBounded :=
  fullBounded_of_pos highRho_boolean_pos

/-- **H2d:** Full unconditional Yu `q = 1/2` balanced bounded equality cases across all `0 < |ρ| <
1`. -/
theorem yuHalfFullBoundedEq : YuHalfFullBoundedEq :=
  fullBoundedEq_of_pos highRho_boolean_pos

end YuHalf
