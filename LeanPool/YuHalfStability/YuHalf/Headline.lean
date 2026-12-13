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

For example, to re-export the upstream `C4_B0a_P07.lean`, take
`yu_gm_090_1_bundle/cert_yu_gm_arb.py` from the [high-correlation bundle](https://github.com/google-research/symmetric-q-stability-lean/releases/download/v1.0.0/yu_gm_090_1_bundle.tar.zst)
at the exporter's `refs/adel_090_1_gm/cert_yu_gm_arb.py` input path in a scratch upstream checkout.
`generators/export_certs.py` writes the raw band files. Stage those files in `scratch/raw_certs/`
and run `generators/reformat_trees.py` to obtain the chunked shard. The Lean Pool version,
`C4B0aP07.lean`, adapts imports, module names and identifiers and includes Lean Pool documentation.
In the base shard, refer to the matching band record in `Cert.KernelEval`. Omit the strip
lower-bound proofs emitted into individual shards and use `Cert.Check4StripBounds` for
those proofs in the band assembly. Keep the subdivision trees and their leaf checks.
Replaying `lake build +LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B0aP07` checks the binary trees
and their leaf certificates from the imported file.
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
