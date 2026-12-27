/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Tuning

/-! # The current frontier: MLC from accepted results and `NewClaims`

`NewClaims` is the present list of unproved NEW statements. It refines `SizeClaims`: the first
record
estimate [Jas26b, Thm 1.2] is replaced by its inputs, the multiplier bound (1.1) with the bound on
`L`
(Proposition 12.1), and the multiplier chart (Theorem 2.1, Lemmas 2.2, 2.7). -/

public section

open Set Filter Topology Metric

namespace MLC

variable {T : TuningData} {rot : T.P → ℝ} {θ : ℝ}

lemma TuningData.continuous_comp (T : TuningData) (w : List T.P) : Continuous (T.comp w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact (T.cont i).comp ih

lemma TuningData.isCompact_copy (T : TuningData) (w : List T.P) :
    IsCompact (Subtype.val '' T.copy w : Set ℂ) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  exact (isCompact_range (T.continuous_comp w)).image continuous_subtype_val

lemma TuningData.isPreconnected_copy (T : TuningData) (hM : IsPreconnected M) (w : List T.P) :
    IsPreconnected (Subtype.val '' T.copy w : Set ℂ) := by
  have : PreconnectedSpace M := Subtype.preconnectedSpace hM
  exact (isPreconnected_range (T.continuous_comp w)).image _ continuous_subtype_val.continuousOn

end MLC
