/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Gauss.Pleasant
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof

/-!
# Polynomial growth of capacity
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM.HMat

public theorem IsCost.pleasant_capacity
    {ι : Type} {I C : HMat ι} (h : I.IsCost C) : Pleasant (I.capacity C) := by
  obtain ⟨K,_,hK⟩ := h.capacity_growth
  refine Pleasant.mono_continuous (by fun_prop) h.continuous_capacity (fun W =>
    le_trans (by rw [dist_zero_right, Real.norm_of_nonneg (h.capacity_nonneg W)]) (hK W))

end OAI.NumberTheory.BSD.RADCOM.HMat
