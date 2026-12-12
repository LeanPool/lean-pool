/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.PointwiseJetSupFam

/-! The molecular jet `pointwiseMolecularJet`, built on the supremum over every time. -/

@[expose] public noncomputable section

open Homogenization
open scoped ENNReal

namespace AVRegularity

/-- `pointwiseMolecularJet ρ e k j dom a`: the weighted molecular jet sum of `molecularJet`, with
`pointwiseJetSupFam` in place of `jetSupFam`. -/
def pointwiseMolecularJet {ι : Type*} (ρ e : ℝ) (k j : ℕ)
    (dom : ι → Set (ℝ × Vec 2))
    (a : ι → ℝ → Vec 2 → Vec 2 → Vec 2) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1 - r),
    ENNReal.ofReal (ρ ^ (r + q) / ((r.factorial : ℝ) * (q.factorial : ℝ) * e ^ q)) *
      pointwiseJetSupFam dom (r + j) q a

end AVRegularity
