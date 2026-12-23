/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Basic properties of measure carriers and tests
-/

public section

namespace PLaplace

section

open MeasureTheory

/-- The carrier `P.carrier Ω` is locally compact (open, resp. closed, in `ℝⁿ`). -/
theorem locallyCompactSpace_problemCarrier {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens
    (Fin n → ℝ)) :
    LocallyCompactSpace (P.carrier Ω) := by
  cases P
  · exact Ω.isOpen.locallyCompactSpace
  · exact isClosed_closure.locallyCompactSpace

end

section

open MeasureTheory
open scoped ContDiff

/-- The zero function is a smooth test. -/
theorem isSmoothTest_zero {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    P.IsSmoothTest Ω (fun _ => 0) := by
  cases P
  · exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  · change ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (0 : ℝ))
    exact contDiff_const

end

section

open MeasureTheory Filter Topology

/-- If `[a, b] ⊆ I`, the preimage of `[a, b]` in `↥I` is compact. -/
theorem isCompact_preimage_Icc_of_subset_opens {I : TopologicalSpace.Opens ℝ} {a b : ℝ}
    (hI : Set.Icc a b ⊆ (I : Set ℝ)) :
    IsCompact ((Subtype.val : I → ℝ) ⁻¹' Set.Icc a b) := by
  rw [Subtype.isCompact_iff,
    Set.image_preimage_eq_of_subset fun x hx => ⟨(⟨x, hI hx⟩ : I), rfl⟩]
  exact isCompact_Icc

end

end PLaplace

end
