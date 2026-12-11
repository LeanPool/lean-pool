/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Full.StrongExistence

/-!
# Process

The accepted full strong Busemann process target.
-/

@[expose] public section
open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped ENNReal Topology
namespace LPP.Busemann

/-- The accepted full strong Busemann process target. Its proof remains open. -/
theorem exists_unique_strong_busemann_process :
∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
  LPPStatements.NotAPointMass μ →
  (∃ p : ℝ, 2 < p ∧ (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞) →
  ∃ Bm Bp : StrongField μ,
    BranchAgreement μ Bm Bp ∧ ForwardCoalescingClass μ Bm Bp ∧ MeanTilt μ Bm ∧
    WithinTiltOrder μ Bm Bp ∧ StrictCrossTiltOrder μ Bm Bp ∧ OneSidedLimits μ Bm Bp ∧
    SkorokhodRealization μ Bm Bp ∧
    (∀ Bm' Bp' : StrongField μ,
      (BranchAgreement μ Bm' Bp' ∧ ForwardCoalescingClass μ Bm' Bp' ∧
       MeanTilt μ Bm' ∧ WithinTiltOrder μ Bm' Bp' ∧
       StrictCrossTiltOrder μ Bm' Bp' ∧ OneSidedLimits μ Bm' Bp') →
      ∀ᵐ ω ∂environmentLaw μ, ∀ (h : CoalescingTilt μ) (x y : Lattice),
        Bm' h x y ω = Bm h x y ω ∧ Bp' h x y ω = Bp h x y ω) := by
  exact LPP.Busemann.Proof.exists_unique_strong_busemann_process

end LPP.Busemann
