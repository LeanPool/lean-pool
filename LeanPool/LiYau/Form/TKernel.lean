/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelSlope
public import LeanPool.LiYau.Form.GaussianKernel
public import LeanPool.LiYau.GradientGaussian
public import LeanPool.LiYau.TheoremB

/-! # The two interfaces for the kernel gradient estimates of Theorem B -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

namespace Kernel

/-- The intrinsic entropy kernel together with its logarithmic score identities. -/
def intrinsicScore (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : ScoreKernel X where
  toEntropyKernel := K.intrinsicEntropy h d m B
  davies_gaffney := (K.intrinsicGaussian h d m).davies_gaffney

/-- The intrinsic weighted kernel with the time differentiation identities. -/
def intrinsicT (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : TKernel X where
  toWKernel := K.intrinsicW h d m B
  Gk t := if ht : 0 < t then (K.slope_version h d ht).choose else fun _ _ => 0
  Gk_meas t ht := by
    rw [dite_eq_left ht]
    exact (K.slope_version h d ht).choose_spec.1
  Gk_version t ht := by
    rw [dite_eq_left ht]
    refine Eventually.of_forall fun y => ?_
    change ∀ᵐ z ∂μ, _ = Real.sqrt (h.localGamma d (fun w => (K.intrinsicHeat h d m).p t w y) z)
    rw [K.intrinsicHeat_pos_eq h d m ht]
    exact (K.slope_version h d ht).choose_spec.2 y
  kernel_ucont _ ht _ k _ q :=
    (K.intrinsicHeat_kernel h d m).kernel_ucont h d ht k q
  tk_closed _ o _ _ _ a b l j := h.patch_closed d o a b l j

end Kernel
end
end LiYau.FormData.IsDirichlet
