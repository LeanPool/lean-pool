/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.VarianceFlow
public import LeanPool.LiYau.Form.KernelL2
public import LeanPool.LiYau.Form.DaviesKernel

/-! # Kernel variation of the heat variance with indicator testing -/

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

omit [CompleteSpace X] in
include K in
theorem variance_derivative (hf : MemLp f 2 μ) (b : ∃ M, ∀ y, |f y| ≤ M)
    {E : Set X} (i : MeasurableSet E) (j : μ E < ⊤) (hs : 0 < s) (ht : s < t) :
    HasDerivAt (fun s => ∫ y, (∫ x in E, p s x y ∂μ) * (∫ z, p (t - s) y z * f z ∂μ) ^ 2 ∂μ)
      (∫ y, (2 * h.localBilin d (fun y => (∫ x in E, p s x y ∂μ) * ∫ z, p (t - s) y z * f z ∂μ)
          (fun y => ∫ z, p (t - s) y z * f z ∂μ) y -
        h.localBilin d (fun y => ∫ x in E, p s x y ∂μ)
          (fun y => (∫ z, p (t - s) y z * f z ∂μ) ^ 2) y) ∂μ) s := by
  obtain ⟨M,q⟩ := b
  apply h.variance_flow d (v := fun r y => ∫ z, p r y z * f z ∂μ)
    (z := fun r y => ∫ x in E, p r x y ∂μ) hs ht (fun _ hr => K.pair_version hf hr)
    (fun _ hr => K.heat_indicator h i j hr) (abs_nonneg M)
    (fun _ hr y => (K.pair_bound hf q hr y).trans (le_abs_self _))
  intro r hr y
  have eq : (fun x => p r x y) = p r y := funext (fun x => K.symm r hr x y)
  rw [eq,abs_of_nonneg (integral_nonneg (fun x => (K.pos _ hr y x).le))]
  exact K.finite_mass_bound hr y i j.ne

end Kernel
end
end LiYau.FormData.IsDirichlet
