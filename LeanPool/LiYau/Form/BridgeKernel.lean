/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BridgePair
public import LeanPool.LiYau.Form.BilinearProduct
public import LeanPool.LiYau.Bridge

/-! # The canonical bridge-kernel interface -/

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

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
include K in
theorem weak_row_derivative (ht : 0 < t) (x : X) (b : MemLp f 2 μ) :
    Integrable (fun z => iteratedDeriv 1 (fun s => p s x z) t * f z) μ ∧
    HasDerivAt (fun r => ∫ z, p r x z * f z ∂μ)
      (∫ z, iteratedDeriv 1 (fun s => p s x z) t * f z ∂μ) t := by
  let v := b.toLp f
  let w := D.j (K.formRow 1 t x)
  have e : (fun z => inner ℝ (v z) (w z)) =ᵐ[μ]
      fun z => iteratedDeriv 1 (fun s => p s x z) t * f z := by
    filter_upwards [b.coeFn_toLp,K.point_version 1 ht x] with z hz he
    change w z * v z = _
    unfold v w
    rw [he,hz]
  refine ⟨(L2.integrable_inner v w).congr e,?_⟩
  rw [← integral_congr_ae e,← L2.inner_def]
  exact K.pair_derivative ht x b.coeFn_toLp

/-- Equip the intrinsic gradient kernel with its bridge data. -/
def intrinsicBridge (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d) :
    BridgeKernel X where
  toGradientKernel := K.intrinsicGradient h d m
  kernel_Floc t ht x := LocalDomain.of_global ((K.intrinsicHeat_kernel h d m).row_rep h ht x)
  weak_deriv t ht x f b := by
    have e := K.weak_row_derivative h ht x (f := f) b
    refine ⟨e.1,e.2.congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds ht] with r hr
    change (∫ z, (K.intrinsicHeat h d m).p r x z * f z ∂μ) = _
    rw [K.intrinsicHeat_pos_eq h d m hr]
  Γb_symm a b _ _ := EventuallyEq.of_eq (h.localBilin_symm d a b)
  Γb_leibniz a b φ ha hb hp _ cb cp := (h.localBilin_product d ha hp hb cp cb).2
  bridge_pair_deriv φ l k t _ x y s hs :=
    (K.intrinsicHeat_kernel h d m).bridge_pair_derivative h d m l k x y hs.1 hs.2

end Kernel
end
end LiYau.FormData.IsDirichlet
