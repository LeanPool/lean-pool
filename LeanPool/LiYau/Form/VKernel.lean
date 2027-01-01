/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.VarianceKernel
public import LeanPool.LiYau.Form.TKernel
public import LeanPool.LiYau.Form.BoundedLeibniz
public import LeanPool.LiYau.GLipschitz

/-! # Variance and reverse gradient interfaces -/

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

/-- Intrinsic variance comparison data derived from the form. -/
def intrinsicVariance (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    : VarianceData X where
  toPoincareKernel := K.intrinsicPoincare h d m
  Fd_Floc _ a := by
    obtain ⟨_,e⟩ := a
    exact LocalDomain.of_global e
  P_Fd _ ht _ a b c := (K.intrinsicHeat_kernel h d m).pair_form (mem_compact a b c) ht
  P_Floc_L2 _ ht _ a _ i := by
    obtain ⟨_,e⟩ := (K.intrinsicHeat_kernel h d m).pair_form (mem_sq_lintegral a i) ht
    exact LocalDomain.of_global e
  energy_P _ ht _ a b c := by
    obtain ⟨_,e⟩ := (K.intrinsicHeat_kernel h d m).pair_form (mem_compact a b c) ht
    exact (h.gamma_integral d e).trans_lt ENNReal.ofReal_lt_top
  Γb_sq u v a i _ b := by
    change ∀ᵐ y ∂μ, h.localBilin d u (fun z => v z ^ 2) y = 2 * v y * h.localBilin d u v y
    filter_upwards [h.bounded_leibniz d a i i b b] with x hx
    simp only [sq]
    rw [hx]
    ring
  Γb_mul a v i j b c := by
    change ∀ᵐ y ∂μ, h.localBilin d (fun z => a z * v z) v y = a y * h.localGamma d v y + v y
      * h.localBilin d a v y
    rw [h.localBilin_symm d _ v]
    filter_upwards [h.bounded_leibniz d j i j b c,h.localBilin_self d j] with x hx he
    rw [hx,he,h.localBilin_symm d v a]
  pair_deriv _ a b c _ i j _ _ _ l :=
    (K.intrinsicHeat_kernel h d m).variance_derivative h d (mem_compact a b c) b i j l.1 l.2
  P_memLp _ ht _ _ _ i := (Lp.memLp _).ae_eq ((K.intrinsicHeat_kernel h d m).pair_version i ht)
  l2_cont0 _ _ _ i := (K.intrinsicHeat_kernel h d m).pair_L2_zero i
  l2_cont _ _ _ i _ ht := (K.intrinsicHeat_kernel h d m).pair_L2_cont i ht

/-- The intrinsic time-differentiable kernel together with the variance comparison. -/
def intrinsicV (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : VKernel X :=
  { K.intrinsicT h d m B, K.intrinsicVariance h d m with }

/-- The intrinsic variance kernel endowed with reverse-gradient estimates. -/
def intrinsicRev (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : RevKernel X where
  toVKernel := K.intrinsicV h d m B
  davies_gaffney_avg := (K.intrinsicShort h d m).davies_gaffney_avg
  inner_tendsto := (K.intrinsicShort h d m).inner_tendsto

end Kernel
end
end LiYau.FormData.IsDirichlet
