/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.TestFunction
public import LeanPool.LiYau.Form.EntropyKernel
public import LeanPool.LiYau.Step1

/-! # The Poincaré and weighted gradient interfaces from intrinsic form data -/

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
theorem ae_conv {v : Lp ℝ 2 μ} (e : ⇑v =ᵐ[μ] f) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => ∫ z, p (s n) x z * f z ∂μ) atTop (𝓝 (f x)) := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have a : ∀ n, 0 < r n := fun n => by unfold r; positivity
  have b : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have c := ((h.heat_continuous v).tendsto 0).comp b
  rw [h.heat_zero] at c
  obtain ⟨k,i,j⟩ := (tendstoInMeasure_of_tendsto_Lp c).exists_seq_tendsto_ae
  refine ⟨r ∘ k,fun _ => a _,b.comp i.tendsto_atTop,?_⟩
  filter_upwards [e,j,ae_all_iff.mpr (fun n => K.heat_version (a n) v)] with x he hx hr
  rw [← he]
  apply hx.congr
  intro n
  exact (hr (k n)).trans (K.pair_eq (a (k n)) x e).symm

/-- The intrinsic gradient kernel equipped with the form comparison for Poincaré bounds. -/
def intrinsicPoincare (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d) :
    PoincareKernel X where
  toGradientKernel := K.intrinsicGradient h d m
  Fd f := ∃ a : F, ⇑(D.j a) =ᵐ[μ] f
  ibpF _ a x _ ht := by
    obtain ⟨_,e⟩ := a
    exact (K.intrinsicHeat_kernel h d m).pair_ibp h d e x ht
  ae_convF _ a := by
    obtain ⟨_,e⟩ := a
    exact (K.intrinsicHeat_kernel h d m).ae_conv h e
  test_fn _ _ o hf _ _ l b c j a _ p := h.gradient_test d m o hf l b c j a p

/-- The intrinsic entropy kernel with its auxiliary energy identities. -/
def intrinsicB (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d) (B : RowBound p) :
    BKernel X where
  toEntropyKernel := K.intrinsicEntropy h d m B
  Fd := (K.intrinsicPoincare h d m).Fd
  ibpF := (K.intrinsicPoincare h d m).ibpF
  ae_convF := (K.intrinsicPoincare h d m).ae_convF
  test_fn := (K.intrinsicPoincare h d m).test_fn

/-- The intrinsic kernel with weighted energy and integration identities. -/
def intrinsicW (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d) (B : RowBound p) :
    WKernel X where
  toBKernel := K.intrinsicB h d m B
  wc_Fd _ a b c := h.bounded_support_lift a b c

end Kernel
end
end LiYau.FormData.IsDirichlet
