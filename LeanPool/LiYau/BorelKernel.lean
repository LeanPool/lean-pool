/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BorelEnergy

/-! # Preserving kernel and closedness laws on Borel representatives -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {U V : Set X} {f g : X → ℝ}

/-- The entropy and Poincaré kernel with its local form domain restricted to Borel
representatives. -/
def BKernel.borel (G : BKernel X) : BKernel X where
  toEntropyKernel := G.toEntropyKernel.borel
  Fd f := G.Fd f ∧ Measurable f
  ibpF f a := G.ibpF f a.1
  ae_convF f a := G.ae_convF f a.1
  test_fn f U o a χ k l b c i r s j := by
    obtain ⟨e,g⟩ := G.test_fn f U o a.1 χ k l b c i r s j
    refine ⟨⟨e,?_⟩,g⟩
    convert l.continuous.measurable.mul
      ((measurable_const (a := s)).min (((a.2.indicator o).sub
        (measurable_const (a := r))).max (measurable_const (a := (0:ℝ))))) using 1
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    have z : χ x = 0 := by
      by_contra he
      exact hx (i (subset_tsupport χ he))
    simp [z]

/-- Weighted kernel data for the locally Borel form domain. -/
def WKernel.borel (G : WKernel X) : WKernel X where
  toBKernel := G.toBKernel.borel
  wc_Fd f a b c := ⟨G.wc_Fd f a.1 b c,a.2.measurable⟩

/-- The kernel with its time-regularity data on the locally Borel energy structure. -/
def TKernel.borel (G : TKernel X) : TKernel X :=
  { G with
    toWKernel := G.toWKernel.borel
    tk_closed := by
      intro U o b v w a i j e
      obtain ⟨r,s⟩ := G.tk_closed U o b v w (fun n => (a n).1) i j e
      refine ⟨⟨r,BorelNear.of_open o ?_⟩,s⟩
      apply measurable_of_tendsto_metrizable (fun n => (a n).2.indicator o)
      apply tendsto_pi_nhds.mpr
      intro x
      by_cases hx : x ∈ U
      · simpa only [indicator_of_mem hx] using j x hx
      simp only [indicator_of_notMem hx]
      exact tendsto_const_nhds }

end
end LiYau
