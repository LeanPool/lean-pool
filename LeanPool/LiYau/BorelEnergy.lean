/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BorelNear
public import LeanPool.LiYau.TheoremB

/-! # Restricting energy calculus to locally Borel representatives -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {U V : Set X} {f g : X → ℝ}

/-- Restrict the local form domain to functions that are Borel measurable near the open set. -/
def EnergyStructure.borel (G : EnergyStructure X) : EnergyStructure X where
  μ := G.μ
  isOpenPosMeasure := G.isOpenPosMeasure
  Floc U f := G.Floc U f ∧ BorelNear U f
  Γ := G.Γ
  Γ_nonneg := G.Γ_nonneg
  Floc_sUnion _ a := ⟨G.Floc_sUnion (by assumption) (fun U i => (a U i).1), by
    rintro x ⟨U,i,j⟩
    exact (a U i).2 x j⟩
  lipschitz o l := by
    obtain ⟨a,b⟩ := G.lipschitz o l
    refine ⟨⟨a,BorelNear.of_open o ?_⟩,b⟩
    classical
    convert l.continuousOn.measurable_piecewise (continuousOn_const (c := (0:ℝ)))
      o.measurableSet using 1
    ext x
    simp [Set.indicator,Set.piecewise]
  slope o a b := G.slope o a b.1
  Floc_mono i a := ⟨G.Floc_mono i a.1,fun x k => a.2 x (i k)⟩
  tk_lin r s a b := ⟨G.tk_lin r s a.1 b.1,a.2.linear b.2 r s⟩
  tk_add_le o a b := G.tk_add_le o a.1 b.1
  tk_smul f c a := by
    obtain ⟨i,j⟩ := G.tk_smul f c a.1
    exact ⟨⟨i,.of_measurable (measurable_const.mul a.2.measurable)⟩,j⟩
  Γ_add_const := G.Γ_add_const
  Γ_local := G.Γ_local
  Γ_congr := G.Γ_congr
  wc_abs f c a := by
    obtain ⟨i,j⟩ := G.wc_abs f c a.1
    exact ⟨⟨i,.of_measurable (a.2.measurable.sub measurable_const).abs⟩,j⟩
  wc_mul f g a b c e := by
    obtain ⟨i,j⟩ := G.wc_mul f g a.1 b.1 c e
    exact ⟨⟨i,.of_measurable (a.2.measurable.mul b.2.measurable)⟩,j⟩
  wc_chain φ φ' I u o k t c l a := by
    obtain ⟨i,j⟩ := G.wc_chain φ φ' I u o k t c l a.1
    have e : Continuous (fun x => φ (u x)) := continuous_iff_continuousAt.mpr fun x =>
      (t _ (k x)).continuousAt.comp l.continuousAt
    exact ⟨⟨i,.of_measurable e.measurable⟩,j⟩

/-- The same heat kernel with the locally Borel energy-domain condition. -/
def HeatKernelSpace.borel (G : HeatKernelSpace X) : HeatKernelSpace X :=
  { G with toEnergyStructure := G.toEnergyStructure.borel }

/-- Gradient-kernel data for the locally Borel energy structure. -/
def GradientKernel.borel (G : GradientKernel X) : GradientKernel X :=
  { G with toHeatKernelSpace := G.toHeatKernelSpace.borel }

/-- Bridge-kernel data with the locally Borel energy-domain condition. -/
def BridgeKernel.borel (G : BridgeKernel X) : BridgeKernel X :=
  { G with
    toGradientKernel := G.toGradientKernel.borel
    kernel_Floc := fun t ht x => ⟨G.kernel_Floc t ht x,.of_measurable (G.p_cont ht x).measurable⟩
    Γb_symm := fun f g a b => G.Γb_symm f g a.1 b.1
    Γb_leibniz := fun f g w a b c => G.Γb_leibniz f g w a.1 b.1 c.1 }

/-- Entropy-kernel data with the locally Borel energy-domain condition. -/
def EntropyKernel.borel (G : EntropyKernel X) : EntropyKernel X :=
  { G with
    toBridgeKernel := G.toBridgeKernel.borel
    Γb_chain := fun c φ φ' f g a b => G.Γb_chain c φ φ' f g a.1 b.1
    Γb_prod_chain := fun c φ φ' f g a b => G.Γb_prod_chain c φ φ' f g a.1 b.1 }

end
end LiYau
