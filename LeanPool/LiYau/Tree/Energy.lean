/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Length
public import LeanPool.LiYau.Form.UniformII

/-! # Energy concentration of projection coordinates for any intrinsic form on a real tree -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
  (m : h.Intrinsic d) (p : FourPoint X)


include p

theorem coord_off (x y : X) :
    ∀ᵐ z ∂μ.restrict (arc x y)ᶜ, h.localGamma d (coord x y) z = 0 := by
  apply patch_ae
  intro z hz
  obtain ⟨V,l,o,k⟩ := _root_.mem_nhds_iff.mp (coord_flat p hz)
  have e := h.localGamma_local d (f := coord x y) (g := fun _ => coord x y z) (c := 0)
    o (Eventually.of_forall fun _ i => by rw [add_zero]; exact l i)
  exact ⟨V,o,k,e.trans (ae_restrict_of_ae (h.localGamma_constant d _))⟩

include m

theorem coord_energy [GeodesicSpace X] (a : μ = μH[1]) (x y : X) (U : Set X) :
    (∫⁻ z in U, ENNReal.ofReal (Real.sqrt (h.localGamma d (coord x y) z)) ^ (2:ℝ) ∂μ)
      ≤ ENNReal.ofReal (dist x y) := by
  obtain ⟨_,b⟩ := h.intrinsic_rademacher d m isOpen_univ
    (coord_lip x y).lipschitzOnWith
  rw [Measure.restrict_univ,NNReal.coe_one,one_pow] at b
  have o := (arc_closed x y).measurableSet
  have e := (ae_restrict_iff' o.compl).mp (coord_off h d p x y)
  refine le_trans (setLIntegral_le_lintegral _ _) (le_trans
    (lintegral_mono_ae (g := (arc x y).indicator (fun _ => (1:ℝ≥0∞))) ?_) ?_)
  · filter_upwards [b,e] with z hz he
    rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (h.localGamma_nonneg _ _ _)]
    by_cases k : z ∈ arc x y
    · rw [indicator_of_mem k,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hz
    rw [he k,ENNReal.ofReal_zero]
    exact zero_le
  rw [lintegral_indicator o,setLIntegral_const,one_mul,a]
  exact arc_length_le p x y

end Tree
end
end LiYau
