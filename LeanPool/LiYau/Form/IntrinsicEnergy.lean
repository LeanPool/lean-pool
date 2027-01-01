/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicSlope

/-! # The compatible energy structure from the intrinsic metric identity -/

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


variable (m : h.Intrinsic d)
include m in
theorem intrinsic_slope : h.SlopeBound d := by
  intro U f q x k o c hf b g hx j
  have p := lt_of_le_of_lt (Real.sqrt_nonneg _) j
  have t := (b.continuousAt (o.mem_nhds hx)).sqrt
  obtain ⟨V,i,a,n⟩ := mem_nhds_iff.mp
    (inter_mem (o.mem_nhds hx) (t.eventually (gt_mem_nhds j)))
  have sub : V ⊆ U := fun _ hy => (i hy).1
  obtain ⟨l,r⟩ := h.localGamma_smul d (hf.mono sub) (k:ℝ)⁻¹
  have e : h.AdmissibleOn d V (fun y => (k:ℝ)⁻¹ * f y) := by
    refine ⟨continuousOn_const.mul (c.mono sub),l,?_⟩
    filter_upwards [ae_restrict_mem a.measurableSet,r,
      ae_restrict_of_ae_restrict_of_subset sub g] with y hy he hz
    rw [he,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    have v : Real.sqrt (q y) < k := (i hy).2
    exact ((Real.sqrt_lt (h.localGamma_nonneg d f y) p.le).mp
      ((Real.sqrt_le_sqrt hz).trans_lt v)).le
  obtain ⟨W,w,s⟩ := h.intrinsic_local_unit d m a e n
  refine ⟨W,w,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have v := s.dist_le_mul y hy z hz
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_inv,abs_of_pos p,NNReal.coe_one,one_mul,
    inv_mul_le_iff₀ p] at v
  rwa [Real.dist_eq]

variable [μ.IsOpenPosMeasure]

/-- The intrinsic formula and core energy dominance suffice for every
field of the analytic energy interface. -/
def intrinsicEnergy (m : h.Intrinsic d) : EnergyStructure X :=
  h.toEnergyStructure d (h.intrinsic_rademacher d m) (h.intrinsic_slope d m)

theorem intrinsic_compatible : Compatible (h.intrinsicEnergy d m) D :=
  h.toEnergyStructure_compatible d (h.intrinsic_rademacher d m) (h.intrinsic_slope d m)

end
end LiYau.FormData.IsDirichlet
