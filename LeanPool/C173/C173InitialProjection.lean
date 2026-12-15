/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import LeanPool.C173.C173ProfileCoefficient

/-! The initial-observation projection of C173's fourth-order contrast. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace C173.SpringProfile

variable {Ω Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]

/-- The density of a pushforward, pulled back along the observation, is the
orthogonal conditional expectation of the original density in L². -/
theorem condExpL2_rnDeriv_map {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) {initial : Ω → Y} (hi : Measurable initial)
    (hP : MemLp (fun x ↦ (P.rnDeriv Q x).toReal) 2 Q)
    (hI : MemLp (fun x ↦ ((P.map initial).rnDeriv (Q.map initial) (initial x)).toReal) 2 Q) :
    condExpL2 (μ := Q) ℝ ℝ hi.comap_le hP.toLp = hI.toLp := by
  apply Lp.ext
  exact (hP.condExpL2_ae_eq_condExp hi.comap_le).trans
    ((toReal_rnDeriv_map hPQ hi).symm.trans hI.coeFn_toLp.symm)

/-- Marginalizing both observed laws projects their signed density contrast. -/
theorem condExpL2_rnDeriv_contrast {P₁ P₂ Q : Measure Ω}
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] [IsFiniteMeasure Q]
    (h₁ : P₁ ≪ Q) (h₂ : P₂ ≪ Q) {initial : Ω → Y} (hi : Measurable initial)
    (hP₁ : MemLp (fun x ↦ (P₁.rnDeriv Q x).toReal) 2 Q)
    (hP₂ : MemLp (fun x ↦ (P₂.rnDeriv Q x).toReal) 2 Q)
    (hI₁ : MemLp (fun x ↦ ((P₁.map initial).rnDeriv (Q.map initial) (initial x)).toReal) 2 Q)
    (hI₂ : MemLp (fun x ↦ ((P₂.map initial).rnDeriv (Q.map initial) (initial x)).toReal) 2 Q) :
    (condExpL2 (μ := Q) ℝ ℝ hi.comap_le (hP₁.toLp - hP₂.toLp) : Lp ℝ 2 Q) =
      hI₁.toLp - hI₂.toLp := by
  rw [map_sub, Submodule.coe_sub, condExpL2_rnDeriv_map h₁ hi hP₁ hI₁,
    condExpL2_rnDeriv_map h₂ hi hP₂ hI₂]

/-- Projecting each density difference projects its normalized fourth-order limit.
This is the initial-time projection in Theorem 5 on the common reference space. -/
theorem fourth_order_initial_projection {Q : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {pathContrast initialContrast : ℝ → Lp ℝ 2 Q} {qPath qInitial : Lp ℝ 2 Q}
    (hproject : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      (condExpL2 (μ := Q) ℝ ℝ hm (pathContrast g) : Lp ℝ 2 Q) = initialContrast g)
    (hPath : Tendsto (fun g : ℝ ↦ (g ^ 4)⁻¹ • pathContrast g) (𝓝[>] 0) (𝓝 qPath))
    (hInitial : Tendsto (fun g : ℝ ↦ (g ^ 4)⁻¹ • initialContrast g) (𝓝[>] 0) (𝓝 qInitial)) :
    (condExpL2 (μ := Q) ℝ ℝ hm qPath : Lp ℝ 2 Q) = qInitial ∧ ‖qInitial‖ ≤ ‖qPath‖ := by
  have hc : Continuous (fun f : Lp ℝ 2 Q ↦ (condExpL2 (μ := Q) ℝ ℝ hm f : Lp ℝ 2 Q)) :=
    continuous_subtype_val.comp (condExpL2 (μ := Q) ℝ ℝ hm).continuous
  have h := hc.continuousAt.tendsto.comp hPath
  have hEq : (condExpL2 (μ := Q) ℝ ℝ hm qPath : Lp ℝ 2 Q) = qInitial := by
    apply tendsto_nhds_unique (h.congr' ?_) hInitial
    filter_upwards [hproject] with g hg
    change (condExpL2 (μ := Q) ℝ ℝ hm ((g ^ 4)⁻¹ • pathContrast g) : Lp ℝ 2 Q) =
      (g ^ 4)⁻¹ • initialContrast g
    rw [map_smul, Submodule.coe_smul, hg]
  exact ⟨hEq, hEq ▸ norm_condExpL2_coe_le hm qPath⟩

/-- A nonzero initial coefficient gives a positive leading Hellinger coefficient
as soon as the physical normalized root difference has its fourth-order limit. -/
theorem positive_fourth_order_limit_of_initial_projection {Q : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {rootDifference : ℝ → Lp ℝ 2 Q} {qPath qInitial : Lp ℝ 2 Q}
    (hproject : (condExpL2 (μ := Q) ℝ ℝ hm qPath : Lp ℝ 2 Q) = qInitial) (hInitial : qInitial ≠ 0)
    (hroot : Tendsto (fun g : ℝ ↦ (g ^ 4)⁻¹ • rootDifference g)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • qPath))) :
    0 < ‖qPath‖ ^ 2 / 4 ∧
      Tendsto (fun g : ℝ ↦ ‖rootDifference g‖ ^ 2 / g ^ 8)
        (𝓝[>] 0) (𝓝 (‖qPath‖ ^ 2 / 4)) := by
  have hnorm : ‖qInitial‖ ≤ ‖qPath‖ := hproject ▸ norm_condExpL2_coe_le hm qPath
  have hpos := (norm_pos_iff.mpr hInitial).trans_le hnorm
  exact ⟨by positivity, fourth_order_squared_norm hroot⟩

end C173.SpringProfile
