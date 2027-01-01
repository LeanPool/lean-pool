/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.LocalGamma
public import LeanPool.LiYau.Form.IntrinsicMetric

/-! # Comparison of intrinsic unit balls of functions -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet


/-- The admissible unit-energy test predicate for the weighted form. -/
abbrev unitTest (f : X → ℝ) :=
  (w.dirichlet H).Admissible (w.dominant H d) f

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] in
theorem bpos : 0 < w.b := w.pos.trans_le w.le

theorem scale_up {f : X → ℝ} (p : H.Admissible d f) :
    w.unitTest H d (fun x => w.a * f x) := by
  obtain ⟨l,e⟩ := H.localGamma_smul d p.2.1 w.a
  rw [Measure.restrict_univ] at e
  refine ⟨continuous_const.mul p.1,(w.localDomain H _ _).mpr l,?_⟩
  rw [w.ae]
  filter_upwards [w.localGamma_div H d (fun x => w.a * f x),e,w.bounds,p.2.2]
    with x h j k m
  rw [h,j,div_le_iff₀ (pow_pos (w.pos.trans_le k.1) _),one_mul]
  exact (mul_le_of_le_one_right (sq_nonneg _) m).trans (pow_le_pow_left₀ w.pos.le k.1 _)

theorem scale_down {f : X → ℝ} (p : w.unitTest H d f) :
    H.Admissible d (fun x => w.b⁻¹ * f x) := by
  obtain ⟨l,e⟩ := H.localGamma_smul d ((w.localDomain H _ _).mp p.2.1) w.b⁻¹
  rw [Measure.restrict_univ] at e
  refine ⟨continuous_const.mul p.1,l,?_⟩
  filter_upwards [w.localGamma_mul H d f,e,w.bounds,w.back.ae_le p.2.2]
    with x h j k m
  rw [j,inv_pow,inv_mul_le_iff₀ (pow_pos w.bpos _),mul_one,← h]
  exact (mul_le_of_le_one_right (sq_nonneg _) m).trans
    (pow_le_pow_left₀ (w.pos.le.trans k.1) k.2 _)

end Weight
end
end LiYau
