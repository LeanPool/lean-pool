/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SlopeHeat

/-! # The triangle inequality for gradients of form-valued integrals -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}


/-- Pairs consisting of a form vector and an L² function dominating its slope. -/
def slopeGraph : Set (F × Lp ℝ 2 μ) := {z | h.formSlope d z.1 ≤ z.2}

theorem slopeGraph_closed : IsClosed (h.slopeGraph d) :=
  isClosed_le ((h.formSlope_lipschitz d).continuous.comp continuous_fst) continuous_snd

theorem formSlope_sqrt (a : F) :
    ⇑(h.formSlope d a) =ᵐ[μ] fun x => √(h.formGamma d a x) := by
  filter_upwards [h.formSlope_nonneg d a] with x hx
  rw [formGamma,sqrt_sq hx]

theorem formSlope_smul (t : ℝ) (a : F) :
    h.formSlope d (t • a) = |t| • h.formSlope d a := by
  apply Lp.ext
  filter_upwards [h.formSlope_sqrt d (t • a),h.formSlope_sqrt d a,h.formGamma_smul d a t,
    Lp.coeFn_smul |t| (h.formSlope d a)] with x hx hy hz he
  rw [hx,hz,he,Pi.smul_apply,smul_eq_mul,hy,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]

theorem formSlope_add (a b : F) :
    h.formSlope d (a+b) ≤ h.formSlope d a + h.formSlope d b := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [h.formSlope_sqrt d (a+b),h.formSlope_sqrt d a,h.formSlope_sqrt d b,
    h.formGamma_add d a b,Lp.coeFn_add (h.formSlope d a) (h.formSlope d b)]
    with x hx hy hz he hg
  rw [hx,hg,Pi.add_apply,hy,hz]
  exact he

theorem slopeGraph_smul {z : F × Lp ℝ 2 μ} (i : z ∈ h.slopeGraph d) (p : 0 ≤ t) :
    t • z ∈ h.slopeGraph d := by
  change h.formSlope d (t • z.1) ≤ t • z.2
  rw [h.formSlope_smul,abs_of_nonneg p]
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_smul t (h.formSlope d z.1),Lp.coeFn_smul t z.2,
    (Lp.coeFn_le _ _).mpr (show h.formSlope d z.1 ≤ z.2 from i)] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hz p

theorem slopeGraph_convex : Convex ℝ (h.slopeGraph d) := by
  intro u i v j a b ha hb _
  exact (h.formSlope_add d (a • u).1 (b • v).1).trans
    (add_le_add (h.slopeGraph_smul d i ha) (h.slopeGraph_smul d j hb))

theorem formSlope_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {U : Set Y} {v : Y → F} (z : ν U ≠ 0) (k : ν U ≠ ⊤)
    (i : IntegrableOn v U ν) (j : IntegrableOn (fun y => h.formSlope d (v y)) U ν) :
    h.formSlope d (∫ y in U, v y ∂ν) ≤ ∫ y in U, h.formSlope d (v y) ∂ν := by
  have g := (h.slopeGraph_convex d).set_average_mem (h.slopeGraph_closed d)
    (f:=fun y => (v y,h.formSlope d (v y))) z k
    (Eventually.of_forall fun y => show h.formSlope d (v y)
      ≤ h.formSlope d (v y) from le_rfl) (i.prodMk j)
  have f := h.slopeGraph_smul d g (measureReal_nonneg (μ:=ν) (s:=U))
  rw [setAverage_eq,Measure.real,smul_inv_smul₀ (ENNReal.toReal_pos z k).ne',integral_pair i j] at f
  exact f

end
end LiYau.FormData.IsDirichlet
