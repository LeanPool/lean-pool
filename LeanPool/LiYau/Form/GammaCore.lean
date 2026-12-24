/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import LeanPool.LiYau.Form.EnergyUnique

/-! # Energy dominance and the core carré du champ -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem test_integrable {u : X → ℝ} (hu : Integrable u μ) (k : D.coreSpace) :
    Integrable (fun x => u x * k.val x) μ := by
  obtain ⟨_,b⟩ := k.val.hasCompactSupport.exists_bound_of_continuous k.val.continuous
  exact hu.mul_bdd k.val.continuous.aestronglyMeasurable (Eventually.of_forall b)

omit [MetricSpace X] in
theorem density_finite {u : X → ℝ} (hu : Integrable u μ) :
    IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (u x)) := by
  apply isFiniteMeasure_withDensity
  simpa only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show ∀ {a : ENNReal}, 0
    ≤ a from fun {_} => bot_le)] using
    (lintegral_ofReal_ne_top_iff_integrable hu.pos_part.1
      (Eventually.of_forall fun _ => le_max_right _ _)).mpr hu.pos_part

include h in
theorem core_detect {u : X → ℝ} (hu : Integrable u μ)
    (e : ∀ k : D.coreSpace, (∫ x, u x * k.val x ∂μ) = 0) : u =ᵐ[μ] 0 := by
  have := density_finite hu
  have := density_finite hu.neg
  have a := hu.aemeasurable.ennreal_ofReal
  have b : AEMeasurable (fun x => ENNReal.ofReal (-u x)) μ := hu.aemeasurable.neg.ennreal_ofReal
  have p : μ.withDensity (fun x => ENNReal.ofReal (u x)) =
      μ.withDensity (fun x => ENNReal.ofReal (-u x)) := by
    apply h.core_ext
    intro k
    rw [integral_withDensity_eq_integral_toReal_smul₀ a
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ b
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal',smul_eq_mul]
    apply sub_eq_zero.mp
    rw [← integral_sub (test_integrable hu.pos_part k) (test_integrable hu.neg_part k)]
    refine Eq.trans ?_ (e k)
    apply integral_congr_ae
    filter_upwards with x
    rw [← sub_mul,max_zero_sub_max_neg_zero_eq_self]
  filter_upwards [(withDensity_eq_iff a b
    (isFiniteMeasure_withDensity_iff.mp inferInstance)).mp p] with x hx
  have q := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal'] at q
  exact (max_zero_sub_max_neg_zero_eq_self (u x)).symm.trans (sub_eq_zero.mpr q)

/-- Assumption (a) restricted to continuous compactly supported form elements. -/
def EnergyDominant : Prop := ∀ f : D.coreSpace, h.coreMeasure f ≪ μ

/-- The real Radon–Nikodym density of the core energy measure. -/
def gammaCore (f : D.coreSpace) (x : X) : ℝ := ((h.coreMeasure f).rnDeriv μ x).toReal

theorem gammaCore_nonneg (f : D.coreSpace) (x : X) : 0 ≤ h.gammaCore f x :=
  ENNReal.toReal_nonneg

theorem gammaCore_integrable (f : D.coreSpace) : Integrable (h.gammaCore f) μ :=
  Measure.integrable_toReal_rnDeriv

variable [SigmaFinite μ] (d : h.EnergyDominant)
include d

theorem gammaCore_mass (f : D.coreSpace) :
    (∫ x, h.gammaCore f x ∂μ) = D.energy (h.coreLift f) (h.coreLift f) :=
  (Measure.integral_toReal_rnDeriv (d f)).trans (h.coreMeasure_mass f)

theorem gammaCore_test (f g : D.coreSpace) :
    (∫ x, h.gammaCore f x * g.val x ∂μ) =
      D.energy (h.coreLift f) (h.coreLift (h.coreProd f g)) -
        D.energy (h.coreLift (h.coreProd f f)) (h.coreLift g) / 2 := by
  have r (k : D.coreSpace) : h.coreLift (h.coreProd f k) =
      h.coreMul (h.core_bound f).choose_spec k := by
    apply h.rep_unique (h.coreLift_ae _)
    filter_upwards [h.coreMul_ae (h.core_bound f).choose_spec k,h.coreLift_ae f,h.coreLift_ae k]
      with x hx he hg
    rw [hx,he,hg]
    rfl
  rw [r,r]
  exact (integral_toReal_rnDeriv_mul (d f)).trans (h.coreMeasure_integral f g)

end
end LiYau.FormData.IsDirichlet
