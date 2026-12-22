/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelSlope

/-! # The heat integral of the square root of the energy density -/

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

variable {a : F}
omit [CompleteSpace X] [μ.IsOpenPosMeasure]

theorem formSlope_nonneg (u : F) : ∀ᵐ x ∂μ, 0 ≤ h.formSlope d u x := by
  obtain ⟨v,l⟩ := h.coreLift_seq u
  have j := ((h.formSlope_lipschitz d).continuous.tendsto u).comp l
  obtain ⟨k,_,e⟩ := (tendstoInMeasure_of_tendsto_Lp j).exists_seq_tendsto_ae
  filter_upwards [e,ae_all_iff.mpr (fun n => h.slopeCore_ae (v n))] with x hx he
  apply ge_of_tendsto hx
  filter_upwards with n
  change 0 ≤ h.formSlope d (h.coreLift (v (k n))) x
  rw [h.formSlope_core,he]
  exact Real.sqrt_nonneg _

theorem formSlope_rep (e : ⇑(D.j a) =ᵐ[μ] f) :
    ⇑(h.formSlope d a) =ᵐ[μ] fun x => Real.sqrt (h.localGamma d f x) := by
  filter_upwards [h.formSlope_nonneg d a,h.localGamma_global d e] with x hx he
  rw [he,formGamma,Real.sqrt_sq hx]

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ]
  [BorelSpace X] in
theorem heatLift_continuous (ht : 0 < t) : Continuous (fun v => h.heatLift v t) := by
  simp only [heatLift,← h.jet_one]
  exact h.unitLift.continuous.comp ((h.heatMap t).continuous.sub (h.jet_one_continuous ht))

namespace Kernel

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
include K in
theorem heatLift_rep (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f) :
    ⇑(D.j (h.heatLift (D.j a) t)) =ᵐ[μ] fun z => ∫ y, p t z y * f y ∂μ := by
  rw [h.j_heatLift _ ht]
  exact (K.heat_version ht _).trans (Eventually.of_forall fun z => (K.pair_eq ht z e).symm)

include K in
theorem slope_heat (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f) (x : X) :
    (∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (Real.sqrt (h.localGamma d f y)) ∂μ) =
      ENNReal.ofReal (inner ℝ (h.formSlope d a) (K.row t x)) := by
  have q := h.formSlope_rep d e
  have i := (K.mem ht x).integrable_mul ((Lp.memLp _).ae_eq q)
  erw [← K.pair_eq ht x q,ofReal_integral_eq_lintegral_ofReal i
    (Eventually.of_forall fun y => mul_nonneg (K.pos _ ht x y).le (Real.sqrt_nonneg _))]
  exact lintegral_congr_ae (Eventually.of_forall fun y => (ENNReal.ofReal_mul
    (K.pos _ ht x y).le).symm)

end Kernel
end
end LiYau.FormData.IsDirichlet
