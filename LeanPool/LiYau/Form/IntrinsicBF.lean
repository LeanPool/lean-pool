/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicB
public import LeanPool.LiYau.Form.SlopeHeat

/-! # Theorem B(b) for arbitrary form elements by L² continuity of the slope -/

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
variable {A Λ δ : ℝ} {a : F}

include K m in
theorem gradient_domain (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (Real.sqrt (h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal (CBmain A δ (thetaA A) * Real.exp (CBmain A δ (thetaA A) * (Λ*t))) *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (Real.sqrt (h.localGamma d f y)) ∂μ := by
  let C := ENNReal.ofReal (CBmain A δ (thetaA A) * Real.exp (CBmain A δ (thetaA A) * (Λ*t)))
  let P := fun u : F => h.heatLift (D.j u) t
  have c : Continuous P := (h.heatLift_continuous ht).comp D.j.continuous
  obtain ⟨v,l⟩ := h.coreLift_seq a
  let u := fun n => h.coreLift (v n)
  have i (n : ℕ) : ∀ᵐ x ∂μ, ENNReal.ofReal (h.formSlope d (P (u n)) x) ≤
      C * ENNReal.ofReal (inner ℝ (h.formSlope d (u n)) (K.row t x)) := by
    obtain ⟨b,hb⟩ := (v n).val.hasCompactSupport.exists_bound_of_continuous (v n).val.continuous
    have j := h.coreLift_ae (v n)
    have q := K.gradient_bounded h d m hA hΛ hδ L ht (v n).val.continuous.measurable
      (.of_global j) (M := b) hb
    filter_upwards [q,h.formSlope_rep d (K.heatLift_rep h ht j)] with x hx he
    erw [K.slope_heat h d ht j x] at hx
    exact (congrArg ENNReal.ofReal he).le.trans hx
  have s := (h.formSlope_lipschitz d).continuous
  have r : Tendsto (fun n => h.formSlope d (P (u n))) atTop (𝓝 (h.formSlope d (P a))) :=
    (s.tendsto _).comp ((c.tendsto a).comp l)
  obtain ⟨k,hk,y⟩ := (tendstoInMeasure_of_tendsto_Lp r).exists_seq_tendsto_ae
  filter_upwards [y,ae_all_iff.mpr i,h.formSlope_rep d (K.heatLift_rep h ht e)] with x hx hj he
  rw [← he,K.slope_heat h d ht e x]
  have z := ((s.tendsto a).comp (l.comp hk.tendsto_atTop)).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := K.row t x))
  have g := ((ENNReal.continuous_const_mul (a := C) ENNReal.ofReal_ne_top).tendsto _).comp
    (ENNReal.tendsto_ofReal z)
  exact le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal hx) g
    (Eventually.of_forall fun n => hj (k n))

end Kernel
end
end LiYau.FormData.IsDirichlet
