/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeQuadraticGridEnergy
public import LeanPool.TwoHarmonicPrice.NativeQuadraticCharacterTaylor

/-! # Cancellation of the actual first and second spatial Taylor terms -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.Levy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → ℝ} {v : ℝ}

private theorem past_real_cancel {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → ℝ}
    (fi : Integrable f P) (fz : P[f | m] =ᵐ[P] 0) {b : Ω → ℂ} (bm : StronglyMeasurable[m] b)
    (bc : ∀ ω, ‖b ω‖ ≤ 1) {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫ ω in A, b ω * (f ω : ℂ) ∂P) = 0 := by
  let z (ω : Ω) : ℂ := f ω
  have zi : Integrable z P := fi.ofReal
  have z0 : P[z | m] =ᵐ[P] 0 := by
    have hh := Complex.ofRealCLM.comp_condExp_comm (m := m) fi
    filter_upwards [hh, fz] with ω h₁ h₂
    change P[z | m] ω = 0
    exact h₁.symm.trans (by simp [Function.comp_apply, h₂])
  have bz := condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℂ) hm bm zi 1 (ae_of_all P bc)
  have bzi : Integrable (fun ω => b ω * z ω) P :=
    zi.bdd_mul (bm.mono hm).aestronglyMeasurable (ae_of_all P bc)
  rw [← setIntegral_condExp hm bzi hA]
  have zz : P[fun ω => b ω * z ω | m] =ᵐ[P] 0 := by
    filter_upwards [bz, z0] with ω h₁ h₂
    change P[fun ω => b ω * z ω | m] ω = 0
    change _ = b ω * P[z | m] ω at h₁
    exact h₁.trans (by rw [h₂]; simp)
  exact (integral_congr_ae (ae_restrict_of_ae zz)).trans (by simp)

theorem phase_integrable (hU : Martingale U F P) (t : ℝ≥0) :
    Integrable (fun ω => phase (U t ω)) P := by
  have um := ((hU.stronglyMeasurable t).mono (F.le t)).measurable
  exact
    (integrable_const (1 : ℝ)).mono' (by unfold phase; fun_prop)
      (ae_of_all P fun ω => (norm_phase _).le)

/-- This is tested on every event in the actual left sigma algebra. -/
theorem phase_cell_bound (hU : Martingale U F P)
    (hQ : Martingale (fun r ω => (U r ω) ^ 2 - v * (r : ℝ)) F P) (hv : 0 ≤ v)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A)
    (h1 : v * ((t : ℝ) - (s : ℝ)) / 2 ≤ 1) (g : Ω → ℝ) (gm : Measurable g)
    (gb : ∀ ω, g ω ∈ Icc (0 : ℝ) 1) (hg : ∀ ω, min 1 |U t ω - U s ω| ≤ g ω) :
    ‖(∫ ω in A, phase (U t ω) ∂P) - (Real.exp (-(v*((t:ℝ)-(s:ℝ))/2)):ℂ) *
      (∫ ω in A, phase (U s ω) ∂P)‖ ≤
        4*(∫ ω, g ω*(U t ω-U s ω)^2 ∂P) + (v*((t:ℝ)-(s:ℝ))/2)^2 := by
  let c := v*((t:ℝ)-(s:ℝ))/2
  let d := U t - U s
  let q (ω : Ω) := d ω ^ 2 - v*((t:ℝ)-(s:ℝ))
  let b (ω : Ω) := phase (U s ω)
  let a : ℂ := Real.exp (-c)
  have ci : 0 ≤ c := div_nonneg (mul_nonneg hv (sub_nonneg.mpr hst)) (by norm_num)
  have h2 (r : ℝ≥0) := AppendixB.Path.native_martingale_memLp_two_of_square_compensator
    (B := fun r _ => v*(r:ℝ)) hU hQ (fun _ => integrable_const _) r
  have d2 : MemLp d 2 P := (h2 t).sub (h2 s)
  have di := d2.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have dz := AppendixB.Path.native_martingale_increment_condExp_zero hU hst
  have qi : Integrable q P := d2.integrable_sq.sub (integrable_const _)
  have qz : P[q | F s] =ᵐ[P] 0 := by
    have H := AppendixB.Path.native_martingale_increment_product_sub_compensator_condExp_zero
      (B := fun r _ => v*(r:ℝ)) hU hU h2 h2 (by simpa only [pow_two] using hQ) hst
    have eq : q = d*d - ((fun _ => v*(t:ℝ)) - fun _ => v*(s:ℝ)) := by
      funext ω; dsimp only [q, Pi.sub_apply, Pi.mul_apply]; ring
    rwa [eq]
  have bm : StronglyMeasurable[F s] b := by
    let : MeasurableSpace Ω := F s
    have um := (hU.stronglyMeasurable s).measurable
    apply Measurable.stronglyMeasurable
    unfold b phase
    fun_prop
  have bc : ∀ ω, ‖b ω‖ ≤ 1 := fun _ => (norm_phase _).le
  have bt := past_real_cancel (F.le s) di dz bm bc hA
  have bq := past_real_cancel (F.le s) qi qz bm bc hA
  let L (ω : Ω) := (b ω*(d ω:ℂ))*I - (b ω*(q ω:ℂ))*(1/2:ℂ)
  have Id : Integrable (fun ω => b ω*(d ω:ℂ)) P :=
    (di.ofReal (𝕜 := ℂ)).bdd_mul (bm.mono (F.le s)).aestronglyMeasurable (ae_of_all P bc)
  have Iq : Integrable (fun ω => b ω*(q ω:ℂ)) P :=
    (qi.ofReal (𝕜 := ℂ)).bdd_mul (bm.mono (F.le s)).aestronglyMeasurable (ae_of_all P bc)
  have Lint : Integrable L P := (Id.mul_const I).sub (Iq.mul_const (1/2))
  have Lz : (∫ ω in A, L ω ∂P) = 0 := by
    dsimp only [L]
    rw [integral_sub (Id.mul_const _).integrableOn (Iq.mul_const _).integrableOn,
      integral_mul_const, integral_mul_const, bt, bq]
    ring
  let R (ω : Ω) := phase (U t ω) - a*b ω - L ω
  have Rint : Integrable R P := ((phase_integrable hU t).sub ((phase_integrable hU s).const_mul
    a)).sub Lint
  have Rb (ω : Ω) : ‖R ω‖ ≤ 4*g ω*(d ω)^2 + c^2 := by
    have H : phase (U t ω) = b ω * phase (d ω) := by
      rw [← phase_add, show U s ω+d ω = U t ω by dsimp [d]; ring]
    have e : R ω = b ω * ((phase (d ω)-quadraticPhase (d ω)) + ((1-(c:ℂ))-a)) := by
      dsimp only [R, L]
      rw [H]
      dsimp only [quadraticPhase,q,c]
      push_cast
      ring
    have time : ‖(1-(c:ℂ))-a‖ ≤ c^2 := by
      rw [show (1-(c:ℂ))-a = (((1-c)-Real.exp (-c):ℝ):ℂ) by
        rw [ofReal_sub, ofReal_sub, ofReal_one], norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact negativeTime_remainder c ci h1
    rw [e, norm_mul, show ‖b ω‖ = 1 from norm_phase _, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((phase_remainder _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg ω) (by
        norm_num)) (sq_nonneg _))) time)
  have gi : Integrable (fun ω => g ω*(d ω)^2) P :=
    d2.integrable_sq.bdd_mul gm.aestronglyMeasurable (ae_of_all P fun ω => by
      rw [Real.norm_of_nonneg (gb ω).1]; exact (gb ω).2)
  have bigI : Integrable (fun ω => 4*(g ω*(d ω)^2)+c^2) P := (gi.const_mul 4).add
    (integrable_const _)
  have ident : (∫ ω in A, R ω ∂P) = (∫ ω in A, phase (U t ω) ∂P) - a*(∫ ω in A, b ω ∂P) := by
    dsimp only [R]
    erw [integral_sub ((phase_integrable hU t).sub ((phase_integrable hU s).const_mul
      a)).integrableOn Lint.integrableOn,
      integral_sub (phase_integrable hU t).integrableOn ((phase_integrable hU s).const_mul
        a).integrableOn,
      integral_const_mul, Lz, sub_zero]
  change ‖(∫ ω in A, phase (U t ω) ∂P) - a*(∫ ω in A, b ω ∂P)‖ ≤ _
  rw [← ident]
  calc
    _ ≤ ∫ ω in A, ‖R ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖R ω‖ ∂P := integral_mono_measure Measure.restrict_le_self (ae_of_all P fun _ =>
      norm_nonneg _) Rint.norm
    _ ≤ ∫ ω, 4*(g ω*(d ω)^2)+c^2 ∂P :=
      integral_mono Rint.norm bigI (fun ω => by simpa only [mul_assoc] using Rb ω)
    _ = _ := by
      rw [integral_add (gi.const_mul 4) (integrable_const _), integral_const_mul]; simp [c, d]

end C201.Levy
