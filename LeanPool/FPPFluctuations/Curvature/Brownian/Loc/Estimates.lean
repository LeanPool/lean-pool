/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Crossing
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Minimum
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Probability estimates for minima controlled by simultaneous coercivity events. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPCurvature

theorem loc_window_good_event {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure Ω') [IsProbabilityMeasure ρ]
    (K : Ω → ℤ → ℝ) (Z : Ω → ℝ) (B : Ω' → ℤ → ℝ) (H : ℤ → ℝ) (W x : ℝ)
    {A L C d a : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hC : 0 < C) (hd : 0 < d)
    (ha : 1 ≤ a) (hW : 0 < W) (hx : |x| ≤ 2)
    (hH₀ : ∀ i, 1 ≤ H i) (hH : ∀ i, H i ≤ L * (2 + |(i : ℝ)| / W))
    (hZ₀ : ∀ ω, 0 ≤ Z ω) (hKₘ : Measurable fun ω => K ω 0) (hZₘ : Measurable Z)
    (E : Set Ω') (hE : MeasurableSet E)
    (hB : ∀ ω, ω ∉ E → ∀ i, |B ω i| ≤ (a + |(i : ℝ)| / W + 1) ^ (3 / 4 : ℝ))
    (hlo : ∀ᵐ ω ∂P, ∀ i : ℤ,
      let D := d * (C * (1 + L ^ (1 / (C + 1)) / (1 / (C + 1))) ^ C)
      (D + 4) * (|(i : ℝ)| / W) - A - d * (C * (Z ω + Real.log (H i)) ^ C) ≤ K ω i) :
    let D := d * (C * (1 + L ^ (1 / (C + 1)) / (1 / (C + 1))) ^ C)
    let G := fun (z : Ω × Ω') (i : ℤ) => K z.1 i - x * ((i : ℝ) / W) + B z.2 i
    ∃ Bad : Set (Ω × Ω'),
      (P.prod ρ) Bad ≤ P {ω | a ^ (1 / (C + 1)) < |K ω 0|} +
        P {ω | a ^ (1 / (C + 1)) < Z ω} + ρ E ∧
      ∀ᵐ z ∂(P.prod ρ), z ∉ Bad →
        |K z.1 0| ≤ (A + 3 * D + 3) * a ∧
        ∀ i : ℤ, |(i : ℝ)| / W - (A + 3 * D + 3) * a ≤ G z i := by
  let δ : ℝ := 1 / (C + 1)
  let D := d * (C * (1 + L ^ δ / δ) ^ C)
  let I := {ω | a ^ δ < |K ω 0|}
  let J := {ω | a ^ δ < Z ω}
  have hI : MeasurableSet I := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    hKₘ)
  have hJ : MeasurableSet J := measurableSet_lt measurable_const hZₘ
  have hp₁ : MeasurePreserving Prod.fst (P.prod ρ) P := measurePreserving_fst
  have hp₂ : MeasurePreserving Prod.snd (P.prod ρ) ρ := measurePreserving_snd
  refine ⟨(Prod.fst ⁻¹' I ∪ Prod.fst ⁻¹' J) ∪ Prod.snd ⁻¹' E, ?_, ?_⟩
  · refine (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _ |>.trans_eq ?_)
    rw [hp₁.measure_preimage hI.nullMeasurableSet, hp₁.measure_preimage hJ.nullMeasurableSet,
      hp₂.measure_preimage hE.nullMeasurableSet]
  filter_upwards [hp₁.quasiMeasurePreserving.ae hlo] with z hz hbad
  have hD : 0 ≤ D := by dsimp [D, δ]; positivity
  have hδ : δ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hZ : Z z.1 ≤ a ^ δ := le_of_not_gt fun h => hbad (Or.inl (Or.inr h))
  have hK : |K z.1 0| ≤ a ^ δ := le_of_not_gt fun h => hbad (Or.inl (Or.inl h))
  have hB' := hB z.2 (fun h => hbad (Or.inr h))
  have hKa : |K z.1 0| ≤ a := hK.trans
    ((Real.rpow_le_rpow_of_exponent_le ha hδ).trans_eq (Real.rpow_one a))
  have hDa : a ≤ (A + 3 * D + 3) * a := by
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨hKa.trans hDa, fun i => ?_⟩
  let y := |(i : ℝ)| / W
  have hy : 0 ≤ y := div_nonneg (abs_nonneg _) hW.le
  have hpen := mul_le_mul_of_nonneg_left
    (loc_penalty_le hC hL ha hy (hZ₀ _) hZ (hH₀ i)
      ((hH i).trans (mul_le_mul_of_nonneg_left (by dsimp [y]; linarith) hL.le))) hd.le
  have hpen' : d * (C * (Z z.1 + Real.log (H i)) ^ C) ≤ D * (a + y + 2) := by
    simpa only [D, δ, mul_assoc] using hpen
  have hX : x * ((i : ℝ) / W) ≤ 2 * y := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hW]
    exact mul_le_mul_of_nonneg_right hx hy
  have hy' : 1 ≤ a + y + 1 := by linarith
  have hB'' : - (a + y + 1) ≤ B z.2 i := by
    apply (abs_le.mp _).1
    exact (hB' i).trans ((Real.rpow_le_rpow_of_exponent_le hy' (by norm_num)).trans_eq
      (Real.rpow_one _))
  have hza := hz i
  change (D + 4) * y - A - d * (C * (Z z.1 + Real.log (H i)) ^ C) ≤ K z.1 i at hza
  change y - (A + 3 * D + 3) * a ≤ K z.1 i - x * ((i : ℝ) / W) + B z.2 i
  nlinarith only [hpen', hX, hB'', hza, mul_nonneg hA (sub_nonneg.mpr ha),
    mul_nonneg hD (sub_nonneg.mpr ha), ha]

theorem loc_window_moments {A c θ D r : ℝ} (hA : 0 < A) (hc : 0 < c) (hθ : 0 < θ)
    (hD : 0 < D) (hr : 0 < r) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (f : Ω → ℤ → ℝ) (W : ℝ) (_hW : 0 < W) (_hm : ∀ i, Measurable fun z => f z i),
      (∀ a : ℝ, 1 ≤ a → ∃ E : Set Ω, P E ≤ ENNReal.ofReal (A * Real.exp (-(c * a ^ θ))) ∧
        ∀ᵐ z ∂P, z ∉ E → |f z 0| ≤ D * a ∧ ∀ i : ℤ, |(i : ℝ)| / W - D * a ≤ f z i) →
      let V := fun S : ℝ => fun z => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ S * W}, f z i
      ∀ R : ℝ, 1 ≤ R →
        Integrable (fun z => |V R z| ^ r) P ∧ ∫ z, |V R z| ^ r ∂P ≤ C ∧
        ∀ R' : ℝ, R ≤ R' →
          ∫ z, |V R' z - V R z| ^ r ∂P ≤ C * Real.exp (-(b * R ^ θ)) ∧
          P {z | V R' z < V R z} ≤ ENNReal.ofReal (C * Real.exp (-(b * R ^ θ))) := by
  let U := 2 * D
  let b := c / (2 * U ^ θ)
  let S := max A 1 * Real.exp c
  have hb : 0 < b := by dsimp [b, U]; positivity
  have hS : 0 < S := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (Real.exp_pos _)
  obtain ⟨M, hM, hmom⟩ := loc_moment_of_tail hb hθ hr
  let C := S * (1 + M)
  have hC : 0 < C := by dsimp [C]; positivity
  have hSC : S ≤ C := le_mul_of_one_le_right hS.le (by linarith)
  have hSMC : S * M ≤ C := mul_le_mul_of_nonneg_left (by linarith) hS.le
  refine ⟨C, b, hC, hb, ?_⟩
  intro Ω _ P _ f W hW hm hgood V R hR
  have hR₀ : 0 ≤ R := by linarith
  have hVm (R : ℝ) := loc_measurable_grid_minimum f hm (R * W)
  have htV (a : ℝ) (ha : 1 ≤ a) (u : ℝ) (hu : 0 ≤ u) (hor : U * a ≤ u ∨ U * a ≤ 0) :
      P {z | u < |V R z|} ≤ ENNReal.ofReal (A * Real.exp (-(c * a ^ θ))) := by
    obtain ⟨E, hE, hgood'⟩ := hgood a ha
    refine (measure_mono_ae ?_).trans hE
    filter_upwards [hgood'] with z hz hz'
    by_contra he
    obtain ⟨h, _, _⟩ := loc_grid_minimum_bounds (f z) hW hR₀ le_rfl (hz he).1 (hz he).2
    have hlu : D * a ≤ u := by rcases hor with h | h <;> dsimp [U] at h <;> linarith
    exact (not_lt_of_ge (h.trans hlu)) hz'
  have htV' := loc_tail_split P hA.le hc hθ (show 0 < U by dsimp [U]; positivity)
    (R := 0) le_rfl htV
  have htV'' : ∀ u : ℝ, 0 ≤ u → P {z | u < |V R z|} ≤ ENNReal.ofReal (S * Real.exp (-(b * u ^ θ)))
    := by
    intro u hu
    simpa only [S, b, Real.zero_rpow hθ.ne', mul_zero, neg_zero, Real.exp_zero, mul_one]
      using htV' u hu
  obtain ⟨hVi, hVb⟩ := hmom P (V R) (hVm R) S hS.le htV''
  refine ⟨hVi, hVb.trans hSMC, fun R' hRR' => ?_⟩
  let Δ := fun z => V R' z - V R z
  have htΔ (a : ℝ) (ha : 1 ≤ a) (u : ℝ) (hu : 0 ≤ u) (hor : U * a ≤ u ∨ U * a ≤ R) :
      P {z | u < |Δ z|} ≤ ENNReal.ofReal (A * Real.exp (-(c * a ^ θ))) := by
    obtain ⟨E, hE, hgood'⟩ := hgood a ha
    refine (measure_mono_ae ?_).trans hE
    filter_upwards [hgood'] with z hz hz'
    by_contra he
    obtain ⟨_, hsz, heq⟩ := loc_grid_minimum_bounds (f z) hW hR₀ hRR' (hz he).1 (hz he).2
    rcases hor with h | h
    · exact (not_lt_of_ge (hsz.trans (by dsimp [U] at h; linarith))) hz'
    · have h' := heq (by dsimp [U] at h; linarith)
      change u < |Δ z| at hz'
      have hzero : Δ z = 0 := sub_eq_zero.mpr h'
      rw [hzero, abs_zero] at hz'
      exact hu.not_gt hz'
  have ht := loc_tail_split P hA.le hc hθ (show 0 < U by dsimp [U]; positivity) hR₀ htΔ
  let Q := Real.exp (-(b * R ^ θ))
  have hQ : 0 ≤ Q := (Real.exp_pos _).le
  obtain ⟨_, hdiff⟩ := hmom P Δ ((hVm R').sub (hVm R)) (S * Q) (mul_nonneg hS.le hQ) ht
  refine ⟨hdiff.trans ?_, ?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hSMC hQ
  · refine (measure_mono ?_).trans ((ht 0 le_rfl).trans ?_)
    · intro z hz
      change V R' z < V R z at hz
      change 0 < |V R' z - V R z|
      exact abs_pos.mpr (sub_ne_zero.mpr hz.ne)
    · rw [Real.zero_rpow hθ.ne', mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hSC hQ)

end FPPCurvature
