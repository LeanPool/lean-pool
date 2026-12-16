/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Invol.Exchange
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! The sign reversal on success and the resulting cancellation bound (pl:5148–5160). -/

public section

namespace FPPCurvature

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

section Invol

variable {μ : Measure Ω} {J : ℕ} {G : ℕ → Set Ω} {σ : ℕ → Ω → Ω}

private theorem measurableSet_firstSuccess_lt
    (hG : ∀ j < J, MeasurableSet (G j)) :
    MeasurableSet {x | firstSuccess J G x < J} := by
  have hset : {x | firstSuccess J G x < J} = ⋃ j : Fin J, G (j : ℕ) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, firstSuccess_lt_iff]
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ => ⟨j, j.isLt, hx⟩⟩
  rw [hset]
  exact MeasurableSet.iUnion fun j => hG j j.isLt

/-- Cancellation by the first-success exchange (pl:5148–5160). If the exchange at the first
success reverses the sign of `Z`, then the integral of `Z g` over `{j_* < J}` is half the
integral of `Z (g − g ∘ Φ)` over that set. A weight `W ≥ |Z|` gives the bound
`½ ∫ W |g − g ∘ Φ|` over the same set. -/
theorem abs_setIntegral_firstSuccess_lt_le
    (hσ : ∀ j < J, MeasurePreserving (σ j) μ μ)
    (_hinv : ∀ j < J, ∀ᵐ x ∂μ, σ j (σ j x) = x)
    (hG : ∀ j < J, MeasurableSet (G j))
    (hself : ∀ j < J, ∀ᵐ x ∂μ, (σ j x ∈ G j ↔ x ∈ G j))
    (hearlier : ∀ i j, i < j → j < J → ∀ᵐ x ∂μ, (σ j x ∈ G i ↔ x ∈ G i))
    {Z W g : Ω → ℝ} (hZ : AEStronglyMeasurable Z μ) (hW : Integrable W μ)
    (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) (hZW : ∀ᵐ x ∂μ, |Z x| ≤ W x)
    (hanti : ∀ j < J, ∀ᵐ x ∂μ, x ∈ G j → Z (σ j x) = -Z x) :
    |∫ x in {x | firstSuccess J G x < J}, Z x * g x ∂μ| ≤
      (1 / 2 : ℝ) * ∫ x in {x | firstSuccess J G x < J},
        W x * |g x - g (firstSuccessMap J G σ x)| ∂μ := by
  let S := {x | firstSuccess J G x < J}
  let Φ := firstSuccessMap J G σ
  let gΦ := g ∘ Φ
  have hS : MeasurableSet S := measurableSet_firstSuccess_lt hG
  have hΦ : MeasurePreserving Φ μ μ :=
    measurePreserving_firstSuccessMap hσ hG hself hearlier
  have hpre : Φ ⁻¹' S =ᵐ[μ] S := by
    filter_upwards [ae_firstSuccess_firstSuccessMap hσ hG hself hearlier] with x hx
    change firstSuccess J G (Φ x) < J ↔ firstSuccess J G x < J
    rw [show firstSuccess J G (Φ x) = firstSuccess J G x from hx]
  have hmap : (μ.restrict S).map Φ = μ.restrict S := by
    calc
      (μ.restrict S).map Φ = (μ.restrict (Φ ⁻¹' S)).map Φ := by
        rw [Measure.restrict_congr_set hpre]
      _ = μ.restrict S := by rw [← Measure.restrict_map hΦ.measurable hS, hΦ.map_eq]
  have hflip : ∀ᵐ x ∂μ.restrict S, Z (Φ x) = -Z x := by
    have hall : ∀ᵐ x ∂μ, ∀ j : Fin J, x ∈ G (j : ℕ) → Z (σ j x) = -Z x :=
      ae_all_iff.mpr fun j => hanti j j.isLt
    apply (ae_restrict_iff' hS).2
    filter_upwards [hall] with x hx hj
    change firstSuccess J G x < J at hj
    have hxG := ((firstSuccess_eq_iff (G := G) (x := x) hj).1 rfl).1
    change Z (firstSuccessMap J G σ x) = -Z x
    rw [firstSuccessMap, ite_eq_left hj]
    exact hx ⟨firstSuccess J G x, hj⟩ hxG
  have hZint : Integrable Z μ :=
    hW.mono' hZ (by simpa only [Real.norm_eq_abs] using hZW)
  have hgΦ : Measurable gΦ := hg.comp hΦ.measurable
  have hZg : Integrable (fun x => Z x * g x) (μ.restrict S) :=
    (hZint.mul_bdd hg.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs (g x)).trans_le (hg1 x))).restrict
  have hZgΦ : Integrable (fun x => Z x * gΦ x) (μ.restrict S) :=
    (hZint.mul_bdd hgΦ.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs (gΦ x)).trans_le (hg1 (Φ x)))).restrict
  have hcancel : (∫ x in S, Z x * g x ∂μ) = -(∫ x in S, Z x * gΦ x ∂μ) := by
    have hmeas : AEStronglyMeasurable (fun x => Z x * g x) ((μ.restrict S).map Φ) := by
      rw [hmap]
      exact hZg.aestronglyMeasurable
    calc
      (∫ x in S, Z x * g x ∂μ) = ∫ x, Z x * g x ∂(μ.restrict S).map Φ := by rw [hmap]
      _ = ∫ x in S, Z (Φ x) * gΦ x ∂μ := integral_map hΦ.measurable.aemeasurable hmeas
      _ = ∫ x in S, -(Z x * gΦ x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hflip] with x hx
        rw [hx, neg_mul]
      _ = -(∫ x in S, Z x * gΦ x ∂μ) := integral_neg _
  have htwo : (∫ x in S, Z x * (g x - gΦ x) ∂μ) = 2 * (∫ x in S, Z x * g x ∂μ) := by
    simp only [mul_sub]
    rw [integral_sub hZg hZgΦ, sub_eq_add_neg, ← hcancel]
    ring
  have hdiff (x : Ω) : |g x - gΦ x| ≤ 2 := by
    calc
      |g x - gΦ x| ≤ |g x| + |gΦ x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hg1 x) (hg1 (Φ x))
      _ = 2 := one_add_one_eq_two
  have hdiff_meas : Measurable (fun x => g x - gΦ x) := hg.sub hgΦ
  have hWdiff : Integrable (fun x => W x * |g x - gΦ x|) (μ.restrict S) := by
    have habs : Measurable (fun x => |g x - gΦ x|) :=
      continuous_abs.measurable.comp hdiff_meas
    exact (hW.mul_bdd habs.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hdiff x)).restrict
  have hZdiff : Integrable (fun x => Z x * (g x - gΦ x)) (μ.restrict S) :=
    (hZint.mul_bdd hdiff_meas.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hdiff x))).restrict
  have hbound :
      (∫ x in S, |Z x * (g x - gΦ x)| ∂μ) ≤ ∫ x in S, W x * |g x - gΦ x| ∂μ := by
    apply integral_mono_ae hZdiff.abs hWdiff
    filter_upwards [ae_mono Measure.restrict_le_self hZW] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  calc
    |∫ x in S, Z x * g x ∂μ| = (1 / 2 : ℝ) * |∫ x in S, Z x * (g x - gΦ x) ∂μ| := by
      rw [htwo, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)]
      ring
    _ ≤ (1 / 2 : ℝ) * ∫ x in S, W x * |g x - gΦ x| ∂μ :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hbound) (by positivity)

end Invol

end FPPCurvature
