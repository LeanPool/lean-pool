/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoPhysicalRows
public import Mathlib.Tactic

/-! Laplace transform of the positive-time convolution in a Brownian Dyson term. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

private noncomputable def laplaceDiscount (q t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-q * t))

private theorem measurable_laplaceDiscount (q : ℝ) : Measurable (laplaceDiscount q) := by
  unfold laplaceDiscount
  fun_prop

private theorem laplaceDiscount_add (q s t : ℝ) :
    laplaceDiscount q (s + t) = laplaceDiscount q s * laplaceDiscount q t := by
  unfold laplaceDiscount
  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- For nonnegative Borel spatial averages, the Laplace transform of an
ordered two-duration kernel separates the first duration from the remaining
one. Integrating the outer time on the line uses `s>0, s<t`, so only positive
times contribute. No continuity, integrability, or heat identity is needed. -/
theorem laplace_orderedTime_split (q : ℝ) (H : ℝ × ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ t : ℝ, ∫⁻ s in Ioi (0 : ℝ), if s < t then
      ENNReal.ofReal (Real.exp (-q * t)) * H (s, t - s) else 0) =
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * s)) *
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * u)) * H (s, u) := by
  let d := laplaceDiscount q
  let K (p : ℝ × ℝ) := if p.2 < p.1 then d p.1 * H (p.2, p.1 - p.2) else 0
  have hd : Measurable d := measurable_laplaceDiscount q
  have hK : Measurable K := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((hd.comp measurable_fst).mul (hH.comp (measurable_snd.prodMk
        (measurable_fst.sub measurable_snd))))
    measurable_const
  change (∫⁻ t, ∫⁻ s in Ioi (0 : ℝ), K (t, s)) =
    ∫⁻ s in Ioi (0 : ℝ), d s * ∫⁻ u in Ioi (0 : ℝ), d u * H (s, u)
  rw [lintegral_lintegral_swap (f := fun t s ↦ K (t, s)) hK.aemeasurable]
  apply lintegral_congr
  intro s
  let F (t : ℝ) := d t * H (s, t - s)
  have hF : Measurable F := hd.mul (hH.comp (measurable_const.prodMk (measurable_id.sub_const s)))
  have hm : Measurable (fun u : ℝ ↦ s + u) := measurable_id.const_add s
  have hp : (fun u : ℝ ↦ s + u) ⁻¹' Ioi s = Ioi 0 := by
    ext u
    change s < s + u ↔ 0 < u
    constructor <;> intro h <;> linarith
  have hmap : ((volume : Measure ℝ).restrict (Ioi 0)).map (fun u : ℝ ↦ s + u) =
      volume.restrict (Ioi s) := by
    rw [← hp, ← Measure.restrict_map hm measurableSet_Ioi, map_add_left_eq_self volume s]
  calc
    _ = ∫⁻ t in Ioi s, F t := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro t
      by_cases h : t ∈ Ioi s
      · simp [K, F, h, Set.mem_Ioi.mp h]
      · have h' : ¬ s < t := fun hlt ↦ h hlt
        simp [K, F, h, h']
    _ = ∫⁻ u in Ioi (0 : ℝ), F (s + u) := by
      rw [← hmap, lintegral_map hF hm]
    _ = ∫⁻ u in Ioi (0 : ℝ), d s * (d u * H (s, u)) := by
      apply lintegral_congr
      intro u
      change laplaceDiscount q (s + u) * H (s, s + u - s) = _
      rw [laplaceDiscount_add, add_sub_cancel_left, mul_assoc]
    _ = _ := lintegral_const_mul _ (hd.mul (hH.comp measurable_prodMk_left))

/-- One full Brownian Dyson step transforms into multiplication followed by the
discounted free resolvent kernel. `G` may be any nonnegative
measurable previous term, including an endpoint observable propagated by the
free heat law. -/
theorem laplace_dysonStep {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (K : ℝ × (X × X) → ℝ≥0∞) (hK : Measurable K) (a : X) (q : ℝ)
    (D : X → ℝ≥0∞) (hD : Measurable D) (G : ℝ × X → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ t : ℝ, ∫⁻ s in Ioi (0 : ℝ), if s < t then
      ENNReal.ofReal (Real.exp (-q * t)) *
        ∫⁻ y, (D y * G (t - s, y)) * K (s, (a, y)) ∂μ else 0) =
    ∫⁻ y, (D y * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * u)) * G (u, y)) *
      discountedHeatKernel K q (a, y) ∂μ := by
  let d := laplaceDiscount q
  let H (p : ℝ × ℝ) := ∫⁻ y, (D y * G (p.2, y)) * K (p.1, (a, y)) ∂μ
  have hd : Measurable d := measurable_laplaceDiscount q
  have hρ : Measurable (fun p : ℝ × X ↦ K (p.1, (a, p.2))) :=
    hK.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hJoint : Measurable (fun p : (ℝ × ℝ) × X ↦
      (D p.2 * G (p.1.2, p.2)) * K (p.1.1, (a, p.2))) :=
    ((hD.comp measurable_snd).mul (hG.comp (measurable_fst.snd.prodMk measurable_snd))).mul
      (hρ.comp (measurable_fst.fst.prodMk measurable_snd))
  have hH : Measurable H := hJoint.lintegral_prod_right' (ν := μ)
  rw [laplace_orderedTime_split q H hH]
  let Gq (y : X) := ∫⁻ u in Ioi (0 : ℝ), d u * G (u, y)
  have hGq : Measurable Gq := Measurable.lintegral_prod_left' ((hd.comp measurable_fst).mul hG)
  let W (y : X) := D y * Gq y
  have hW : Measurable W := hD.mul hGq
  change (∫⁻ s in Ioi (0 : ℝ), d s * ∫⁻ u in Ioi (0 : ℝ), d u * H (s, u)) =
    ∫⁻ y, W y * discountedHeatKernel K q (a, y) ∂μ
  rw [show (∫⁻ y, W y * discountedHeatKernel K q (a, y) ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ), d s * ∫⁻ y, W y * K (s, (a, y)) ∂μ from
        discountedHeatKernel_weighted_row hW hK q a]
  apply lintegral_congr
  intro s
  apply congrArg (fun v ↦ d s * v)
  let ρ (y : X) := K (s, (a, y))
  have hρs : Measurable ρ := hρ.comp (measurable_const.prodMk measurable_id)
  have hQ : Measurable (fun p : ℝ × X ↦ (D p.2 * ρ p.2) * (d p.1 * G p)) :=
    ((hD.mul hρs).comp measurable_snd).mul ((hd.comp measurable_fst).mul hG)
  calc
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y, (D y * ρ y) * (d u * G (u, y)) ∂μ := by
      apply lintegral_congr
      intro u
      change d u * (∫⁻ y, (D y * G (u, y)) * ρ y ∂μ) = _
      have hU : Measurable (fun y : X ↦ (D y * G (u, y)) * ρ y) :=
        (hD.mul (hG.comp measurable_prodMk_left)).mul hρs
      calc
        _ = ∫⁻ y, d u * ((D y * G (u, y)) * ρ y) ∂μ :=
          (lintegral_const_mul (μ := μ) (d u) hU).symm
        _ = _ := lintegral_congr fun y ↦ by ac_rfl
    _ = ∫⁻ y, (∫⁻ u in Ioi (0 : ℝ), (D y * ρ y) * (d u * G (u, y))) ∂μ :=
      lintegral_lintegral_swap (f := fun u y ↦ (D y * ρ y) * (d u * G (u, y))) hQ.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      have hY : Measurable (fun u : ℝ ↦ d u * G (u, y)) :=
        hd.mul (hG.comp (measurable_id.prodMk measurable_const))
      calc
        _ = (D y * ρ y) * Gq y :=
          lintegral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) (D y * ρ y) hY
        _ = (D y * Gq y) * ρ y := by ac_rfl

end C187.PassB
