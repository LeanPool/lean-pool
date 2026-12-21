/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure

/-!
Projecting away the singleton observation tag gives Lebesgue measure on the
strict upper half-line. Positive rescaling transports its finite products
with the inverse Jacobian in each coordinate.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem map_snd_onePoint (b : ℝ) :
    (fredholmMeasure (fun _ : Fin 1 => b)).map Prod.snd = volume.restrict (Ioi b) := by
  have hcount : (Measure.count : Measure (Fin 1)) univ = 1 := by
    simp [Measure.count_univ]
  rw [fredholmMeasure]
  change ((Measure.count.prod volume).restrict (Prod.snd ⁻¹' Ioi b)).map Prod.snd = _
  rw [← Measure.restrict_map measurable_snd measurableSet_Ioi, Measure.map_snd_prod,
    hcount, one_smul]

private theorem map_mul_halfLine (b a : ℝ) (ha : 0 < a) :
    (volume.restrict (Ioi b)).map (a * ·) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ioi (b * a)) := by
  have hpre : (a * ·) ⁻¹' Ioi (b * a) = Ioi b := by
    rw [Set.preimage_const_mul_Ioi₀ _ ha, mul_div_cancel_right₀ _ ha.ne']
  rw [← hpre, ← Measure.restrict_map (measurable_const_mul a) measurableSet_Ioi,
    Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), Measure.restrict_smul]

private theorem map_scale_onePoint (b a : ℝ) (ha : 0 < a) :
    (fredholmMeasure (fun _ : Fin 1 => b)).map (fun z => a * z.2) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ioi (b * a)) := by
  change (fredholmMeasure (fun _ : Fin 1 => b)).map ((a * ·) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_const_mul a) measurable_snd, map_snd_onePoint,
    map_mul_halfLine b a ha]

private theorem sigmaFinite_scaled_halfLine (c s : ℝ) :
    SigmaFinite (ENNReal.ofReal c • volume.restrict (Ioi s)) := by
  rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  change SigmaFinite ((ENNReal.ofReal c).toNNReal • volume.restrict (Ioi s))
  infer_instance

/-- The order-`n` tuple change of variables, including the empty product at order zero. -/
theorem mqrScale_map_tuple (b a : ℝ) (ha : 0 < a) (n : ℕ) :
    (fredholmMinorMeasure (fun _ : Fin 1 => b) n).map
        (fun z i => a * (z i).2) =
      (ENNReal.ofReal a⁻¹) ^ n • Measure.pi (fun _ : Fin n =>
        volume.restrict (Ioi (b * a))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (b * a))
  let c : ℝ≥0∞ := ENNReal.ofReal a⁻¹
  let ν := fredholmMeasure (fun _ : Fin 1 => b)
  let f : Fin 1 × ℝ → ℝ := fun z => a * z.2
  have hf : Measurable f := (measurable_const_mul a).comp measurable_snd
  have hmap : ν.map f = c • μ := map_scale_onePoint b a ha
  have : SigmaFinite (c • μ) := sigmaFinite_scaled_halfLine a⁻¹ (b * a)
  have hσ : ∀ _ : Fin n, SigmaFinite (ν.map f) := fun _ => hmap ▸ ‹SigmaFinite (c • μ)›
  change (Measure.pi (fun _ : Fin n => ν)).map (fun z i => f (z i)) =
    c ^ n • Measure.pi (fun _ : Fin n => μ)
  rw [Measure.pi_map_pi (hμ := hσ) (fun _ => hf.aemeasurable)]
  simp only [hmap]
  apply Measure.pi_eq
  intro s _hs
  rw [smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end KPZDirectedLandscape.Airy

end
