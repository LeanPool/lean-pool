/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two exact scale/height facts for a compact convex finite-mesh hypograph.
Unlike a smooth boundary-function calculation, these estimates use its actual
closed set, floor and Euclidean measure, and so survive arbitrary boundary values. -/
public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Pointwise ENNReal
namespace C181Broader
/-- The vertical rescaling by `s ^ (d + 1)` used to compare roof volumes. -/
@[expose] def eq10Stretch {d : ℕ} (s : ℝ) (z : (Fin d → ℝ) × ℝ) : (Fin d → ℝ) × ℝ :=
  (z.1, z.2 / s^(d + 1))

theorem eq10Stretch_exact_mass {d : ℕ} {s : ℝ} (hs : 0 < s)
    (H : Set ((Fin d → ℝ) × ℝ)) :
    (volume (eq10Stretch s '' H)).toReal = (volume H).toReal / s^(d + 1) := by
  change (volume ((fun z : (Fin d → ℝ) × ℝ => (z.1, z.2 / s^(d + 1))) '' H)).toReal = _
  let k := (s^(d + 1))⁻¹
  let D : ((Fin d → ℝ) × ℝ) →ₗ[ℝ] ((Fin d → ℝ) × ℝ) :=
    (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).prodMap
      (k • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have scale : ⇑D = fun z => (z.1, z.2 / s^(d + 1)) := by
    funext z
    simp only [D, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply,
      smul_eq_mul, k, div_eq_inv_mul]
  have detD : LinearMap.det D = k := by
    simp only [D, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_ring,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  have k0 : 0 ≤ k := inv_nonneg.mpr (pow_nonneg hs.le _)
  let _ : (volume : Measure ((Fin d → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← scale, Measure.addHaar_image_linearMap, detD, abs_of_nonneg k0,
    ENNReal.toReal_ofReal_mul _ _ k0]
  dsimp only [k]
  ring

/-- Write T for twice actual unscaled volume divided by s^(d+1). The native
half-scale midplane prism bounds the stretched vertical coordinate by 2^d T / |F|. -/
theorem eq10Stretch_height {d : ℕ} {s : ℝ} (hs : 0 < s)
    {H : Set ((Fin d → ℝ) × ℝ)} {F : Set (Fin d → ℝ)}
    (kH : IsCompact H) (cH : Convex ℝ H)
    (hF : IsCompact F) (hiF : (interior F).Nonempty)
    (low : H ⊆ F ×ˢ Ici (0 : ℝ)) (floor : ∀ q ∈ F, (q, (0 : ℝ)) ∈ H) :
    eq10Stretch s '' H ⊆ F ×ˢ Icc 0 ((2 : ℝ)^d * (2 * (volume H).toReal / s^(d + 1)) / (volume
      F).toReal)
      := by
  have f0 : 0 < (volume F).toReal :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hiF).ne' hF.measure_ne_top
  have sp : 0 < s^(d + 1) := pow_pos hs _
  rintro _ ⟨⟨p, z⟩, hz, rfl⟩
  change (p, z / s^(d + 1)) ∈ _
  have hp : p ∈ F := (low hz).1
  have z0 : 0 ≤ z := (low hz).2
  refine ⟨hp, div_nonneg z0 sp.le, ?_⟩
  let B := AffineMap.homothety p (1 / 2 : ℝ) '' F
  have prism : B ×ˢ Icc (0 : ℝ) (z / 2) ⊆ H := by
    rintro ⟨_, t⟩ ⟨⟨q, hq, rfl⟩, ti⟩
    let m := AffineMap.homothety p (1 / 2 : ℝ) q
    change (m, t) ∈ H
    have mid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = m := by
      dsimp only [m]
      rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module,
        show (1 : ℝ)-1 / 2=1 / 2 by norm_num]
    have bot : (m, (0 : ℝ)) ∈ H := by
      simpa only [Prod.smul_mk, Prod.mk_add_mk, mid, smul_zero, add_zero] using
        cH (floor p hp) (floor q hq) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2=1)
    have top : (m, z / 2) ∈ H := by
      have h := cH hz (floor q hq) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2=1)
      simpa only [Prod.smul_mk, Prod.mk_add_mk, mid, smul_zero, add_zero, smul_eq_mul, mul_zero,
        show (1 / 2 : ℝ) * z=z / 2 by ring] using h
    by_cases zz : z=0
    · have tZ : t=0 := by have h := ti.2; rw [zz, zero_div] at h; exact le_antisymm h ti.1
      exact tZ ▸ bot
    · have halfp : 0 < z / 2 := half_pos (lt_of_le_of_ne z0 (Ne.symm zz))
      let a := t / (z / 2)
      have a0 : 0 ≤ a := div_nonneg ti.1 halfp.le
      have a1 : a ≤ 1 := (div_le_one halfp).2 ti.2
      have addA : 1-a + a=1 := by ring
      have mA : (1-a) • m + a • m=m := Convex.combo_self addA m
      have tA : (1-a) * 0 + a * (z / 2)=t := by
        rw [mul_zero, zero_add]
        exact div_mul_cancel₀ t halfp.ne'
      simpa only [Prod.smul_mk, Prod.mk_add_mk, mA, smul_eq_mul, tA] using
        cH bot top (sub_nonneg.mpr a1) a0 addA
  have pv : (volume (B ×ˢ Icc (0 : ℝ) (z / 2))).toReal =
      ((1 / 2 : ℝ)^d) * (volume F).toReal * (z / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    dsimp only [B]
    rw [Measure.addHaar_image_homothety, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _), Real.volume_Icc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _),
      ENNReal.toReal_ofReal (div_nonneg z0 (by norm_num : (0 : ℝ) ≤ 2))]
  have lv := ENNReal.toReal_mono (kH.measure_ne_top (μ := volume)) (measure_mono prism)
  rw [pv] at lv
  apply (le_div_iff₀ f0).2
  calc
    (z / s^(d + 1)) * (volume F).toReal =
        (((1 / 2 : ℝ)^d) * (volume F).toReal * (z / 2)) * ((2 : ℝ)^(d + 1) / s^(d + 1)) := by
      rw [one_div_pow, pow_succ (2 : ℝ) d]
      field_simp [hs.ne', pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
    _ ≤ (volume H).toReal * ((2 : ℝ)^(d + 1) / s^(d + 1)) :=
      mul_le_mul_of_nonneg_right lv (by positivity)
    _ = _ := by rw [pow_succ (2 : ℝ) d]; ring

end C181Broader
