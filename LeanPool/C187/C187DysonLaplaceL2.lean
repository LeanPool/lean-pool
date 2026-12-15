/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DysonLaplacePath
public import LeanPool.C187.C187FreeMixedGreenKernel

/-! Pointwise and spatial integrability of the actual bounded-potential Laplace transform. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "cfgVolume" => (volume : Measure X)

attribute [local irreducible] configFreeResolventKernel configDysonLaplace
  configTerminalOccupationLaplace

private theorem lintegral_weighted_configGreen_eq {q : ℝ} (hq : 0 < q)
    {W : X → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ x, ∫⁻ y, W y * configFreeResolventKernel q (x, y) ∂cfgVolume ∂cfgVolume) =
      (∫⁻ y, W y ∂cfgVolume) * ENNReal.ofReal q⁻¹ := by
  let K (z : X × X) := W z.2 * configFreeResolventKernel q z
  have hK : Measurable K :=
    (hW.comp measurable_snd).mul (measurable_configFreeResolventKernel L q)
  calc
    _ = ∫⁻ z, K z ∂(Measure.prod cfgVolume cfgVolume) :=
      (lintegral_prod K hK.aemeasurable).symm
    _ = ∫⁻ y, ∫⁻ x, K (x, y) ∂cfgVolume ∂cfgVolume :=
      lintegral_prod_symm K hK.aemeasurable
    _ = ∫⁻ y, W y * ENNReal.ofReal q⁻¹ ∂cfgVolume := by
      apply lintegral_congr
      intro y
      have hrow : Measurable (fun x : X => configFreeResolventKernel q (y, x)) :=
        (measurable_configFreeResolventKernel L q).comp (measurable_const.prodMk measurable_id)
      calc
        _ = ∫⁻ x, W y * configFreeResolventKernel q (y, x) ∂cfgVolume :=
          lintegral_congr fun x => congrArg (W y * ·) (configFreeResolventKernel_symmetric q x y)
        _ = _ := by
          rw [lintegral_const_mul _ hrow, lintegral_configFreeResolventKernel_row hq]
    _ = _ := lintegral_mul_const _ hW

private theorem configGreen_apply_le {q : ℝ} (hq : 0 < q)
    {W : X → ℝ≥0∞} {C : ℝ≥0∞} (hW : ∀ y, W y ≤ C) (x : X) :
    (∫⁻ y, W y * configFreeResolventKernel q (x, y) ∂cfgVolume) ≤ C * ENNReal.ofReal q⁻¹ := by
  have hrow : Measurable (fun y : X => configFreeResolventKernel q (x, y)) :=
    (measurable_configFreeResolventKernel L q).comp (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ∫⁻ y, C * configFreeResolventKernel q (x, y) ∂cfgVolume :=
      lintegral_mono fun y => mul_le_mul' (hW y) le_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hrow, lintegral_configFreeResolventKernel_row hq]

/-- The physical Green row and column masses give the same geometric factor
for pointwise and integrated native Dyson coefficients. -/
theorem configDysonLaplace_coeff_bounds {D F : X → ℝ≥0∞}
    (hD : Measurable D) (hF : Measurable F) {M B : ℝ≥0∞}
    (hDle : ∀ x, D x ≤ M) (hFle : ∀ x, F x ≤ B) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    let c := ENNReal.ofReal q⁻¹
    let r := M * c
    (∀ x, configDysonLaplace D F q n x ≤ (B * c) * r ^ n) ∧
      (∫⁻ x, configDysonLaplace D F q n x ∂cfgVolume) ≤
        ((∫⁻ x, F x ∂cfgVolume) * c) * r ^ n := by
  let c := ENNReal.ofReal q⁻¹
  let r := M * c
  change (∀ x, configDysonLaplace D F q n x ≤ (B * c) * r ^ n) ∧
    (∫⁻ x, configDysonLaplace D F q n x ∂cfgVolume) ≤
      ((∫⁻ x, F x ∂cfgVolume) * c) * r ^ n
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    constructor
    · intro x
      rw [configDysonLaplace_zero D hF]
      exact configGreen_apply_le hq hFle x
    · simp_rw [configDysonLaplace_zero D hF]
      exact le_of_eq (lintegral_weighted_configGreen_eq hq hF)
  | succ n ih =>
    let U := configDysonLaplace D F q n
    have hU : Measurable U := measurable_configDysonLaplace hD hF q n
    have hscale (S : ℝ≥0∞) : (M * (S * r ^ n)) * c = S * r ^ (n + 1) := by
      rw [pow_succ]
      dsimp [r]
      ac_rfl
    constructor
    · intro x
      rw [configDysonLaplace_succ hD hF]
      exact (configGreen_apply_le hq (fun y => mul_le_mul' (hDle y) (ih.1 y)) x).trans_eq
        (hscale (B * c))
    · simp_rw [configDysonLaplace_succ hD hF]
      have hDU : Measurable (fun y => D y * U y) := hD.mul hU
      rw [lintegral_weighted_configGreen_eq hq hDU]
      calc
        _ ≤ (∫⁻ x, M * U x ∂cfgVolume) * c :=
          mul_le_mul' (lintegral_mono fun x => mul_le_mul' (hDle x) le_rfl) le_rfl
        _ ≤ (M * (((∫⁻ x, F x ∂cfgVolume) * c) * r ^ n)) * c := by
          rw [lintegral_const_mul _ hU]
          exact mul_le_mul' (mul_le_mul' le_rfl ih.2) le_rfl
        _ = _ := hscale ((∫⁻ x, F x ∂cfgVolume) * c)

/-- The actual positive path transform is measurable and pointwise finite,
and its real representative belongs to spatial L². -/
theorem configTerminalOccupationLaplace_memLp {D F : X → ℝ≥0∞}
    (hD : Measurable D) (hF : Measurable F) {M B : ℝ≥0∞}
    (hM : M ≠ ∞) (hB : B ≠ ∞) (hDle : ∀ x, D x ≤ M) (hFle : ∀ x, F x ≤ B)
    (hFint : (∫⁻ x, F x ∂cfgVolume) ≠ ∞) {q : ℝ} (hq : 0 < q)
    (hr : M * ENNReal.ofReal q⁻¹ < 1) :
    let U := configTerminalOccupationLaplace D F q
    Measurable U ∧ (∀ x, U x ≠ ∞) ∧ MemLp (fun x => (U x).toReal) 2 cfgVolume := by
  let U := configTerminalOccupationLaplace D F q
  let A := configDysonLaplace D F q
  let c := ENNReal.ofReal q⁻¹
  let r := M * c
  let S := ∑' n : ℕ, r ^ n
  have hS : S ≠ ∞ := (tsum_geometric_lt_top.mpr hr).ne
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hseries (x : X) : U x = ∑' n : ℕ, A n x :=
    configTerminalOccupationLaplace_eq_tsum hD hF hM hDle q x
  have hA (n : ℕ) : Measurable (A n) := measurable_configDysonLaplace hD hF q n
  have hU : Measurable U := by
    rw [show U = (fun x => ∑' n : ℕ, A n x) from funext hseries]
    exact Measurable.tsum hA
  have hb (n : ℕ) := configDysonLaplace_coeff_bounds hD hF hDle hFle hq n
  have hUle (x : X) : U x ≤ (B * c) * S := by
    rw [hseries, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun n => (hb n).1 x
  have hUint : (∫⁻ x, U x ∂cfgVolume) ≤ ((∫⁻ x, F x ∂cfgVolume) * c) * S := by
    simp_rw [hseries]
    rw [lintegral_tsum (fun n => (hA n).aemeasurable), ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun n => (hb n).2
  have hcap : (B * c) * S ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hc) hS
  have hUfin (x : X) : U x ≠ ∞ := ne_top_of_le_ne_top hcap (hUle x)
  have hUintFin : (∫⁻ x, U x ∂cfgVolume) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hFint hc) hS) hUint
  have hreal : Measurable (fun x => (U x).toReal) := hU.ennreal_toReal
  have hL1 : Integrable (fun x => (U x).toReal) cfgVolume :=
    integrable_toReal_of_lintegral_ne_top hU.aemeasurable hUintFin
  refine ⟨hU, hUfin, (memLp_two_iff_integrable_sq hreal.aestronglyMeasurable).mpr ?_⟩
  refine (hL1.const_mul ((B * c) * S).toReal).mono_nonneg
    (hreal.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => sq_nonneg _) ?_
  exact ae_of_all _ fun x => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_le_toReal (hUfin x) hcap).2 (hUle x))
      ENNReal.toReal_nonneg

end C187.PassB
