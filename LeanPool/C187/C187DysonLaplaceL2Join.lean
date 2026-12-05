/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DysonLaplacePath
public import LeanPool.C187.C187FreeMixedGreenKernel

/-! The exact real Hilbert-space interpretation of the terminal path equation. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace C187.PassB

attribute [local irreducible] configFreeResolventKernel in
private theorem free_config_row_toReal {L : ℕ} {q : ℝ} (hq : 0 < q)
    (a : KatoConfiguration L) {F : KatoConfiguration L → ℝ≥0∞}
    (hF : Measurable F) (hfin : ∀ x, F x ≠ ∞) :
    (∫⁻ y, F y * configFreeResolventKernel q (a, y)).toReal =
      ∫ y, (configFreeResolventKernel q (a, y)).toReal * (F y).toReal := by
  let K (y : KatoConfiguration L) := configFreeResolventKernel q (a, y)
  have hK : Measurable K :=
    (measurable_configFreeResolventKernel L q).comp (measurable_const.prodMk measurable_id)
  have hmeas : Measurable (fun y => (K y).toReal * (F y).toReal) :=
    hK.ennreal_toReal.mul hF.ennreal_toReal
  have hpos (y : KatoConfiguration L) : 0 ≤ (K y).toReal * (F y).toReal := by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) hmeas.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [ae_configFreeResolventKernel_row_lt_top hq a] with y hy
  change F y * K y = ENNReal.ofReal ((K y).toReal * (F y).toReal)
  rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_ne_top hy.ne (hfin y)), mul_comm]

attribute [local irreducible] configTerminalOccupationLaplace configFreeRealResolvent in
/-- The bounded positive path transform satisfies the exact real free
resolvent equation, provided the path transform and its forcing are in L². -/
theorem configTerminalOccupationLaplace_eq_realResolvent {L : ℕ} {q : ℝ} (hq : 0 < q)
    {D F : KatoConfiguration L → ℝ≥0∞} (hD : Measurable D) (hF : Measurable F)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hbound : ∀ x, D x ≤ M) (hFfin : ∀ x, F x ≠ ∞)
    (hUmeas : Measurable (configTerminalOccupationLaplace D F q))
    (hUfin : ∀ x, configTerminalOccupationLaplace D F q x ≠ ∞)
    (hU : MemLp (fun x => (configTerminalOccupationLaplace D F q x).toReal) 2 volume)
    (hG : MemLp (fun x => (F x + D x * configTerminalOccupationLaplace D F q x).toReal)
      2 volume) :
    configFreeRealResolvent L hq (hG.toLp _) = hU.toLp _ := by
  let U := configTerminalOccupationLaplace D F q
  let G (x : KatoConfiguration L) := F x + D x * U x
  have hGm : Measurable G := hF.add (hD.mul hUmeas)
  have hgfin (x : KatoConfiguration L) : G x ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hFfin x, ENNReal.mul_ne_top
      ((hbound x).trans_lt hM.lt_top).ne (hUfin x)⟩
  have hpoint (x : KatoConfiguration L) : (U x).toReal =
      ∫ y, (configFreeResolventKernel q (x, y)).toReal * (G y).toReal := by
    rw [show U x = ∫⁻ y, G y * configFreeResolventKernel q (x, y) from
      configTerminalOccupationLaplace_fixedPoint hD hF hM hbound q x]
    exact free_config_row_toReal hq x hGm hgfin
  apply ext_inner_right ℝ
  intro g
  have hg := Lp.memLp g
  rw [← Lp.toLp_coeFn g hg, real_inner_configFreeRealResolvent_eq_integral_kernel hq hG hg,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hU.coeFn_toLp, hg.coeFn_toLp] with x hUx hgx
  change g x * (∫ y, (configFreeResolventKernel q (x, y)).toReal * (G y).toReal) =
    @inner ℝ ℝ _ (hU.toLp _ x) (hg.toLp g x)
  rw [← hpoint x, hUx, hgx]
  change g x * (U x).toReal = g x * (U x).toReal
  rfl

end C187.PassB
