/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11ConfigurationEnvelope
public import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability of the exact space-time oscillator kernel and its
uncut pair-forcing row action. -/

@[expose] public section

open MeasureTheory

namespace C187.PassB

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)
local notation "P" => ((ℝ × X) × X)

theorem measurable_configurationHarmonicMehler_spaceTime (ωx ωy : ℝ) :
    Measurable (fun p : P => @configurationHarmonicMehler N M ωx ωy p.1.1 p.1.2 p.2) := by
  change Measurable (fun p : P => ∏ i : I,
    harmonicMehlerAxis (hermiteAxisFrequency ωx ωy i.2) p.1.1 (p.1.2 i) (p.2 i))
  apply Finset.measurable_prod
  intro i _
  let ω := hermiteAxisFrequency ωx ωy i.2
  let t (p : P) : ℝ := p.1.1
  let x (p : P) : ℝ := p.1.2 i
  let y (p : P) : ℝ := p.2 i
  have hπ : Measurable (fun a : X => a i) := (PiLp.continuous_apply 2 _ i).measurable
  have ht : Measurable t := measurable_fst.fst
  have hx : Measurable x := hπ.comp (measurable_snd.comp measurable_fst)
  have hy : Measurable y := hπ.comp measurable_snd
  change Measurable (fun p => harmonicMehlerAxis ω (t p) (x p) (y p))
  unfold harmonicMehlerAxis Mehler.axis Mehler.density Mehler.scale Mehler.drift
  fun_prop

theorem measurable_configurationHarmonicMehler_row_spaceTime (ωx ωy : ℝ)
    {F : X → ℝ} (hF : Measurable F) :
    Measurable (fun p : ℝ × X =>
      ∫ y : X, @configurationHarmonicMehler N M ωx ωy p.1 p.2 y * F y) := by
  have h : Measurable (fun p : P =>
      @configurationHarmonicMehler N M ωx ωy p.1.1 p.1.2 p.2 * F p.2) :=
    (@measurable_configurationHarmonicMehler_spaceTime N M ωx ωy).mul (hF.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

end C187.PassB
