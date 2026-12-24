/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelDigitGap
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelProfileJoin

/-! # Cubic Opposite Panel Two Adic Minimum -/

@[expose] public section

namespace U1.N5
open Filter U1.Chi
open scoped Topology PadicInt

variable (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)

/-- The native opposite-panel Bayes risk approaches the continuous profile on
all ordinary radii at fixed detector quality. -/
theorem oppositePanelPhysicalRisk_sub_padicRisk_tendsto_zero (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Tendsto
      (fun R : ℕ =>
        oppositePanelPhysicalRisk R u hu hs δ - quadrantPadicRisk u hu hs δ (R : ℤ_[2]))
      atTop (𝓝 0) :=
  by
  have h :=
    (oppositePanelPhysicalRisk_sub_quadrantFullRisk_tendsto u hu hs δ hδ₀ hδ₁).add
      (quadrantFullRisk_sub_padicRisk_tendsto_zero u hu hs δ hδ₀ hδ₁)
  rw [zero_add] at h
  exact h.congr fun R => sub_add_sub_cancel _ _ _

/-- Along ordinary radii converging to a 2-adic germ, the native risk converges
to the value of the profile at that germ. -/
theorem oppositePanelPhysicalRisk_tendsto_of_twoAdic (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {R : ℕ → ℕ}
    (hR : Tendsto R atTop atTop) {a : ℤ_[2]}
    (ha : Tendsto (fun n => (R n : ℤ_[2])) atTop (𝓝 a)) :
    Tendsto (fun n => oppositePanelPhysicalRisk (R n) u hu hs δ) atTop
      (𝓝 (quadrantPadicRisk u hu hs δ a)) :=
  physicalRisk_limit_of_digit_limit u hu hs δ hδ₀ hδ₁
    (oppositePanelPhysicalRisk_sub_padicRisk_tendsto_zero u hu hs δ hδ₀ hδ₁) hR ha

theorem quadrantPadicRisk_strict_of_ne_zero (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {a : ℤ_[2]}
    (ha : a ≠ 0) : (1 - selectedMagnetization u hu hs) / 2 < quadrantPadicRisk u hu hs δ a :=
  quadrantPadicRisk_strict_of_physical_approx u hu hs δ hδ₀ hδ₁
    (oppositePanelPhysicalRisk_sub_padicRisk_tendsto_zero u hu hs δ hδ₀ hδ₁.le) ha

/-- Zero is the unique minimizing germ at fixed strict detector quality. -/
theorem quadrantPadicRisk_eq_oneSpin_iff (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (a : ℤ_[2]) :
    quadrantPadicRisk u hu hs δ a = (1 - selectedMagnetization u hu hs) / 2 ↔ a = 0 :=
  by
  constructor
  · intro hr
    by_contra! ha
    exact (quadrantPadicRisk_strict_of_ne_zero u hu hs δ hδ₀ hδ₁ ha).ne' hr
  · rintro rfl
    exact quadrantPadicRisk_zero u hu hs δ hδ₀ hδ₁.le

theorem quadrantPadicRisk_range_infinite (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (Set.range (quadrantPadicRisk u hu hs δ)).Infinite :=
  quadrantPadicRisk_range_infinite_of_strict u hu hs δ hδ₀ hδ₁.le
    (fun _ => quadrantPadicRisk_strict_of_ne_zero u hu hs δ hδ₀ hδ₁)

/-- Along an arbitrary divergent sequence of ordinary radii, convergence to
the one-spin risk is equivalent to divergence of the largest power of two
dividing the radius. -/
theorem oppositePanelPhysicalRisk_tendsto_oneSpin_iff_twoPowerDivisor (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => oppositePanelPhysicalRisk (R n) u hu hs δ) atTop
        (𝓝 ((1 - selectedMagnetization u hu hs) / 2)) ↔
      Tendsto (fun n => (2 : ℕ) ^ multiplicity 2 (R n)) atTop atTop :=
  ⟨oppositePanelPhysicalRisk_twoPowerDivisor_tendsto u hu hs δ hδ₀ hδ₁ hR,
    oppositePanelPhysicalRisk_tendsto_of_twoPowerDivisor_of_physical_approx u hu hs δ hδ₀
      hδ₁.le (oppositePanelPhysicalRisk_sub_padicRisk_tendsto_zero u hu hs δ hδ₀ hδ₁.le) hR⟩

end U1.N5
