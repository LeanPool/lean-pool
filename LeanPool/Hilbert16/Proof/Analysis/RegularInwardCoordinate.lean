/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Transport of endpoint limits through a regular inward coordinate

Source: the change of inward coordinate in §2.3, line 249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. This is the elementary
coordinate step used in the endpoint integrating-factor estimates.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- If `ψ(0)=0` and `ψ'(0)=d>0`, a power coefficient is divided by `d^β`,
while the density `r |v(r)|` is unchanged by replacing `r` by `ψ(r)` and
`v` by `v/ψ'`. The derivative-slope limit gives `ψ(r)/r → d`; continuity
of `ψ'` gives `ψ'(r) → d`. Divide the power quotient by `(ψ(r)/r)^β`,
and multiply the density by `(ψ(r)/r)/|ψ'(r)| → 1`. All power identities
are used only on the eventual positive side of both coordinates.
Source: §2.3, line 249, change of regular inward coordinate. -/
theorem regularInwardCoordinate (ψ : ℝ → ℝ) (hψ : ContDiffAt ℝ ∞ ψ 0)
    (h0 : ψ 0 = 0) (hd : 0 < deriv ψ 0) :
    (∀ (w : ℝ → ℝ) (β L : ℝ),
      Tendsto (fun r ↦ w r / r ^ β) (𝓝[>] 0) (𝓝 L) →
      Tendsto (fun r ↦ w r / (ψ r) ^ β) (𝓝[>] 0)
        (𝓝 (L / (deriv ψ 0) ^ β))) ∧
    (∀ (v : ℝ → ℝ) (c : ℝ),
      Tendsto (fun r ↦ r * |v r|) (𝓝[>] 0) (𝓝 c) →
      Tendsto (fun r ↦ ψ r * |v r / deriv ψ r|) (𝓝[>] 0) (𝓝 c)) := by
  have hslope : Tendsto (fun r ↦ ψ r / r) (𝓝[>] 0) (𝓝 (deriv ψ 0)) := by
    simpa [h0, div_eq_mul_inv, mul_comm] using
      (hψ.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero_right
  have hderiv : Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 (deriv ψ 0)) :=
    (hψ.derivWithin (m := 0) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hψpos : ∀ᶠ r in 𝓝[>] 0, 0 < ψ r := by
    filter_upwards [hslope.eventually (lt_mem_nhds hd), hrpos] with r hq hr
    exact (div_pos_iff.mp hq).elim (fun h ↦ h.1) (fun h ↦ False.elim ((not_lt_of_ge hr.le) h.2))
  constructor
  · intro w β L hw
    have hlim := hw.div (hslope.rpow_const (Or.inl (ne_of_gt hd)))
      (ne_of_gt (Real.rpow_pos_of_pos hd β))
    apply hlim.congr'
    filter_upwards [hrpos, hψpos] with r hr hp
    change w r / r ^ β / (ψ r / r) ^ β = w r / ψ r ^ β
    rw [Real.div_rpow hp.le hr.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hr β)]
  · intro v c hv
    have hfac : Tendsto (fun r ↦ (ψ r / r) / |deriv ψ r|) (𝓝[>] 0) (𝓝 1) := by
      convert hslope.div hderiv.abs (ne_of_gt (abs_pos.mpr (ne_of_gt hd))) using 1
      simp only [abs_of_pos hd, div_self (ne_of_gt hd)]
    have hlim := hv.mul hfac
    simp only [mul_one] at hlim
    apply hlim.congr'
    filter_upwards [hrpos] with r hr
    rw [abs_div]
    field_simp

end Hilbert16
