/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileGradedFromNativeSecant
public import LeanPool.C173.C173NativeProfileNativeGradedFeasibility
import Mathlib.Tactic.Positivity

/-! # C173 Native Spring Whole Box Localization -/

public section
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace C173.SpringBridge
open C173.Call47

/-- Turn the true local F7 comparison into the exact uniform graded
localization hypothesis on the full chosen physical search box. The
matching and secant windows cover the whole spring coordinate of that
box; competitors may be chosen separately at each real g. -/
theorem native_spring_whole_box_localization
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α κ T alo ahi klo khi Umax rad ε L B J c M₀ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hal : alo ≤ α) (hah : α ≤ ahi) (hkl : klo ≤ κ) (hkh : κ ≤ khi)
    (hklo : 0 ≤ klo) (hU : 0 < Umax) (hε : 0 < ε)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hc : 0 < c)
    (fR : ℝ → F) (fS : NativeGraphParams → F)
    (A U : F) (probe : F →L[ℝ] ℝ) (χ : ℝ × ℝ → NativeGraphParams)
    (hBox : nativeGraphRectangle (alo, klo, 0) (ahi, khi, Umax) ⊆
      Metric.closedBall (α, κ, 0) rad)
    (hInv : ∀ x ∈ Metric.closedBall (α, κ, 0) rad, ∀ y ∈ Metric.closedBall (α, κ, 0) rad,
      x.2.1 = y.2.1 → nativeProfileRegularDist x y ≤
      L * ‖nativeRegularReadout A U (fS x) - nativeRegularReadout A U (fS y)‖)
    (hFor : ∀ x ∈ Metric.closedBall (α, κ, 0) rad, ∀ y ∈ Metric.closedBall (α, κ, 0) rad,
      x.2.1 = y.2.1 → ‖fS x - fS y‖ ≤ B * nativeProfileRegularDist x y)
    (hChart : ∀ g ∈ Icc 0 ε, ∀ k ∈ Icc klo khi,
      χ (g, k) ∈ Metric.closedBall (α, κ, 0) rad ∧ (χ (g, k)).2.1 = k ∧
        nativeRegularReadout A U (fS (χ (g, k))) = nativeRegularReadout A U (fR g))
    (hSec : ∀ g ∈ Icc 0 ε, ∀ k ∈ Icc klo khi,
      c * g ^ 2 * |k - κ| ≤ |probe (fS (χ (g, k))) - probe (fS (χ (g, κ)))|)
    (hAdj : ∀ g ∈ Icc 0 ε, ∀ k ∈ Icc klo khi,
      |(χ (g, k)).1 - (χ (g, κ)).1 +
        3 * (nativeProfileDarkVariance α k T - nativeProfileDarkVariance α κ T) * g| ≤ J * g ^
          2 * |k - κ| ∧
      |(χ (g, k)).2.2 - (χ (g, κ)).2.2| ≤ J * g ^ 2 * |k - κ|)
    (hT5 : ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ‖fS (α, κ, g) - fR g‖ ≤ M₀ * g ^ 4) :
    ∀ C : ℝ, ∃ M : ℝ, ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0,
      ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, Umax),
        ‖(g ^ 4)⁻¹ • (fR g-fS θ)‖ ≤ C → ‖nativeProfileGradedCoordinates α κ T g θ‖ ≤ M := by
  intro C
  let r := ‖nativeRegularReadout A U‖
  let kappaBound := ‖probe‖*(C + B * L * r * C + (1 + B * L * r) * M₀)/c
  let regBound := L * r * (C + M₀) + J * kappaBound
  let M := max (regBound + 126 * T/α ^ 3 * kappaBound ^ 2) (max regBound kappaBound)
  refine ⟨M, ?_⟩
  have hSmall : 0 < min (min ε Umax) (1 : ℝ) := lt_min (lt_min hε hU) zero_lt_one
  have hκBox : κ ∈ Icc klo khi := ⟨hkl, hkh⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hSmall), hT5]
    with g hg hsmall hbase
  change 0 < g at hg
  change g < min (min ε Umax) (1 : ℝ) at hsmall
  have hgε : g ∈ Icc 0 ε := ⟨hg.le,
    hsmall.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hgU : g ≤ Umax := hsmall.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hg1 : g ≤ 1 := hsmall.le.trans (min_le_right _ _)
  have baseline : (α, κ, g) ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, Umax) :=
    ⟨⟨hal, hah⟩, hκBox, ⟨hg.le, hgU⟩⟩
  intro θ hθ hError
  have hk : θ.2.1 ∈ Icc klo khi := hθ.2.1
  let y := χ (g, θ.2.1)
  let y₀ := χ (g, κ)
  have hy := hChart g hgε θ.2.1 hk
  have hy₀ := hChart g hgε κ hκBox
  have hg4 : 0 < g ^ 4 := pow_pos hg _
  have hError' : ‖fS θ-fR g‖ ≤ C * g ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg4), ← div_eq_inv_mul] at hError
    rw [norm_sub_rev]
    exact (div_le_iff₀ hg4).mp hError
  have hi := hInv θ (hBox hθ) y hy.1 hy.2.1.symm
  have hi₀ := hInv (α, κ, g) (hBox baseline) y₀ hy₀.1 hy₀.2.1.symm
  have hf := hFor θ (hBox hθ) y hy.1 hy.2.1.symm
  have hf₀ := hFor (α, κ, g) (hBox baseline) y₀ hy₀.1 hy₀.2.1.symm
  have hs := hSec g hgε θ.2.1 hk
  have ha := hAdj g hgε θ.2.1 hk
  have hb := nativeProfile_graded_from_native_secant (f := fS) hα hκ hT hg hg1
    A U (fR g) probe θ y y₀ (hklo.trans hk.1) hL hB hJ hc
    hi hi₀ hf hf₀ hy.2.2 hy₀.2.2 hbase hError' hs ha.1 ha.2
  let z := nativeProfileGradedCoordinates α κ T g θ
  have hz : |z.1| ≤ regBound + 126 * T/α ^ 3 * kappaBound ^ 2 ∧
      |z.2.1| ≤ regBound ∧ |z.2.2| ≤ kappaBound := hb
  change ‖z‖ ≤ M
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (hz.1.trans (le_max_left _ _))
    ((max_le_max hz.2.1 hz.2.2).trans (le_max_right _ _))

end C173.SpringBridge
