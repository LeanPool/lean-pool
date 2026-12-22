/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.IIItoI

/-!
# Theorem C: (i) ⇔ (iii) (paper, Theorem `elliptic-LY`)

`theoremC_i_iff_iii`: on a `LinkKernel`, the kernel Li–Yau inequality at the scale `R₀`,
`LY(A, A/R₀², δ)`, holds for some `A, δ > 0` iff volume doubling up to `R₀` and the weak
Bakry–Émery estimate up to `R₀²` hold for some constants.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace HeatKernelSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (H : HeatKernelSpace X)

/-- `LY(A,Λ,δ)` is monotone in `A ≥ 0` and `Λ`. -/
lemma LY_mono {A Λ δ A' Λ' : ℝ} (h : H.LY A Λ δ) (hA : A ≤ A') (hΛ : Λ ≤ Λ') :
    H.LY A' Λ' δ := fun t ht x => by
  refine ⟨(h t ht x).1, ?_⟩
  filter_upwards [(h t ht x).2] with y hy
  have : A / t ≤ A' / t := div_le_div_of_nonneg_right hA ht.le
  linarith

end HeatKernelSpace

/-- The auxiliary `θ` of Theorem A(b), chosen in terms of `A`. -/
noncomputable def thetaA (A : ℝ) : ℝ := min (1 / 4) (1 / (64 * (A + 1)))

lemma thetaA_spec {A : ℝ} (hA : 0 < A) :
    0 < thetaA A ∧ thetaA A ≤ 1 / 4 ∧ thetaA A + 2 * Real.sqrt (A * thetaA A) ≤ 1 / 2 := by
  have h1 : thetaA A ≤ 1 / 4 := min_le_left _ _
  have h2 : thetaA A ≤ 1 / (64 * (A + 1)) := min_le_right _ _
  refine ⟨lt_min (by norm_num) (by positivity), h1, ?_⟩
  have h3 : A * thetaA A ≤ 1 / 64 := by
    calc A * thetaA A ≤ A * (1 / (64 * (A + 1))) := mul_le_mul_of_nonneg_left h2 hA.le
      _ ≤ 1 / 64 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h4 : Real.sqrt (A * thetaA A) ≤ 1 / 8 := by
    rw [show (1 / 8 : ℝ) = Real.sqrt (1 / 64) by
      rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h3
  linarith

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  (G : LinkKernel X)

/-- **Theorem C, (i) ⇔ (iii)**. -/
theorem theoremC_i_iff_iii {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ c Cw : ℝ, 1 ≤ c ∧ 0 ≤ Cw ∧
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      (∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
        (∀ y, |g y| ≤ M) → HasCompactSupport g →
        ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
          Cw / Real.sqrt t * M)) := by
  have hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 :=
    fun y x t ht => geo_step y x t ht
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    set θ := thetaA A with hθ
    obtain ⟨hθ0, hθ4, hθA⟩ := thetaA_spec hA
    refine ⟨max 1 (vg A δ θ 2 (2 * Real.sqrt A)), Real.sqrt (2 * A), le_max_left _ _,
      Real.sqrt_nonneg _, fun x r hr hrR => ?_, fun t ht htR g hgm M hM hgc => ?_⟩
    · refine (G.toTKernel.i_to_VD hA hδ hθ0 hθA hR0 hLY x hr hrR).trans ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl
    · exact G.toTKernel.i_to_wBE hA hδ hR0 hLY ht htR hgm hM hgc
  · rintro ⟨c, Cw, hc, hCw, hD, hwBE⟩
    obtain ⟨A, Λ, δ, hA, hΛ, hδ, hLY⟩ := G.iii_to_i hgeo hc hD hCw hwBE hR0
    set A' := max 1 (max A (Λ * R0 ^ 2)) with hA'
    refine ⟨A', δ, lt_of_lt_of_le one_pos (le_max_left _ _), by linarith, ?_⟩
    refine G.LY_mono hLY ((le_max_left _ _).trans (le_max_right _ _)) ?_
    rw [le_div_iff₀ (by positivity)]
    exact (le_max_right _ _).trans (le_max_right _ _)

end LinkKernel

end LiYau
