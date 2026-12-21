/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SpeedChange

/-! # Transfer of Cheng–Yau with almost everywhere positivity and weak harmonicity -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace SpeedChange

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] [ProperSpace Y] [GeodesicSpace Y] [BorelSpace Y]
  {G : HeatKernelSpace X} {H : HeatKernelSpace Y} (T : SpeedChange G H)



omit [OpensMeasurableSpace X] [ProperSpace X] [GeodesicSpace X]
  [BorelSpace X] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
  [ProperSpace Y] [GeodesicSpace Y] [BorelSpace Y] in
theorem ae_G {P : Y → Prop} (hP : ∀ᵐ y ∂H.μ, P y) : ∀ᵐ x ∂G.μ, P (T.e x) := by
  rw [ae_iff] at hP ⊢
  have j := T.μ_le_μH {y | ¬P y}
  rw [hP,mul_zero] at j
  exact nonpos_iff_eq_zero.mp j

/-- The local weak Cheng–Yau estimate up to the given radius. -/
def WeakCY {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] (B : HeatKernelSpace Z)
    (P : Set Z → (Z → ℝ) → Prop) (R C : ℝ) :=
  ∀ (z : Z) (r : ℝ), 0 < r → r ≤ R → ∀ u : Z → ℝ, P (ball z (2*r)) u →
    (∀ᵐ y ∂B.μ, y ∈ ball z (2*r) → 0 < u y) →
    ∀ᵐ y ∂B.μ.restrict (ball z r), Real.sqrt (B.Γ (fun x => Real.log (u x)) y) ≤ C/r

omit [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [ProperSpace Y] [GeodesicSpace Y] [BorelSpace Y] in
theorem weakCY {P : Set X → (X → ℝ) → Prop} {Q : Set Y → (Y → ℝ) → Prop}
    (mono : ∀ U V f, U ⊆ V → P V f → P U f)
    (harm : ∀ U f, Q U f → P (T.e ⁻¹' U) (f ∘ T.e))
    {R0 C : ℝ} (hR0 : 0 < R0) (hCY : WeakCY G P R0 C) :
    WeakCY H Q (T.a * R0) (2 * (T.b / T.a) * C) := by
  intro o r hr hrR u hP hpos
  have ha := T.ha; have hb := T.hb
  set ρ := r / (2 * T.b) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R0 := by
    rw [hρ, div_le_iff₀ (by positivity)]; nlinarith [T.hab]
  have hPG := harm _ u hP
  have n := T.ae_G hpos
  -- the local estimate along `e`
  have hloc : ∀ᵐ x ∂G.μ, T.e x ∈ ball o r →
      Real.sqrt (G.Γ ((fun y => Real.log (u y)) ∘ T.e) x) ≤ C / ρ := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxo : T.e x ∈ ball o r := by
      by_contra hn; exact hx fun h => absurd h hn
    refine ⟨_ ∩ ball x ρ, inter_mem_nhdsWithin _ (ball_mem_nhds x hρ0), ?_⟩
    have hsub : ball x (2 * ρ) ⊆ T.e ⁻¹' ball o (2 * r) := by
      intro z hz
      have h1 : 2 * ρ = r / T.b := by rw [hρ]; field_simp
      rw [h1] at hz
      have h2 := T.ball_preimage x r hz
      rw [mem_preimage, mem_ball] at h2 ⊢
      rw [mem_ball] at hxo
      linarith [dist_triangle (T.e z) (T.e x) o]
    have hPx := mono _ _ _ hsub hPG
    have hCYx := (ae_restrict_iff' measurableSet_ball).mp
      (hCY x ρ hρ0 hρR (u ∘ T.e) hPx (n.mono fun _ hy hz => hy (hsub hz)))
    rw [ae_iff] at hCYx
    refine measure_mono_null (fun z hz => ?_) hCYx
    simp only [mem_inter_iff, mem_ofPred_eq] at hz ⊢
    exact fun h => hz.1 fun _ => h hz.2
  apply (ae_restrict_iff' measurableSet_ball).mpr
  refine T.ae_H ?_
  filter_upwards [hloc, T.Γ_eq (fun y => Real.log (u y))] with x hx hΓ hxo
  rw [hΓ, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (T.h_pos x).le]
  have hq : C / ρ = 2 * T.b * C / r := by rw [hρ]; field_simp
  have hs := hx hxo
  rw [hq] at hs
  calc Real.sqrt (G.Γ ((fun y => Real.log (u y)) ∘ ⇑T.e) x) / T.h x
      ≤ Real.sqrt (G.Γ ((fun y => Real.log (u y)) ∘ ⇑T.e) x) / T.a :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha (T.h_lower x)
    _ ≤ 2 * T.b * C / r / T.a := div_le_div_of_nonneg_right hs ha.le
    _ = 2 * (T.b / T.a) * C / r := by field_simp
end SpeedChange
end LiYau
