/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Evaluation

/-! # Everywhere continuous Hilbert-space rows for the form heat semigroup -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}
variable [SigmaFinite μ] [μ.IsOpenPosMeasure] [IsIsometricSMul X X]
  {v : Lp ℝ 2 μ} (Z : LeftForm D)
variable [LocallyCompactSpace X] [μ.Regular] (d : h.EnergyDominant)
  (m : h.Intrinsic d) [CompleteSpace X]
open Kernel
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include Z m hc Dbl

theorem evaluate_heat (hR : 0 < R) (ht : 0 < t) :
    ∃ w : Lp ℝ 2 μ, ∀ v, ⇑(h.heat t v) =ᵐ[μ] fun x => inner ℝ (leftL2 x v) w := by
  let s := min R (√t)
  have p : 0 < s := lt_min hR (sqrt_pos.mpr ht)
  have q : 0 ≤ t-s^2 := sub_nonneg.mpr ((pow_le_pow_left₀ p.le (min_le_right _ _) 2).trans_eq
    (sq_sqrt ht.le))
  obtain ⟨w,e⟩ := evaluate_small Z d m hc Dbl p (min_le_left _ _)
  refine ⟨h.heat (t-s^2) w,fun v => ?_⟩
  have i := e (h.heat (t-s^2) v)
  rw [← h.heat_add (sq_nonneg _) q,add_sub_cancel] at i
  apply i.trans
  filter_upwards with x
  rw [Z.heat (h:=h) x q,h.heat_symm q]

omit Z m hc Dbl in
/-- Continuous square-integrable rows with invariant row norms representing the heat operator. -/
structure ContinuousRows (h : D.IsDirichlet) where
  /-- The square-integrable heat row at the given time and starting point. -/
  row : ℝ → X → Lp ℝ 2 μ
  continuous : ∀ t > 0, Continuous (row t)
  uniform : ∀ t > 0, ∀ x y, ‖row t x‖ = ‖row t y‖
  rep : ∀ t > 0, ∀ v, ⇑(h.heat t v) =ᵐ[μ] fun x => inner ℝ v (row t x)

theorem continuousRows_exists (hR : 0 < R) : Nonempty (ContinuousRows h) := by
  have b (t : ℝ) : ∃ w : Lp ℝ 2 μ, 0 < t →
      ∀ v, ⇑(h.heat t v) =ᵐ[μ] fun x => inner ℝ (leftL2 x v) w := by
    by_cases ht : 0 < t
    · obtain ⟨w,h⟩ := evaluate_heat Z d m hc Dbl hR ht
      exact ⟨w,fun _ => h⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose w e using b
  refine ⟨⟨fun t x => leftL2 x⁻¹ (w t),fun t _ =>
    (leftL2_continuous _).comp continuous_inv,?_,?_⟩⟩
  · intro t _ x y
    simp only [LinearIsometry.norm_map]
  intro t ht v
  apply (e t ht v).trans
  filter_upwards with x
  exact ((congrArg (inner ℝ (leftL2 x v)) (leftL2_inverse x (w t))).symm.trans
    (LinearIsometry.inner_map_map (leftL2 x) _ _))

end
end LiYau.FormData.IsDirichlet
