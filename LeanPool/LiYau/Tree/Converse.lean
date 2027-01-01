/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Doubling
public import LeanPool.LiYau.Tree.Variance
public import LeanPool.LiYau.Form.SpeedCost

/-! # Linear volume growth on a real tree from the intrinsic Poincaré and doubling estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
  (m : h.Intrinsic d) (p : FourPoint X)


/-- A linear upper bound on the mass of metric balls up to twice the specified radius. -/
def LinearGrowth (μ : Measure X) (R K : ℝ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 2*R → μ (ball x r) ≤ ENNReal.ofReal (K*r)

variable [CompleteSpace X] {R C A δ : ℝ}
include p m

theorem linear_of_poincare [Nontrivial X] (a : μ = μH[1]) (b : 0 ≤ C)
    (Dbl : VolumeBound μ R C) (P : h.HasPoincare d R C) :
    LinearGrowth μ R (C^5 * (64*C)) := by
  let : ProperSpace X := h.intrinsic_proper d m
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  intro o t ht j
  obtain ⟨y,k,l,s⟩ := select o (show 0 < t/4 by positivity)
  have f : 2*dist o y ≤ R := by linarith
  obtain ⟨z,u,v⟩ := endpoint_volume h d m p a b P k f
  have i : ball o (t/2) ⊆ ball z (4*dist o y) := by
    rw [show t/2 = 2*(t/4) by ring]
    intro x hx
    have e := mem_ball.mp (s hx)
    exact mem_ball.mpr (by linarith [dist_triangle x o z])
  have g := Dbl o (t/2) (by positivity) (by linarith)
  rw [show 2*(t/2) = t by ring] at g
  refine g.trans ?_
  grw [measure_mono i,four_doubles Dbl k f z,v]
  rw [← mul_assoc,← pow_succ',← ENNReal.ofReal_pow b,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (show dist o y ≤ t by linarith) (by positivity))

open FormData.IsDirichlet.Kernel

theorem linear_of_LY [μ.IsOpenPosMeasure] {q : ℝ → X → X → ℝ} (K : h.Kernel q)
    (a : μ = μH[1]) (ha : 0 < A) (hd : 0 < δ) (hr : 0 < R)
    (L : h.HasLY d q A (A / R ^ 2) δ) :
    LinearGrowth μ R ((inputCost A δ)^5 * (64*inputCost A δ)) := by
  have c := zero_le_one.trans (input_one (A := A) (δ := δ))
  cases subsingleton_or_nontrivial X with
  | inl t =>
    intro x r _ _
    have z : μ (ball x r) = 0 := by
      rw [a]
      apply nonpos_iff_eq_zero.mp
      refine (measure_mono (show ball x r ⊆ arc x x from ?_)).trans ?_
      · intro y _;rw [Subsingleton.elim y x];simp [arc]
      let : GeodesicSpace X := h.intrinsic_geodesic d m
      simpa using arc_length_le p x x
    rw [z]
    exact zero_le
  | inr t =>
    have u := K.speed_of_LY h d m ha hd hr L
    exact linear_of_poincare h d m p a c u.1 (K.speed_poincare h d m u)

end Tree
end
end LiYau
