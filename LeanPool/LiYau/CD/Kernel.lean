/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.CD.Semigroup

/-! # Compact curvature-dimension corollaries for a smooth heat kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r α β : ℝ} {o : X}
include K


open scoped Manifold ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I ∞ X] [μ.IsOpenPosMeasure]

open Curvature
variable [CompactSpace X] {R ρ κ N : ℝ} {B : Calculus I X}
namespace BG


variable (m : h.Intrinsic d)
include m
variable (w : ∀ x : X, Smooth I (Ioi 0) (fun t => p t x))
  (e : ∀ x : X, ∀ t > 0, timeD (fun s => p s x) t = B.L (p t x))
  (q : ∀ f : X → ℝ, CMDiff ∞ f → h.localGamma d f =ᵐ[μ] B.G f f)
  (j : B.Commutes) (cd : B.CD R ρ κ N) (n : 0 < N) (y : 0 < ρ) (k : 0 ≤ κ)
include w e q j cd n y k

omit [FiniteDimensional ℝ E] in
theorem compact_LY :
    let b := 1 + 3*κ/(2*ρ)
    h.HasLY d p (A b N) (A b N * max 0 R) (delta b) := by
  intro b
  have i : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have z : 0 ≤ max 0 R := le_max_left _ _
  apply K.variable_kernel_LY h d m (cost_pos i n) z (delta_one i)
    (a:=coeff b (max 0 R)) (b:=errorTerm b N (max 0 R))
    (fun t ht l => control i n z ht l)
  intro t ht _ x
  have a : ∀ t > 0, ∀ y, 0 < p t x y := fun t ht => K.pos t ht x
  have r := Calculus.horizontal_bound (w x) a (e x) j
    (Calculus.lower_curvature cd (le_max_right 0 R)) n y ht
  have u := (Calculus.log_heat (w x) a (e x)).1.slice (show t ∈ Ioi 0 from ht)
  filter_upwards [q _ u] with v hv
  exact hv.le.trans (r v)

omit [FiniteDimensional ℝ E] in
theorem compact_poincare (hr : 0 < r) (hf : D.LocalDomain (closure (ball o r)) f) :
    let b := 1 + 3*κ/(2*ρ)
    let C := ballConstant (A b N) (delta b) (thetaA (A b N))
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√(A b N * max 0 R) * r)) *
        ∫ x in ball o r, √(h.localGamma d f x) ∂μ := by
  intro b
  have i : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have z := zero_lt_one.trans_le (delta_one i)
  have a : 0 < A b N := mul_pos z (cost_pos i n)
  exact K.poincare_one h d m a (mul_nonneg a.le (le_max_left _ _)) z
    (compact_LY h d K m w e q j cd n y k) hr hf

end BG
end Kernel
end
end LiYau.FormData.IsDirichlet
