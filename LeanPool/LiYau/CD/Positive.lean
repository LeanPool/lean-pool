/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.CD.Compact

/-! # Pointwise Li–Yau for positive smooth solutions under generalized CD -/

@[expose] public section

open Set Filter Topology Real
open scoped Manifold ContDiff
namespace LiYau.Curvature
noncomputable section
variable {X : Type*} [MetricSpace X]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [IsManifold I ∞ X]
local notation "Fn" => X → ℝ
variable {J : Set ℝ} {u g : ℝ → X → ℝ} {s t a b N R c κ ρ : ℝ} {x : X}

namespace Calculus
variable {D : Calculus I X}



open FormData.IsDirichlet.Kernel.BG
variable [CompactSpace X]

theorem positive (l : Smooth I (Ioi 0) u) (z : ∀ t > 0, ∀ x, 0 < u t x)
    (e : ∀ t > 0, timeD u t = D.L (u t)) (j : D.Commutes)
    (cd : D.CD R ρ κ N) (n : 0 < N) (p : 0 < ρ)
    (i : 0 < t) (x : X) :
    let b := 1 + 3*κ/(2*ρ)
    let f := log ∘ u t
    D.G f f x + (2*ρ/3)*t * D.Z f f x ≤
      coeff b R t * (timeD u t x / u t x) + errorTerm b N R t := by
  intro b f
  have g := log_heat l z e
  have a : b = 1+κ/(2*ρ/3) := by unfold b;field_simp
  have v := g.estimate j cd n (by positivity : 0 < 2*ρ/3) a (by ring) i x
  have w : timeD (fun s => log ∘ u s) t x = timeD u t x / u t x :=
    ((timeD_has (l t i x)).log (z t i x).ne').deriv
  rwa [w] at v

theorem horizontal_bound (l : Smooth I (Ioi 0) u) (z : ∀ t > 0, ∀ x, 0 < u t x)
    (e : ∀ t > 0, timeD u t = D.L (u t)) (j : D.Commutes)
    (cd : D.CD R ρ κ N) (n : 0 < N) (p : 0 < ρ)
    (i : 0 < t) (x : X) :
    let b := 1 + 3*κ/(2*ρ)
    let f := log ∘ u t
    D.G f f x ≤ coeff b R t * (timeD u t x / u t x) + errorTerm b N R t := by
  have a := D.Z_nonneg ((log_heat l z e).1.slice (show t ∈ Ioi 0 from i)) x
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) a)).trans
    (positive l z e j cd n p i x)

omit [IsManifold I ∞ X] [CompactSpace X] in
theorem lower_curvature (cd : D.CD R ρ κ N) {S : ℝ} (k : R ≤ S) : D.CD S ρ κ N := by
  intro f hf x a ha
  refine le_trans ?_ (cd f hf x a ha)
  have := D.G_nonneg hf x
  gcongr

end Calculus
end
end LiYau.Curvature
