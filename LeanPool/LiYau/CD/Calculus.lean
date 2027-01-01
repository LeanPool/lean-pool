/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.Notation
public import LeanPool.LiYau.Smooth.L2

/-! # Smooth diffusion calculus and the generalized curvature-dimension condition -/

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


/-- Joint smoothness of a time-dependent function on the indicated time strip. -/
def Smooth (I : ModelWithCorners ℝ E H) (J : Set ℝ) (u : ℝ → X → ℝ) : Prop :=
  ∀ t ∈ J, ∀ x, ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ u.uncurry (t,x)

omit [IsManifold I ∞ X] in
theorem Smooth.slice (l : Smooth I J u) (j : t ∈ J) : CMDiff ∞ (u t) :=
  fun x => (l t j x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

theorem Smooth.time (l : Smooth I J u) : Smooth I J (timeD u) :=
  fun t j x => timeD_smooth (l t j x)

/-- A second order operator and two first order forms on smooth functions.
The parameter rules say spatial differentiation commutes with time differentiation. -/
structure Calculus (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] where
  /-- The diffusion operator on smooth real functions. -/
  L : (X → ℝ) → X → ℝ
  /-- The horizontal first-order energy form. -/
  G : (X → ℝ) → (X → ℝ) → X → ℝ
  /-- The auxiliary vertical first-order energy form. -/
  Z : (X → ℝ) → (X → ℝ) → X → ℝ
  L_add : ∀ {f g : X → ℝ}, CMDiff ∞ f → CMDiff ∞ g → L (f+g) = L f + L g
  L_scale : ∀ (r : ℝ) {f : X → ℝ}, CMDiff ∞ f → L (r • f) = r • L f
  G_add : ∀ {f g v : X → ℝ}, CMDiff ∞ f → CMDiff ∞ g → CMDiff ∞ v →
    G f (g+v) = G f g + G f v
  G_scale : ∀ (r : ℝ) {f g : X → ℝ}, CMDiff ∞ f → CMDiff ∞ g →
    G f (r • g) = r • G f g
  Z_add : ∀ {f g v : X → ℝ}, CMDiff ∞ f → CMDiff ∞ g → CMDiff ∞ v →
    Z f (g+v) = Z f g + Z f v
  G_nonneg : ∀ {f : X → ℝ}, CMDiff ∞ f → ∀ x, 0 ≤ G f f x
  Z_nonneg : ∀ {f : X → ℝ}, CMDiff ∞ f → ∀ x, 0 ≤ Z f f x
  log_rule : ∀ {f : X → ℝ}, CMDiff ∞ f → (∀ x, 0 < f x) → ∀ x,
    L (log ∘ f) x + G (log ∘ f) (log ∘ f) x = L f x / f x
  L_smooth : ∀ {f : X → ℝ}, CMDiff ∞ f → CMDiff ∞ (L f)
  G_smooth : ∀ {J u}, IsOpen J → Smooth I J u → Smooth I J (fun t => G (u t) (u t))
  Z_smooth : ∀ {J u}, IsOpen J → Smooth I J u → Smooth I J (fun t => Z (u t) (u t))
  L_time : ∀ {J u}, IsOpen J → Smooth I J u → ∀ t ∈ J, ∀ x,
    HasDerivAt (fun s => L (u s) x) (L (timeD u t) x) t
  G_time : ∀ {J u}, IsOpen J → Smooth I J u → ∀ t ∈ J, ∀ x,
    HasDerivAt (fun s => G (u s) (u s) x) (2 * G (u t) (timeD u t) x) t
  Z_time : ∀ {J u}, IsOpen J → Smooth I J u → ∀ t ∈ J, ∀ x,
    HasDerivAt (fun s => Z (u s) (u s) x) (2 * Z (u t) (timeD u t) x) t
  maximum : ∀ {f g : X → ℝ}, CMDiff ∞ f → CMDiff ∞ g → ∀ x, (∀ y, f y ≤ f x) →
    L f x ≤ 0 ∧ G g f x = 0

namespace Calculus
variable (D : Calculus I X)

/-- The iteration of the given first-order form against the diffusion generator. -/
def iter (B : Fn → Fn → Fn) (f : Fn) (x : X) :=
  D.L (B f f) x / 2 - B f (D.L f) x

/-- The generalized curvature-dimension inequality for every positive vertical weight. -/
def CD (R ρ κ N : ℝ) : Prop :=
  ∀ f : Fn, CMDiff ∞ f → ∀ x, ∀ ν : ℝ, 0 < ν →
    (D.L f x)^2/N + (-R-κ/ν)*D.G f f x + ρ * D.Z f f x ≤
      D.iter D.G f x + ν * D.iter D.Z f x

/-- Compatibility of the two first-order forms on smooth diagonal arguments. -/
def Commutes : Prop :=
  ∀ f : Fn, CMDiff ∞ f → D.G f (D.Z f f) = D.Z f (D.G f f)

/-- The diffusion operator with first-order drift induced by the function f. -/
def drift (f v : Fn) (x : X) := D.L v x + 2 * D.G f v x

/-- The equation satisfied by the logarithm of a positive diffusive heat solution. -/
def LogHeat (J : Set ℝ) (g : ℝ → X → ℝ) : Prop :=
  Smooth I J g ∧ ∀ t ∈ J, timeD g t = D.L (g t) + D.G (g t) (g t)

end Calculus

end
end LiYau.Curvature
