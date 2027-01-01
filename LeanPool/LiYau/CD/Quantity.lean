/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import LeanPool.LiYau.CD.Evolution
public import LeanPool.LiYau.CD.Weights

/-! # Weighted logarithmic gradient and its parabolic differential inequality -/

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



omit [IsManifold I ∞ X] in
theorem scale_smooth {f : Fn} (r : ℝ) (i : CMDiff ∞ f) : CMDiff ∞ (r • f) :=
  (contMDiff_const (c:=r)).mul i

/-- The time-weighted curvature-dimension quantity for the local maximum argument. -/
def quantity (D : Calculus I X) (g : ℝ → X → ℝ) (a b R c t : ℝ) : Fn :=
  (t-a)^2 • D.G (g t) (g t) + (c*(t-a)^3) • D.Z (g t) (g t) +
    (-timeWeight b R (t-a)) • timeD g t

theorem LogHeat.space (h : D.LogHeat J g) (o : IsOpen J) (i : t ∈ J) (a b R c : ℝ) :
    CMDiff ∞ (D.quantity g a b R c t) := by
  unfold quantity
  exact ((scale_smooth _ ((D.G_smooth o h.1).slice i)).add
    (scale_smooth _ ((D.Z_smooth o h.1).slice i))).add
      (scale_smooth _ (h.1.time.slice i))

theorem LogHeat.drift (h : D.LogHeat J g) (o : IsOpen J) (i : t ∈ J) (a b R c : ℝ) (x : X) :
    D.drift (g t) (D.quantity g a b R c t) x =
      (t-a)^2 * D.drift (g t) (D.G (g t) (g t)) x +
      c*(t-a)^3 * D.drift (g t) (D.Z (g t) (g t)) x +
      (-timeWeight b R (t-a)) * D.drift (g t) (timeD g t) x := by
  have f := h.1.slice i
  have l := (D.G_smooth o h.1).slice i
  have k := (D.Z_smooth o h.1).slice i
  have v := h.1.time.slice i
  unfold quantity
  rw [drift_add f ((scale_smooth ((t-a)^2) l).add (scale_smooth (c*(t-a)^3) k))
    (scale_smooth (-timeWeight b R (t - a)) v),
    drift_add f (scale_smooth ((t - a) ^ 2) l) (scale_smooth (c * (t - a) ^ 3) k),
    drift_scale f l,drift_scale f k,drift_scale f v]

theorem LogHeat.bound (h : D.LogHeat J g) (o : IsOpen J) (u : D.Commutes)
    (cd : D.CD R ρ κ N) (n : 0 < N) (p : 0 < c) (j : b = 1 + κ / c) (k : 3 * c = 2 * ρ)
    (i : t ∈ J) (y : a < t) (x : X) :
    ∃ d, HasDerivAt (fun s => D.quantity g a b R c s x) d t ∧
      d ≤ D.drift (g t) (D.quantity g a b R c t) x + N/2 * (b+R*(t-a))^2 := by
  have e := (hasDerivAt_id' t).sub_const a
  have z := (((e.pow 2).mul (h.horizontal o i x)).add
    (((e.pow 3).const_mul c).mul (h.vertical o u i x))).add
    (((weight_deriv b R (t-a)).comp t e).neg.mul (h.time o i x))
  refine ⟨_,z,?_⟩
  have q := square_bound n p (sub_pos.mpr y) j k (congrFun (h.2 t i) x)
    (cd (g t) (h.1.slice i) x (c*(t-a)) (mul_pos p (sub_pos.mpr y)))
  rw [h.drift o i]
  norm_num [Pi.pow_apply]
  linarith only [q]

end Calculus
end
end LiYau.Curvature
