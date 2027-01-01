/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import LeanPool.LiYau.CD.Calculus

/-! # Evolution of the logarithmic derivatives under the drifted heat operator -/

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
theorem log_heat (l : Smooth I J u) (n : ∀ t ∈ J, ∀ x, 0 < u t x)
    (e : ∀ t ∈ J, timeD u t = D.L (u t)) : D.LogHeat J (fun t => log ∘ u t) := by
  constructor
  · intro t j x
    exact (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr
      (n t j x).ne')).comp (t,x) (l t j x)
  intro t j
  ext x
  exact ((timeD_has (l t j x)).log (n t j x).ne').deriv.trans (by
    rw [e t j];exact (D.log_rule (l.slice j) (n t j) x).symm)

omit [IsManifold I ∞ X] in
theorem LogHeat.time (h : D.LogHeat J g) (o : IsOpen J) (i : t ∈ J) (x : X) :
    HasDerivAt (fun s => timeD g s x) (D.drift (g t) (timeD g t) x) t := by
  change HasDerivAt (fun s => timeD g s x)
    (D.L (timeD g t) x + 2 * D.G (g t) (timeD g t) x) t
  apply HasDerivAt.congr_of_eventuallyEq ((D.L_time o h.1 t i x).add (D.G_time o h.1 t i x))
  filter_upwards [o.mem_nhds i] with s j
  exact congrFun (h.2 s j) x

omit [IsManifold I ∞ X] in
theorem LogHeat.horizontal (h : D.LogHeat J g) (o : IsOpen J) (i : t ∈ J) (x : X) :
    HasDerivAt (fun s => D.G (g s) (g s) x)
      (D.drift (g t) (D.G (g t) (g t)) x - 2*D.iter D.G (g t) x) t := by
  have j := h.1.slice i
  apply (D.G_time o h.1 t i x).congr_deriv
  rw [h.2 _ i,D.G_add j (D.L_smooth j) ((D.G_smooth o h.1).slice i),Pi.add_apply,drift,iter]
  ring

omit [IsManifold I ∞ X] in
theorem LogHeat.vertical (h : D.LogHeat J g) (o : IsOpen J) (u : D.Commutes)
    (i : t ∈ J) (x : X) :
    HasDerivAt (fun s => D.Z (g s) (g s) x)
      (D.drift (g t) (D.Z (g t) (g t)) x - 2*D.iter D.Z (g t) x) t := by
  have j := h.1.slice i
  apply (D.Z_time o h.1 t i x).congr_deriv
  rw [h.2 _ i,D.Z_add j (D.L_smooth j) ((D.G_smooth o h.1).slice i),Pi.add_apply,drift,iter,
    u _ j]
  ring

omit [IsManifold I ∞ X] in
theorem drift_add {f u v : Fn} (h : CMDiff ∞ f) (j : CMDiff ∞ u) (k : CMDiff ∞ v) (x : X) :
    D.drift f (u+v) x = D.drift f u x + D.drift f v x := by
  simp only [drift,D.L_add j k,D.G_add h j k,Pi.add_apply];ring

omit [IsManifold I ∞ X] in
theorem drift_scale {f u : Fn} (h : CMDiff ∞ f) (j : CMDiff ∞ u) (r : ℝ) (x : X) :
    D.drift f (r • u) x = r * D.drift f u x := by
  simp only [drift,D.L_scale r j,D.G_scale r h j,Pi.smul_apply,smul_eq_mul];ring

end Calculus
end
end LiYau.Curvature
