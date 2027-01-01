/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedFlow

/-! # The parameterized differential equation and coordinatewise uniqueness -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ : Type*} [Fintype κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {σ : κ → ℕ}

namespace Graded
variable {m : ℕ} {f : (κ → ℝ) → (κ → ℝ)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → (κ → ℝ) → (κ → ℝ)} {x : E} {t : ℝ} {y : κ → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem solve_step (h : Triangular σ (F x)) (y : Z) (t : ℝ) (i : κ) :
    solve σ F x y t i = y i + ∫ s in (0:ℝ)..t, F x (solve σ F x y s) i :=
  (h.stable _ (t,y) i (Nat.lt_succ_of_le (Finset.le_sup (f:=σ) (Finset.mem_univ _)))).symm.trans
    (iteration_step _ _ _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem solve_zero (h : Triangular σ (F x)) (y : Z) : solve σ F x y 0 = y := by
  ext i
  rw [solve_step h]
  simp

theorem solve_deriv (h : Triangular σ (F x)) (c : ContDiff ℝ ∞ F.uncurry)
    (y : Z) (t : ℝ) :
    HasDerivAt (solve σ F x y) (F x (solve σ F x y t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have g : Continuous (solve σ F x y) :=
    (solve_smooth σ c).continuous.comp
      (f:=fun s : ℝ => (x,y,s)) (by fun_prop)
  have b : Continuous (fun s : ℝ => F x (solve σ F x y s) i) :=
    (continuous_apply i).comp (c.continuous.comp (f := fun s => (x, solve σ F x y s))
      (continuous_const.prodMk g))
  have d := intervalIntegral.integral_hasDerivAt_right (b.intervalIntegrable (0:ℝ) t)
    (b.stronglyMeasurableAtFilter _ _) b.continuousAt
  exact (d.const_add (y i)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => solve_step h y s i)

omit [Fintype κ] in
theorem triangular_agree {G : ℝ → Z → Z} (h : ∀ t, Triangular σ (G t))
    {u v : ℝ → Z} (p : ∀ t, HasDerivAt u (G t (u t)) t)
    (q : ∀ t, HasDerivAt v (G t (v t)) t) (e : u 0 = v 0)
    (n : ℕ) (i : κ) (l : σ i < n) (t : ℝ) : u t i = v t i := by
  induction n generalizing i t with
  | zero => omega
  | succ n ih =>
    let g : ℝ → ℝ := fun s => u s i - v s i
    have d (s : ℝ) : HasDerivAt g 0 s := by
      have m := ((hasDerivAt_pi.mp (p s)) i).sub ((hasDerivAt_pi.mp (q s)) i)
      rw [h s i (u s) (v s) (fun k a => ih k (by omega) s),sub_self] at m
      exact m
    have r := isOpen_univ.is_const_of_deriv_eq_zero (f:=g) isPreconnected_univ
      (fun z _ => (d z).differentiableAt.differentiableWithinAt)
      (fun z _ => (d z).deriv) (mem_univ t) (mem_univ 0)
    simpa [g,e,sub_eq_zero] using r

omit [Fintype κ] in
theorem triangular_unique {G : ℝ → Z → Z} (h : ∀ t, Triangular σ (G t))
    {u v : ℝ → Z} (p : ∀ t, HasDerivAt u (G t (u t)) t)
    (q : ∀ t, HasDerivAt v (G t (v t)) t) (e : u 0 = v 0) : u = v := by
  ext t i
  exact triangular_agree h p q e (σ i+1) i (by omega) t

end Graded

end
end LiYau.VectorForm
