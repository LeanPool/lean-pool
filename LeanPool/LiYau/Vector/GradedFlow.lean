/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedDegree

/-! # Smooth dependence on parameters for triangular vector fields -/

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

/-- The flow candidate obtained by Picard iteration up to one step beyond the largest weight. -/
def solve (σ : κ → ℕ) (F : E → Z → Z) (x : E) (y : Z) (t : ℝ) : Z :=
  iteration (F x) (Finset.univ.sup σ + 1) (t,y)

theorem iter_smooth (c : ContDiff ℝ ∞ F.uncurry) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : E × Z × ℝ => iteration (F z.1) n (z.2.2,z.2.1)) := by
  induction n with
  | zero => simp only [iteration]; fun_prop
  | succ n ih =>
    apply contDiff_pi.mpr
    intro i
    let g : (E × Z × ℝ) → ℝ → ℝ :=
      fun z s => F z.1 (iteration (F z.1) n (z.2.2*s,z.2.1)) i
    have d : ContDiff ℝ ∞ g.uncurry := by
      apply (contDiff_apply ℝ (fun _ : κ => ℝ) i).comp
        (f:=fun z : (E × Z × ℝ) × ℝ => F z.1.1 (iteration (F z.1.1) n (z.1.2.2*z.2,z.1.2.1)))
      exact c.comp (((contDiff_fst.comp contDiff_fst)).prodMk
        (ih.comp (f:=fun z : (E × Z × ℝ) × ℝ => (z.1.1,z.1.2.1,z.1.2.2*z.2)) (by fun_prop)))
    have m := ContDiff.parametric_integral (μ:=volume) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
      Ioc_subset_Icc_self (by simp) d
    have e : (fun z : E × Z × ℝ => iteration (F z.1) (n+1) (z.2.2,z.2.1) i) =
        fun z : E × Z × ℝ => z.2.1 i + z.2.2 • ∫ s in Ioc (0:ℝ) 1, g z s := by
      funext z
      rw [← intervalIntegral.integral_of_le zero_le_one]
      by_cases q : z.2.2 = 0
      · simp [iteration,q]
      unfold g
      rw [intervalIntegral.integral_comp_mul_left
        (fun s => F z.1 (iteration (F z.1) n (s,z.2.1)) i) q,
        mul_zero,mul_one,smul_inv_smul₀ q]
      exact iteration_step _ _ _
    rw [e]
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : E × Z × ℝ => z.2.1 i)).add
      ((by fun_prop : ContDiff ℝ ∞ (fun z : E × Z × ℝ => z.2.2)).smul m)

theorem solve_smooth (σ : κ → ℕ) (c : ContDiff ℝ ∞ F.uncurry) :
    ContDiff ℝ ∞ (fun z : E × Z × ℝ => solve σ F z.1 z.2.1 z.2.2) :=
  iter_smooth c _

end Graded

end
end LiYau.VectorForm
