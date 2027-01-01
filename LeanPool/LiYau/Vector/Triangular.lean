/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedCoordinates

/-! # Finite Picard iteration for triangular vector fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ : Type*} [Fintype κ]
variable {σ : κ → ℕ} {f : (κ → ℝ) → (κ → ℝ)}

/-- Dependence of each component only on coordinates of strictly lower degree. -/
def Triangular (σ : κ → ℕ) (f : (κ → ℝ) → (κ → ℝ)) :=
  ∀ i x y, (∀ j, σ j < σ i → x j = y j) → f x i = f y i

/-- The sequence of integral approximations to the triangular flow. -/
def iteration (f : (κ → ℝ) → (κ → ℝ)) : ℕ → ℝ × (κ → ℝ) → (κ → ℝ)
  | 0 => Prod.snd
  | n+1 => fun p i => p.2 i + ∫ s in (0:ℝ)..p.1, f (iteration f n (s,p.2)) i

omit [Fintype κ] in
theorem iteration_step (n : ℕ) (p : ℝ × (κ → ℝ)) (i : κ) :
    iteration f (n+1) p i = p.2 i + ∫ s in (0:ℝ)..p.1, f (iteration f n (s,p.2)) i := by
  rw [iteration]

omit [Fintype κ] in
theorem Triangular.stable (h : Triangular σ f) (n : ℕ) (p : ℝ × (κ → ℝ)) (i : κ)
    (l : σ i < n) : iteration f (n+1) p i = iteration f n p i := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    rw [iteration_step,iteration_step (f:=f) n p i]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    apply h i (iteration f (n+1) (t,p.2)) (iteration f n (t,p.2))
    intro j q
    exact ih _ j (by omega)

omit [Fintype κ] in
theorem Triangular.fixed [Finite κ] (h : Triangular σ f) :
    ∃ n : ℕ, ∀ (t : ℝ) (x : (κ → ℝ)) i,
      iteration f n (t,x) i = x i + ∫ s in (0:ℝ)..t, f (iteration f n (s,x)) i := by
  classical
  let _ := Fintype.ofFinite κ
  let n := Finset.univ.sup σ + 1
  refine ⟨n,fun t x i => (h.stable n (t,x) i ?_).symm.trans (iteration_step _ _ _)⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f:=σ) (Finset.mem_univ _))

theorem iteration_smooth (c : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteration f n) := by
  induction n with
  | zero => rw [iteration]; exact contDiff_snd
  | succ n ih =>
    apply contDiff_pi.mpr
    intro i
    let g : ℝ × (κ → ℝ) → ℝ → ℝ := fun p s => f (iteration f n (p.1*s,p.2)) i
    have d : ContDiff ℝ ∞ g.uncurry := by
      unfold g Function.uncurry
      fun_prop
    have m := ContDiff.parametric_integral (μ:=volume) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
      Ioc_subset_Icc_self (by simp) d
    have e : (fun p => iteration f (n+1) p i) =
        fun p : ℝ × (κ → ℝ) => p.2 i + p.1 • ∫ s in Ioc (0:ℝ) 1, g p s := by
      funext p
      rw [← intervalIntegral.integral_of_le zero_le_one]
      by_cases q : p.1 = 0
      · simp [iteration,q]
      unfold g
      rw [intervalIntegral.integral_comp_mul_left (fun s => f (iteration f n (s,p.2)) i) q,
        mul_zero,mul_one,smul_inv_smul₀ q]
      exact iteration_step _ _ _
    rw [e]
    exact (contDiff_pi.mp contDiff_snd i).add (contDiff_fst.smul m)


theorem Triangular.flow (h : Triangular σ f) (c : ContDiff ℝ ∞ f) :
    ∃ G : ℝ × (κ → ℝ) → (κ → ℝ), ContDiff ℝ ∞ G ∧ (∀ x, G (0,x) = x) ∧
      ∀ t x, HasDerivAt (fun s => G (s,x)) (f (G (t,x))) t := by
  obtain ⟨n,k⟩ := h.fixed
  refine ⟨_,iteration_smooth c n,fun x => ?_,fun t x => ?_⟩
  · ext i
    rw [k]
    simp
  apply hasDerivAt_pi.mpr
  intro i
  have b : Continuous (fun s : ℝ => f (iteration f n (s,x)) i) :=
    (continuous_apply i).comp (c.continuous.comp
      ((iteration_smooth c n).continuous.comp (continuous_id.prodMk continuous_const)))
  have d := intervalIntegral.integral_hasDerivAt_right (b.intervalIntegrable (0:ℝ) t)
    (b.stronglyMeasurableAtFilter _ _) b.continuousAt
  exact (d.const_add (x i)).congr_of_eventuallyEq (Eventually.of_forall fun s => k s x i)

end
end LiYau.VectorForm
