/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Calculus

/-! # Uniform energy bounds for the horizontal derivatives -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
variable {u v : ℝ → 𝓓_{K}(E, ℝ)} {s t : ℝ}

/-- Differentiate a test family by the vector field at each parameter. -/
def act (Z : Fields E) (u : F) : F := fun r => diff (Z.val r) (u r)

theorem size_mul_uniform (a : Coefficients E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r, ∀ f : D, size ν (mul (a.val r) f) ≤ B * size ν f := by
  obtain ⟨B,h⟩ := a.property.bound K
  refine ⟨|B|,abs_nonneg _,fun r f => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (size_pos _))
  rw [size_sq,mul_pow,size_sq,dot_eq,dot_eq,← integral_const_mul]
  have i (g : D) : Integrable (fun x => g x * g x) ν :=
    (g.continuous.fun_mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  apply integral_mono (i _) ((i f).const_mul _)
  intro x
  simp only [Subelliptic.mul_apply,← sq,mul_pow]
  by_cases b : x ∈ K
  · have l : |(a.val r).val x| ≤ |B| := (h r x b).trans (le_abs_self B)
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs ((a.val r).val x)]; exact pow_le_pow_left₀ (abs_nonneg _) l _) (sq_nonneg _)
  simp [f.zero_on_compl b]

theorem coeff (a : Growth ν s u) (c : Coefficients E) :
    Growth ν s (fun r => mul (c.val r) (u r)) := by
  obtain ⟨B,_,h⟩ := size_mul_uniform (K := K) (ν := ν) c
  apply Rate.le (Rate.const_mul a B)
  intro r
  rw [abs_of_nonneg (size_pos _)]
  exact h _ _

variable [FiniteDimensional ℝ E] [Fintype ι] {X : ι → Fields E} {T : Fields E}
  {h : ι → ℝ → 𝓓_{K}(E, ℝ)}

theorem horizontal (p : ∀ r, Equation (T.val r) (fun i => (X i).val r) (u r) (v r) (fun i => h i r))
    (a : Growth ν s u) (b : Growth ν s v) (c : ∀ i, Growth ν s (h i)) (i : ι) :
    Growth ν s (act (X i) u) := by
  have l := Rate.sum fun j => ((Rate.sq (c j)).const_mul 2).add
    ((Rate.sq (coeff a (div (X j)))).const_mul 2)
  have k := ((((Rate.sq b).add (Rate.sq a)).add
    (Rate.sq (coeff a (div T)))).add l).const_mul 2
  apply Rate.of_sq (t := s+s) _ le_rfl
  apply k.le
  intro r
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (p r).horizontal i
end
end LiYau.Varying
