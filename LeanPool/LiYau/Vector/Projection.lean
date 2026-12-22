/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.CaloricLinear
public import LeanPool.LiYau.Vector.Test

/-! # Recovering the horizontal norm from scalar directional projections -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}

/-- The horizontal differential in the direction of a coefficient vector. -/
def proj (V : ι → Field I X) (α : ι → ℝ) (f : X → ℝ) (x : X) :=
  ∑ i, α i * horizontal (V i) f x

theorem proj_bound (V : ι → Field I X) (f : X → ℝ) (x : X)
    {α : ι → ℝ} (j : (∑ i, α i ^ 2) ≤ 1) :
    |proj V α f x| ≤ horizontalNorm V f x := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_abs,sq_sqrt (horizontalPair_nonneg _ _ _)]
  have g : ∑ i, horizontal (V i) f x ^ 2 = horizontalPair V f f x := by simp [sq,horizontalPair]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α
    (fun i => horizontal (V i) f x)).trans ((mul_le_of_le_one_left
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) j).trans_eq g)

theorem proj_max (V : ι → Field I X) (f : X → ℝ) (x : X) :
    ∃ α : ι → ℝ, (∑ i, α i^2) ≤ 1 ∧ proj V α f x = horizontalNorm V f x := by
  let G := horizontalNorm V f x
  have E : ∑ i, horizontal (V i) f x ^ 2 = G^2 := by
    unfold G horizontalNorm
    rw [sq_sqrt (horizontalPair_nonneg _ _ _)]
    simp [sq,horizontalPair]
  by_cases z : G = 0
  · exact ⟨0,by simp,by simpa [proj] using z.symm⟩
  refine ⟨fun i => horizontal (V i) f x / G,?_,?_⟩
  · simp only [div_pow,← Finset.sum_div,E,div_self (pow_ne_zero 2 z),le_refl]
  simp only [proj,div_mul_eq_mul_div,← sq,← Finset.sum_div,E]
  change G^2 / G = G
  field_simp

theorem proj_linear (V : ι → Field I X) (α : ι → ℝ) (c : CMDiffAt ∞ f x)
    (d : CMDiffAt ∞ g x) (m : ℝ) :
    proj V α (fun y => f y + m*g y) x = proj V α f x + m * proj V α g x := by
  simp only [proj,horizontal_linear _ c d,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Joint.proj_time [I.Boundaryless] (h : Joint I u t x)
    (V : ι → Field I X) (α : ι → ℝ) :
    HasDerivAt (fun s => proj V α (u s) x) (proj V α (VectorForm.dt u t) x) t :=
  HasDerivAt.fun_sum fun i _ => (h.exchange (V i)).const_mul _

end VectorForm
end
end LiYau
