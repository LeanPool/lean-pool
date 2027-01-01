/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Root

/-! # Uniform square-root estimates over a compact family of parameters -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace LiYau.DiffusionSymbol
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {a x y : E} {r : ℝ} {L : NNReal}

theorem root_uniform {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E × F → ℝ} (n : ∀ p, 0 ≤ g p) {K : Set F} (k : IsCompact K)
    (c : ∀ v, ContDiffAt ℝ 2 g (a, v)) :
    ∃ (C : ℝ) (U : Set E), U ∈ 𝓝 a ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ v ∈ K, √(g (y,v)) ≤ √(g (x,v)) + C * ‖y-x‖ := by
  classical
  choose L T t l using fun v => root_local n (c v)
  choose r p m using fun v => Metric.mem_nhds_iff.mp (t v)
  obtain ⟨B,h⟩ := k.elim_finite_subcover (fun v => ball v (r v))
    (fun _ => isOpen_ball) (fun v _ => mem_iUnion.mpr ⟨v,mem_ball_self (p v)⟩)
  let U := ⋂ v ∈ B, ball a (r v)
  refine ⟨∑ v ∈ B, |L v|,U,(biInter_finset_mem B).mpr (fun v _ => ball_mem_nhds _ (p v)),?_⟩
  intro x i y j v q
  obtain ⟨w,z,b⟩ := mem_iUnion₂.mp (h q)
  have f (x) (i : x ∈ U) : (x,v) ∈ T w := by
    apply m
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mem_iInter₂.mp i w z,b⟩
  have e := l w _ (f x i) _ (f y j)
  have d : ‖(y,v) - (x,v)‖ = ‖y-x‖ := by simp [Prod.norm_def]
  rw [d] at e
  have A := Finset.single_le_sum (f:=fun v => |L v|) (fun _ _ => abs_nonneg _) z
  exact e.trans (by gcongr; exact (le_abs_self _).trans A)

end
end LiYau.DiffusionSymbol
