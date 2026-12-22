/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Linear

/-! # Scale-invariant Li–Yau iff one-dimensional Ahlfors regularity on real trees -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)
variable [Nontrivial X] [ProperSpace X] [GeodesicSpace X]
  [IsLocallyFiniteMeasure (μH[1] : Measure X)]
open FormData.IsDirichlet FormData.IsDirichlet.Kernel
attribute [local instance] positive
variable {R C A δ : ℝ}

/-- Uniform upper and lower linear growth bounds for one-dimensional Hausdorff measure. -/
def AhlforsOne (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : X, ∀ r > 0, ENNReal.ofReal r ≤ ediam (univ : Set X) →
    ENNReal.ofReal (c*r) ≤ μH[1] (ball x r) ∧ μH[1] (ball x r) ≤ ENNReal.ofReal (C*r)

omit [GeodesicSpace X] in
theorem all_radii (q : AhlforsOne X) :
    ∃ C : ℝ, ∀ x : X, ∀ r > 0, ℓ (ball x r) ≤ ENNReal.ofReal (C*r) := by
  obtain ⟨_,K,_,_,b⟩ := q
  by_cases e : ∀ r > (0:ℝ), ENNReal.ofReal r ≤ ediam (univ : Set X)
  · exact ⟨K,fun x r i => (b x r i (e r i)).2⟩
  push Not at e
  obtain ⟨R,i,j⟩ := e
  obtain ⟨u,v,k⟩ := exists_pair_ne X
  have t := dist_pos.mpr k
  have z (x y : X) (r : ℝ) (p : 0 < r) (s : ediam (univ : Set X) < ENNReal.ofReal r) :
      dist x y < r := by
    rw [← ENNReal.ofReal_lt_ofReal_iff p,← edist_dist]
    exact (edist_le_ediam_of_mem (mem_univ _) (mem_univ _)).trans_lt s
  let M := ℓ (closedBall u R)
  have f : M ≠ ⊤ := (isCompact_closedBall u R).measure_lt_top.ne
  refine ⟨max K (M.toReal/dist u v),fun x r p => ?_⟩
  rcases le_or_gt (ENNReal.ofReal r) (ediam (univ : Set X)) with h|h
  · exact (b x r p h).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) p.le))
  refine (measure_mono (show ball x r ⊆ closedBall u R from
    fun y _ => mem_closedBall.mpr (z y u R i j).le)).trans ?_
  refine (le_of_eq (ENNReal.ofReal_toReal f).symm).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (le_of_eq (div_mul_cancel₀ _ t.ne').symm)
    (mul_le_mul (le_max_right _ _) (z u v r p h).le t.le
      ((div_nonneg ENNReal.toReal_nonneg t.le).trans (le_max_right _ _)))

theorem scale_iff (T : Atlas X) (p : FourPoint X) :
    (∃ A δ : ℝ, 0 < A ∧ 1 ≤ δ ∧ T.dirichlet.HasLY T.dominant T.heatKernel A 0 δ) ↔
      AhlforsOne X := by
  constructor
  · rintro ⟨A,δ,a,d,L⟩
    have e := T.global_converse p a (zero_lt_one.trans_le d) L
    refine ⟨1/2,_,by norm_num,growth_pos (R := 1) (fun x r h _ => e x r h) one_pos,?_⟩
    intro x r h j
    rw [one_div,inv_mul_eq_div]
    exact ⟨Tree.lower x h j,e x r h⟩
  intro q
  obtain ⟨C,b⟩ := all_radii q
  exact ⟨_,_,output_pos (tree_one C),output_ge (tree_one C),T.global b⟩

end Atlas
end Tree
end
end LiYau
