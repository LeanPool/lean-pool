/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Ahlfors
public import LeanPool.LiYau.Form.WeakIffLY

/-! # Li–Yau for all positive weak solutions on arclength trees -/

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

theorem weak_li_yau (T : Atlas X) (L : LinearGrowth ℓ R C) (i : 0 < R) :
    T.dirichlet.WeakLY T.dominant (treeA C) (treeA C/R^2) (treeDelta C) :=
  (T.kernel.weak_LY_iff T.dominant T.intrinsic (output_pos (tree_one C))
    (div_nonneg (output_pos (tree_one C)).le (sq_nonneg _))
    (zero_lt_one.trans_le (output_ge (tree_one C)))).mp (T.li_yau L i)

theorem weak_global (T : Atlas X) (L : ∀ x : X, ∀ r > 0, ℓ (ball x r) ≤ ENNReal.ofReal (C*r)) :
    T.dirichlet.WeakLY T.dominant (treeA C) 0 (treeDelta C) :=
  (T.kernel.weak_LY_iff T.dominant T.intrinsic (output_pos (tree_one C))
    le_rfl (zero_lt_one.trans_le (output_ge (tree_one C)))).mp (T.global L)

theorem scale_weak_iff (T : Atlas X) (p : FourPoint X) :
    (∃ A δ : ℝ, 0 < A ∧ 1 ≤ δ ∧ T.dirichlet.WeakLY T.dominant A 0 δ) ↔ AhlforsOne X := by
  constructor
  · rintro ⟨A,δ,a,d,L⟩
    exact (T.scale_iff p).mp ⟨A,δ,a,d,T.kernel.of_weak_LY T.dominant L⟩
  intro q
  obtain ⟨C,b⟩ := all_radii q
  exact ⟨_,_,output_pos (tree_one C),output_ge (tree_one C),T.weak_global b⟩

end Atlas
end Tree
end
end LiYau
