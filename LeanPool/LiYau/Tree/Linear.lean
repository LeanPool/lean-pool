/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Intrinsic
public import LeanPool.LiYau.Tree.Sufficiency

/-! # Li–Yau for the arclength form of a proper local tree -/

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
local instance positive : Measure.IsOpenPosMeasure ℓ := full_support
variable {R C A δ : ℝ}

/-- The heat kernel constructed from the resistance-form evaluation rows of the tree atlas. -/
def heatKernel (T : Atlas X) := (T.radial.resistance.rows T.dirichlet).kernel

theorem kernel (T : Atlas X) : T.dirichlet.Kernel T.heatKernel :=
  T.radial.resistance.kernel T.dirichlet

omit [ProperSpace X] [IsLocallyFiniteMeasure (μH[1] : Measure X)] in
theorem growth_pos (h : LinearGrowth ℓ R C) (i : 0 < R) : 0 < C := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have p := ENNReal.ofReal_pos.mp ((isOpen_ball.measure_pos ℓ
    (show (ball x R).Nonempty from ⟨x,mem_ball_self i⟩)).trans_le (h x R i (by linarith)))
  exact pos_of_mul_pos_left p i.le

/-- Finite-scale forward implication of thm:tree-linear, with no kernel, form
or resistance assumptions. -/
theorem li_yau (T : Atlas X) (L : LinearGrowth ℓ R C) (i : 0 < R) :
    T.dirichlet.HasLY T.dominant T.heatKernel (treeA C) (treeA C/R^2) (treeDelta C) :=
  T.radial.li_yau L T.intrinsic rfl (growth_pos L i).le i

theorem global (T : Atlas X) (L : ∀ x : X, ∀ r > 0, ℓ (ball x r) ≤ ENNReal.ofReal (C*r)) :
    T.dirichlet.HasLY T.dominant T.heatKernel (treeA C) 0 (treeDelta C) :=
  T.radial.global T.intrinsic rfl
    (growth_pos (R := 1) (C := C) (fun x r e _ => L x r e) one_pos).le L

theorem converse (T : Atlas X) (p : FourPoint X) (a : 0 < A) (d : 0 < δ) (i : 0 < R)
    (L : T.dirichlet.HasLY T.dominant T.heatKernel A (A / R ^ 2) δ) :
    LinearGrowth ℓ R ((inputCost A δ)^5 * (64 * inputCost A δ)) :=
  linear_of_LY T.dirichlet T.dominant T.intrinsic p T.kernel rfl a d i L

theorem global_converse (T : Atlas X) (p : FourPoint X) (a : 0 < A) (d : 0 < δ)
    (L : T.dirichlet.HasLY T.dominant T.heatKernel A 0 δ) :
    ∀ x : X, ∀ r > 0, ℓ (ball x r) ≤ ENNReal.ofReal (((inputCost A δ)^5 * (64
      * inputCost A δ))*r) :=
  fun x r i => T.converse p a d i ((T.kernel.LY_all_scales T.dirichlet T.dominant
    T.intrinsic a).mpr L _ i) x r i (by linarith)

end Atlas
end Tree
end
end LiYau
