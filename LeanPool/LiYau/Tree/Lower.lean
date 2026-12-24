/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GraphClosure
public import LeanPool.LiYau.Tree.Graph

/-! # Lower semicontinuity of the arclength graph energy -/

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
open Real
theorem lower {u : ℕ → T.Space} {v : Lp ℝ 2 ℓ} {C : ℕ → ℝ} {M : ℝ}
    (t : Tendsto (fun n => T.form.j (u n)) atTop (𝓝 v))
    (b : ∀ n, T.form.energy (u n) (u n) ≤ C n) (l : Tendsto C atTop (𝓝 M)) :
    ∃ a : T.Space, T.form.j a = v ∧ T.form.energy a a ≤ M :=
  T.form.lower_of_graph_norm graph_norm t b l

end Atlas
end Tree
end
end LiYau
