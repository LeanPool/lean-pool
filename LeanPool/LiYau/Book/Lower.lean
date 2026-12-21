/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GraphClosure
public import LeanPool.LiYau.Book.Graph

/-! # Weak lower semicontinuity on the book graph -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
theorem lower {u : ℕ → Space N d} {v : Lp ℝ 2 (μ N d)} {C : ℕ → ℝ} {M : ℝ}
    (t : Tendsto (fun n => (form N d).j (u n)) atTop (𝓝 v))
    (b : ∀ n, (form N d).energy (u n) (u n) ≤ C n) (l : Tendsto C atTop (𝓝 M)) :
    ∃ a : Space N d, (form N d).j a = v ∧ (form N d).energy a a ≤ M :=
  (form N d).lower_of_graph_norm graph_norm t b l

end
end LiYau.Book
