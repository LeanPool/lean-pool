/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Variation
public import LeanPool.LiYau.Form.EntropyLift

/-! # L² estimate for the error in the first variation of entropy -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a b : Lp ℝ 2 μ} {f g : X → ℝ}

theorem entropy_estimate {ε M N : ℝ} (he : 0 < ε) {k l : ℝ≥0}
    (i : LipschitzOnWith k (Fe ε) (Icc 0 M)) (j : LipschitzOnWith l (Fe1 ε) (Icc 0 M))
    {u v w z : X → ℝ} (hu : ∀ x, u x ∈ Icc 0 M) (hv : ∀ x, v x ∈ Icc 0 M)
    (hw : ∀ x, |w x| ≤ N) {U V W Z A B C : Lp ℝ 2 μ}
    (eu : ⇑U =ᵐ[μ] u) (ev : ⇑V =ᵐ[μ] v) (ew : ⇑W =ᵐ[μ] w) (ez : ⇑Z =ᵐ[μ] z)
    (ea : ⇑A =ᵐ[μ] fun x => Fe ε (u x)) (eb : ⇑B =ᵐ[μ] fun x => w x * Fe1 ε (u x))
    (ec : ⇑C =ᵐ[μ] fun x => Fe ε (v x)) :
    |(∫ x, z x * Fe ε (v x) ∂μ) - (∫ x, w x * Fe ε (u x) ∂μ) -
      (inner ℝ A Z + inner ℝ B V - (inner ℝ A W + inner ℝ B U))| ≤
      ((k:ℝ)+N*l)*(‖Z-W‖^2+‖V-U‖^2) := by
  exact variation_estimate (fun x => entropy_taylor he i j (hu x) (hv x) (hw x))
    eu ev ew ez ea eb ec

end
end LiYau.FormData.IsDirichlet
