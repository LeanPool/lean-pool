/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad

/-!
# Definitions for truncation in the Sobolev graph

the relation
`IsTruncationOf k hk w z` saying that the graph element `z` is the truncation `T_k w` of `w`.
The spec's `truncW` (a choice from `exists_truncation`) is not a definition; its properties are
stated through this relation.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- `z` is the truncation `T_k w` of `w ∈ W^{1,r}(Ω)` at height `k > 0`: its value is
`T_k ∘ val w` and its gradient is `1_{|val w| < k} grad w`, both a.e. on `Ω`. -/
def IsTruncationOf {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (k : ℝ) (hk : 0 < k) (w z : SobolevSpace Ω r) : Prop :=
  ⇑z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w.value x)) ∧
    ⇑z.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |w.value x| < k then w.grad x else 0)

end PLaplace

end
