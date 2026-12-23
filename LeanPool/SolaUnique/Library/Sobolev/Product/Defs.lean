/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad

/-!
# Definitions for products in the Sobolev graph

the relation
`IsMulOf η H w z` saying that the graph element `z` is the product `η w` of `w` with the function
`η` of gradient `H`. The spec's `mulW η` (a choice from `exists_mul_w1infty`) is not a definition;
its properties are stated through this relation.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- `z` is the product `η w` of `w ∈ W^{1,r}(Ω)` with the function `η` of gradient `H`: its value
is `η · val w` and its gradient is `η · grad w + val w · H`, both a.e. on `Ω`
(the spec's `z matches (val η * val w, prodGrad (val η) (val w) (grad η) (grad w))`). -/
def IsMulOf {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (η : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)) (w z : SobolevSpace Ω r) : Prop :=
  ⇑z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => η x * w.value x) ∧
    (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => η x • WithLp.ofLp (w.grad x) + w.value x • H x)

end PLaplace

end
