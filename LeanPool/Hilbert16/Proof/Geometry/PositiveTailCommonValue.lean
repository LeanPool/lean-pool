/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith

/-!
# A common positive value on two continuous backward tails

Elementary intermediate-value step in the saddle branch comparison, expanding
source §2.3, lines 232–250 and PROOF_ROUTE Section 2, items 3–4.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16.SeparatrixGap

/-- Continuous real tails converging to zero and positive at their finite endpoints
attain a common strictly positive value before those endpoints.

Source: the intermediate-value step of G05_SaddleRayTailIntersection; elementary
expansion of §2.3, lines 232–250. Choose half the smaller endpoint value. On each
tail convergence gives an earlier point below that value, and the intermediate
value theorem on the resulting compact interval gives a preimage.
-/
theorem positiveTailCommonValue {f g : ℝ → ℝ} {A B : ℝ}
    (hf : ContinuousOn f (Iic A)) (hg : ContinuousOn g (Iic B))
    (hf0 : Tendsto f atBot (𝓝 0)) (hg0 : Tendsto g atBot (𝓝 0))
    (hfA : 0 < f A) (hgB : 0 < g B) :
    ∃ a b : ℝ, a ≤ A ∧ b ≤ B ∧ 0 < f a ∧ f a = g b := by
  let c := min (f A) (g B) / 2
  have hc : 0 < c := div_pos (lt_min hfA hgB) (by norm_num)
  have hcf : c ≤ f A := by dsimp [c]; linarith [min_le_left (f A) (g B)]
  have hcg : c ≤ g B := by dsimp [c]; linarith [min_le_right (f A) (g B)]
  have hit (k : ℝ → ℝ) (T : ℝ) (hk : ContinuousOn k (Iic T))
      (hk0 : Tendsto k atBot (𝓝 0)) (hcT : c ≤ k T) :
      ∃ t ≤ T, k t = c := by
    obtain ⟨S, hS⟩ := eventually_atBot.mp ((tendsto_order.mp hk0).2 c hc)
    have hleft : k (min S T) ≤ c := (hS _ (min_le_left _ _)).le
    have hcont : ContinuousOn k (Icc (min S T) T) :=
      hk.mono (fun _ ht ↦ ht.2)
    obtain ⟨t, ht, hkt⟩ := intermediate_value_Icc (min_le_right S T) hcont ⟨hleft, hcT⟩
    exact ⟨t, ht.2, hkt⟩
  obtain ⟨a, ha, hfa⟩ := hit f A hf hf0 hcf
  obtain ⟨b, hb, hgb⟩ := hit g B hg hg0 hcg
  exact ⟨a, b, ha, hb, hfa ▸ hc, hfa.trans hgb.symm⟩

end Hilbert16.SeparatrixGap
