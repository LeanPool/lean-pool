/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Reverse.Local

/-! # Uniform average Gowers norms for all sufficiently long intervals -/

@[expose] public section
open Filter Finset OAI.Erdos3
open scoped Topology

namespace Chowla
open Reverse

/-- The lower bound on the interval length works simultaneously for
every dyadic start scale at least as large as that length. -/
def AllLengths : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ X H : ℕ, K ≤ H → H ≤ X →
    (∑ n ∈ Ico X (2 * X), finiteSupportGowersNorm j (Ico 0 (H : ℤ))
      (fun x => (L (n + x.toNat) : ℂ))) / (X : ℝ) < ε

theorem AllLengths.localUniformity (ha : AllLengths) : LocalUniformity := by
  intro j hj ε hε
  obtain ⟨K, hK⟩ := ha j hj ε hε
  filter_upwards [eventually_ge_atTop K] with H hH
  filter_upwards [eventually_ge_atTop H] with X hX
  exact hK X H hH hX

/-- No rate of growth of the window length is required. -/
theorem AllLengths.tendsto (ha : AllLengths) {j : ℕ} (hj : 2 ≤ j)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Ico X (2 * X), finiteSupportGowersNorm j (Ico 0 (H X : ℤ))
        (fun x => (L (n + x.toNat) : ℂ))) / (X : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := ha j hj ε hε
  filter_upwards [hg.eventually (eventually_ge_atTop K), hle] with X hX hle'
  have hp : 0 ≤ dyadic X (blockNorm j (H X)) :=
    div_nonneg (sum_nonneg fun n _ => blockNorm_nonneg (by omega) _ n) (Nat.cast_nonneg _)
  change dist (dyadic X (blockNorm j (H X))) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact hK X _ hX hle'

end Chowla
