/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedContextExcess
public import LeanPool.FiniteStateNormality.Agafonov.WeightedContextGambler
public import LeanPool.FiniteStateNormality.Agafonov.PostnikovaContext
public import LeanPool.FiniteStateNormality.Agafonov.TiltedWeights

/-!
# Weighted Gambling Converse
-/

@[expose] public section

namespace Agafonov
open Filter Topology
noncomputable section

/-- A fixed positive fair real-multiplier gambler gains exponentially infinitely often
on every nonnormal full-support input. The context has a proved positive limiting density.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem III.1(1) (part). -/
theorem exists_weighted_positive_log_gain {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (x : ℕ → Fin b) (hx : ¬ IsWeightedNormal α x) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q), G.Positive ∧
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        η * n ≤ Real.log (G.capital G.start (prefixList x n)) := by
  classical
  obtain ⟨m, u, a, ε, hε, hctx, hrec⟩ := exists_weighted_context_excess α x hx
  let p : ℝ := α.prob a
  let c : ℝ := α.wordMass (List.ofFn u)
  have hp : 0 < p := hα a
  have hc : 0 < c := α.wordMass_pos hα _
  have hp1 : p < 1 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hctx.eventually (gt_mem_nhds (show c < c + ε by linarith)))
    obtain ⟨n, hn, hv⟩ := hrec N
    have hu := hN n hn
    have hle : (blockCount x (List.ofFn u ++ [a]) n : ℝ) / n ≤
        (blockCount x (List.ofFn u) n : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast blockCount_extension_le x (List.ofFn u) a n
    change c * p + ε ≤ _ at hv
    nlinarith
  have htop : p < min 1 (p + ε / c) := lt_min hp1 (by have hd := div_pos hε hc; linarith)
  obtain ⟨q, hpq, hqtop⟩ := exists_between htop
  have hq : 0 < q := lt_trans hp hpq
  have hq1 : q < 1 := lt_of_lt_of_le hqtop (min_le_left _ _)
  have hqbound : q < p + ε / c := lt_of_lt_of_le hqtop (min_le_right _ _)
  have hqc : q * c < c * p + ε := by
    have hmul := mul_lt_mul_of_pos_right hqbound hc
    have hcancel : ε / c * c = ε := div_mul_cancel₀ _ (ne_of_gt hc)
    rw [add_mul, hcancel] at hmul
    nlinarith
  let A : ℝ := q / p
  let B : ℝ := (1 - q) / (1 - p)
  have hA : 0 < A := div_pos hq hp
  have hB : 0 < B := div_pos (by linarith) (by linarith)
  have hfair : α.prob a * A + (1 - α.prob a) * B = 1 := by
    change p * (q / p) + (1 - p) * ((1 - q) / (1 - p)) = 1
    field_simp [ne_of_gt hp, show 1 - p ≠ 0 by linarith]
    ring
  let g : ℝ := q * Real.log A + (1 - q) * Real.log B
  have hg : 0 < g := binary_tilt_log_growth_pos p q hp hp1 hq hq1 (ne_of_lt hpq)
  have hratio : B < A := by
    apply (div_lt_div_iff₀ (by linarith : 0 < 1 - p) hp).mpr
    nlinarith
  have hgap : 0 ≤ Real.log A - Real.log B :=
    sub_nonneg.mpr (le_of_lt (Real.log_lt_log hB hratio))
  let G₀ := weightedContextGambler α u (memoryWindow x m) a A B hA hB hfair
  let G := WeightedGambler.delay m G₀
  let η : ℝ := c * g / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hG : G.Positive := G₀.delay_positive m
    (weightedContextGambler_positive α u (memoryWindow x m) a A B hA hB hfair)
  refine ⟨_, inferInstance, G, hG, η, hη, ?_⟩
  intro N
  let U : ℕ → ℝ := fun n => (blockCount x (List.ofFn u) n : ℝ) / n
  let V : ℕ → ℝ := fun n => (blockCount x (List.ofFn u ++ [a]) n : ℝ) / n
  change Tendsto U atTop (𝓝 c) at hctx
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hctx.eventually (lt_mem_nhds (show c / 2 < c by linarith)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((Filter.Tendsto.const_mul q hctx).eventually (gt_mem_nhds hqc))
  obtain ⟨n, hn, hv⟩ := hrec (N + N₁ + N₂ + m + 1)
  have hn1 : 1 ≤ n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hu : c / 2 < U n := hN₁ n (by omega)
  have hqu : q * U n < c * p + ε := hN₂ n (by omega)
  change c * p + ε ≤ V n at hv
  have hvq : q * U n ≤ V n := le_trans (le_of_lt hqu) hv
  have herror : 0 ≤ (V n - q * U n) * (Real.log A - Real.log B) :=
    mul_nonneg (sub_nonneg.mpr hvq) hgap
  have hreturn : V n * Real.log A + (U n - V n) * Real.log B =
      U n * g + (V n - q * U n) * (Real.log A - Real.log B) := by
    dsimp [g]
    ring
  have hprofit : c / 2 * g ≤ V n * Real.log A + (U n - V n) * Real.log B := by
    rw [hreturn]
    exact le_trans (mul_le_mul_of_nonneg_right (le_of_lt hu) (le_of_lt hg))
      (le_add_of_nonneg_right herror)
  have hcap := weightedContextGambler_log_capital α u (memoryWindow x m) a A B hA hB hfair x n
  change Real.log (G₀.capital G₀.start (prefixList (fun i => x (m + i)) n)) = _ at hcap
  rw [← WeightedGambler.delay_capital_prefix m G₀ x n] at hcap
  change Real.log (G.capital G.start (prefixList x (m + n))) = _ at hcap
  have hscaled := mul_le_mul_of_nonneg_right hprofit (le_of_lt hnR)
  have hcapital_lower : η * (2 * (n : ℝ)) ≤
      Real.log (G.capital G.start (prefixList x (m + n))) := by
    have hl : η * (2 * (n : ℝ)) = (c / 2 * g) * n := by
      dsimp [η]
      ring
    have hr : (V n * Real.log A + (U n - V n) * Real.log B) * n =
        (blockCount x (List.ofFn u ++ [a]) n : ℝ) * Real.log A +
          ((blockCount x (List.ofFn u) n : ℝ) -
            (blockCount x (List.ofFn u ++ [a]) n : ℝ)) * Real.log B := by
      dsimp [U, V]
      field_simp [ne_of_gt hnR]
    rw [hcap, hl, ← hr]
    exact hscaled
  have hmnR : 0 < ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n)
  have hmn : ((m + n : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : m + n ≤ 2 * n)
  refine ⟨m + n, by omega, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left hmn hη.le) hcapital_lower

end
end Agafonov
