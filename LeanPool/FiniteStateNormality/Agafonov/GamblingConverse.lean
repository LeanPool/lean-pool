/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.UniformFrequency
public import LeanPool.FiniteStateNormality.Agafonov.TiltedWeights
public import LeanPool.FiniteStateNormality.Agafonov.DelayedGambler
public import LeanPool.FiniteStateNormality.Agafonov.ContextGambler

/-!
# Gambling Converse
-/

@[expose] public section

namespace Agafonov
open Filter Topology

/-- The converse gambling characterization: failure of normality produces recurrent
positive exponential log growth for a strictly positive fair finite-state strategy. -/
theorem isNormal_of_no_exponential_growth {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b)
    (h : ∀ (Q : Type) [Fintype Q] (G : PositiveGambler (Fin b) Q),
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Real.log (G.capital G.start (prefixList x n)) / (n : ℝ) < η) :
    IsNormal x := by
  classical
  by_contra hx
  have hbNat : 0 < b := by omega
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  obtain ⟨m, u, a, ε, hε, hctx, hrec⟩ := exists_context_excess hbNat x hx
  let p : ℝ := (b : ℝ)⁻¹
  let c : ℝ := ((b : ℝ)^m)⁻¹
  have hp : 0 < p := inv_pos.mpr (by linarith)
  have hp1 : p < 1 := (inv_lt_one₀ (by linarith : 0 < (b : ℝ))).mpr hbR
  have hc : 0 < c := inv_pos.mpr (pow_pos (by linarith) _)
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
  have hfair : A + ((b : ℝ) - 1) * B = b := by
    simpa [A, B, p] using two_symbol_tilt_fair hb q
  let g : ℝ := q * Real.log A + (1 - q) * Real.log B
  have hg : 0 < g := binary_tilt_log_growth_pos p q hp hp1 hq hq1 (ne_of_lt hpq)
  have hratio : B < A := by
    apply (div_lt_div_iff₀ (by linarith : 0 < 1 - p) hp).mpr
    nlinarith
  have hgap : 0 ≤ Real.log A - Real.log B :=
    sub_nonneg.mpr (le_of_lt (Real.log_lt_log hB hratio))
  let G₀ := contextGambler u (memoryWindow x m) a A B hA hB hfair
  let G := PositiveGambler.delay m G₀
  let η : ℝ := c * g / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := h _ G η hη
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
  have hpow : ((b : ℝ)^(m + 1))⁻¹ = c * p := by
    dsimp [c, p]
    rw [pow_succ, mul_inv_rev]
    ring
  change ((b : ℝ)^(m + 1))⁻¹ + ε ≤ V n at hv
  rw [hpow] at hv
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
  have hcap := contextGambler_log_capital u (memoryWindow x m) a A B hA hB hfair x n
  change Real.log (G₀.capital G₀.start (prefixList (fun i => x (m + i)) n)) = _ at hcap
  rw [← PositiveGambler.delay_capital_prefix m G₀ x n] at hcap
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
  have hsmall := (div_lt_iff₀ hmnR).mp (hN (m + n) (by omega))
  have hcapital_upper : Real.log (G.capital G.start (prefixList x (m + n))) <
      η * (2 * (n : ℝ)) :=
    lt_of_lt_of_le hsmall (mul_le_mul_of_nonneg_left hmn (le_of_lt hη))
  exact (not_lt_of_ge hcapital_lower) hcapital_upper

end Agafonov
