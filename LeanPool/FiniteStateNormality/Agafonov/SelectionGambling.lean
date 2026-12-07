/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NormalGambler
public import LeanPool.FiniteStateNormality.Agafonov.PositiveDensity
public import LeanPool.FiniteStateNormality.Agafonov.OutputTimes

/-!
# Selection Gambling
-/

@[expose] public section

namespace Agafonov.Selector
open Agafonov.PositiveGambler

/-- Every positive fair finite-state gambler has subexponential upper growth
on an infinite finite-state selection of a normal input. -/
theorem normal_selected_no_exponential_growth {b q : ℕ} (hb : 0 < b)
    (M : Selector (Fin b) (Fin q)) {x y : ℕ → Fin b}
    (hx : IsNormal x) (hI : M.InfiniteOutput x) (hy : M.Produces x y)
    {R : Type u} [Finite R] (G : PositiveGambler (Fin b) R) (r : R) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (G.capital r (prefixList y k)) / (k : ℝ) < ε := by
  let := Fintype.ofFinite R
  intro ε hε
  obtain ⟨c, hc, N₀, hN₀⟩ := M.normal_infinite_proper hx hI
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨N, hN⟩ := (lift M G).normal_no_exponential_growth hb
    (M.start, r) x hx (ε / c) (div_pos hε hcR)
  refine ⟨N + N₀ + 1, fun k hk => ?_⟩
  obtain ⟨n, hn⟩ := hI.exists_exact_length k
  have hkn : k ≤ n := by
    have h := M.select_length_le M.start (prefixList x n)
    simpa [hn] using h
  have hnN : N ≤ n := by omega
  have hnN₀ : N₀ ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hproper : n ≤ c * k := by simpa [hn] using hN₀ n hnN₀
  have hproperR : (n : ℝ) ≤ (c : ℝ) * k := by exact_mod_cast hproper
  have hcapital : (lift M G).capital (M.start, r) (prefixList x n) =
      G.capital r (prefixList y k) := by
    rw [capital_lift, hy n, hn]
  have hinput := hN n hnN
  rw [hcapital] at hinput
  have hcross := (div_lt_div_iff₀ hnR hcR).mp hinput
  have hupper := mul_le_mul_of_nonneg_left hproperR (le_of_lt hε)
  have hlog : Real.log (G.capital r (prefixList y k)) < ε * k := by
    nlinarith
  exact (div_lt_iff₀ hkR).mpr hlog

end Agafonov.Selector
