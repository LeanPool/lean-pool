/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteBetting
public import Mathlib.Data.Set.Finite.Basic
public import LeanPool.FiniteStateNormality.Agafonov.PositiveDensity
public import LeanPool.FiniteStateNormality.Agafonov.OutputTimes
public import LeanPool.FiniteStateNormality.Agafonov.GamblingConverse

/-!
# Finite Selected States
-/

@[expose] public section

namespace Agafonov.Selector
open Agafonov.PositiveGambler

/-- A proper selection from a normal input obstructs every finite-state gambler
when only the selecting states are finite. Nonselecting states are unrestricted. -/
theorem normal_selected_no_exponential_growth_of_finite_keep {b : ℕ} {Q : Type v} (hb : 0 < b)
    (M : Selector (Fin b) Q) (hfinite : {q | M.keep q = true}.Finite) {x y : ℕ → Fin b}
    (hx : IsNormal x) (hp : ProperOutput M x) (hy : M.Produces x y)
    {R : Type u} [Finite R] (G : PositiveGambler (Fin b) R) (r : R) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log (G.capital r (prefixList y k)) / (k : ℝ) < ε := by
  classical
  let := Fintype.ofFinite R
  intro ε hε
  let s := hfinite.toFinset ×ˢ (Finset.univ : Finset R)
  have hneutral : ∀ qr : Q × R, qr ∉ s → ∀ a, (lift M G).factor qr a = 1 := by
    intro qr hqr a
    have hk : M.keep qr.1 ≠ true := by
      intro hk
      exact hqr (Finset.mem_product.mpr ⟨hfinite.mem_toFinset.mpr hk, Finset.mem_univ _⟩)
    simp [lift, hk]
  have hI := hp.infiniteOutput
  obtain ⟨c, hc, N₀, hN₀⟩ := hp
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨N, hN⟩ := (lift M G).normal_no_exponential_growth_of_finite_betting s hneutral hb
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

/-- The finite-selected-state preservation theorem, uniform in every finite base.
No finiteness of the whole state space and no bounded-gap condition are assumed. -/
theorem normal_output_of_finite_keep {b : ℕ} {Q : Type v} (hb : 2 ≤ b)
    (M : Selector (Fin b) Q) (hfinite : {q | M.keep q = true}.Finite)
    {x y : ℕ → Fin b} (hx : IsNormal x) (hp : ProperOutput M x) (hy : M.Produces x y) :
    IsNormal y := by
  apply isNormal_of_no_exponential_growth hb y
  intro R _ G
  exact M.normal_selected_no_exponential_growth_of_finite_keep (by omega) hfinite hx hp hy G G.start

end Agafonov.Selector
