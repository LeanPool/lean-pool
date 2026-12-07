/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Relabel
public import LeanPool.FiniteStateNormality.Agafonov.StateVisits
public import LeanPool.FiniteStateNormality.Agafonov.OneStateRate

/-!
# State Decay
-/

@[expose] public section

namespace Agafonov.PositiveGambler
open Filter Topology
open scoped BigOperators
noncomputable section
variable {α : Type u} {Q : Type v} [Fintype α]

/-- The contribution of the bets placed at one state to prefix log capital. -/
def stateContribution (G : PositiveGambler α Q) (q : Q) (x : ℕ → α) (n : ℕ) : ℝ :=
  Real.log ((G.frozen q).capital () ((G.visitSelector q).select G.start (prefixList x n)))

theorem log_rate_eq_sum_state_rates [Fintype Q] (G : PositiveGambler α Q)
    (x : ℕ → α) (n : ℕ) :
    Real.log (G.capital G.start (prefixList x n)) / (n : ℝ) =
      ∑ q, G.stateContribution q x n / (n : ℝ) := by
  rw [G.log_capital_eq_sum_state_contributions]
  simp only [stateContribution, div_eq_mul_inv, Finset.sum_mul]

theorem stateContribution_no_exponential_growth {b : ℕ} [Finite Q]
    (G : PositiveGambler (Fin b) Q) (hb : 0 < b) (q : Q)
    (x : ℕ → Fin b) (hx : IsNormal x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.stateContribution q x n / (n : ℝ) < ε := by
  let := Fintype.ofFinite Q
  have h := (lift (G.visitSelector q) (G.frozen q)).normal_no_exponential_growth
    hb (G.start, ()) x hx
  simpa only [capital_lift, stateContribution] using h

/-- An infinitely visited nonneutral state contributes a uniformly negative input-time log rate. -/
theorem stateContribution_negative_rate {b : ℕ} [Finite Q]
    (G : PositiveGambler (Fin b) Q) (hb : 2 ≤ b) (q : Q)
    (x : ℕ → Fin b) (hx : IsNormal x)
    (hI : (G.visitSelector q).InfiniteOutput x)
    (hbad : ∃ a : Fin b, G.factor q a ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.stateContribution q x n / (n : ℝ) < -δ := by
  classical
  let := Fintype.ofFinite Q
  let M := G.visitSelector q
  let H := G.frozen q
  let K : ℕ → ℕ := fun n => (M.select M.start (prefixList x n)).length
  obtain ⟨y, hy⟩ := hI.exists_produces
  have hyn : IsNormal y := M.normal_output_of_finite hb hx hI hy
  have hb0 : 0 < b := by omega
  let μ : ℝ := H.unitMeanLog
  have hμ : μ < 0 := H.unitMeanLog_neg hb0 (by simpa [H, frozen] using hbad)
  have hKt : Tendsto K atTop atTop := hI.length_tendsto_atTop
  have hSC (n : ℕ) : G.stateContribution q x n =
      Real.log (H.capital () (prefixList y (K n))) := by
    change Real.log (H.capital () (M.select M.start (prefixList x n))) = _
    rw [hy n]
  have ht := (H.unit_log_rate_tendsto hb0 y hyn).comp hKt
  have hrate : Tendsto (fun n : ℕ => G.stateContribution q x n / (K n : ℝ))
      atTop (𝓝 μ) := by
    simpa only [Function.comp_def, ← hSC] using ht
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hrate.eventually (gt_mem_nhds (show μ < μ / 2 by linarith)))
  obtain ⟨c, hc, N₂, hN₂⟩ := M.normal_infinite_proper_of_finite hx hI
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨N₃, hN₃⟩ := hI 1
  let δ : ℝ := -((μ / 2) / c)
  have hδ : 0 < δ := by dsimp [δ]; exact neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hcR)
  refine ⟨δ, hδ, N₁ + N₂ + N₃ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hK1 : 1 ≤ K n := le_trans hN₃ (M.select_prefix_length_mono M.start x (by omega))
  have hKR : 0 < (K n : ℝ) := by exact_mod_cast hK1
  have hr := (div_lt_iff₀ hKR).mp (hN₁ n (by omega))
  have hp : (n : ℝ) ≤ (c : ℝ) * K n := by exact_mod_cast hN₂ n (by omega)
  have hr' := mul_lt_mul_of_pos_right hr hcR
  have hp' := mul_le_mul_of_nonpos_left hp (show μ / 2 ≤ 0 by linarith)
  have hcross : G.stateContribution q x n * c < (μ / 2) * n := by nlinarith
  have hresult := (div_lt_div_iff₀ hnR hcR).mpr hcross
  simpa only [δ, neg_neg] using hresult

end
end Agafonov.PositiveGambler
