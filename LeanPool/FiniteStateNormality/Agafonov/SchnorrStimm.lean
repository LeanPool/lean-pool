/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NonnegativeGambler
public import LeanPool.FiniteStateNormality.Agafonov.StrongPositive

/-!
# Schnorr Stimm
-/

@[expose] public section

namespace Agafonov
namespace PositiveGambler
variable {α : Type u} {Q : Type v} [Fintype α]

theorem capital_prefix_succ (G : PositiveGambler α Q) (x : ℕ → α) (n : ℕ) :
    G.capital G.start (prefixList x (n + 1)) = G.capital G.start (prefixList x n) *
      G.factor (G.run G.start (prefixList x n)) (x n) := by
  rw [prefix_add, capital_append]
  simp [prefixList, capital]

end PositiveGambler

namespace NonnegativeGambler
open Filter Topology
noncomputable section
variable {b : ℕ} {Q : Type u}

open Classical in
theorem positiveVersion_factor_of_positiveState (G : NonnegativeGambler (Fin b) Q)
    (q : Q) (hq : G.PositiveState q) (a : Fin b) :
    G.positiveVersion.factor q a = G.factor q a := by
  simp [positiveVersion, hq]

open Classical in
/-- On the eventual positive part of a run, neutralization changes log capital by a fixed
  constant. -/
theorem log_difference_constant (G : NonnegativeGambler (Fin b) Q) (x : ℕ → Fin b)
    (hcap : ∀ n, 0 < G.capital G.start (prefixList x n)) (N : ℕ)
    (hstate : ∀ n : ℕ, N ≤ n → G.PositiveState (G.run G.start (prefixList x n))) :
    ∀ n : ℕ, N ≤ n →
      Real.log (G.capital G.start (prefixList x n)) -
        Real.log (G.positiveVersion.capital G.positiveVersion.start (prefixList x n)) =
      Real.log (G.capital G.start (prefixList x N)) -
        Real.log (G.positiveVersion.capital G.positiveVersion.start (prefixList x N)) := by
  let H := G.positiveVersion
  let Z : ℕ → ℝ := fun n => Real.log (G.capital G.start (prefixList x n)) -
    Real.log (H.capital H.start (prefixList x n))
  have hstep (n : ℕ) (hn : N ≤ n) : Z (n + 1) = Z n := by
    have hp : 0 < G.factor (G.run G.start (prefixList x n)) (x n) := hstate n hn (x n)
    have hf : H.factor (H.run H.start (prefixList x n)) (x n) =
        G.factor (G.run G.start (prefixList x n)) (x n) :=
      G.positiveVersion_factor_of_positiveState _ (hstate n hn) _
    dsimp [Z]
    rw [G.capital_prefix_succ, H.capital_prefix_succ, hf,
      Real.log_mul (ne_of_gt (hcap n)) (ne_of_gt hp),
      Real.log_mul (ne_of_gt (H.capital_pos H.start _)) (ne_of_gt hp)]
    ring
  intro n hn
  change Z n = Z N
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show N + (d + 1) = (N + d) + 1 by omega, hstep (N + d) (by omega), ih (by omega)]

open Classical in
/-- Transfer a negative log rate through the fixed initial capital ratio. -/
theorem negative_log_rate_of_positiveVersion (G : NonnegativeGambler (Fin b) Q)
    (x : ℕ → Fin b) (hcap : ∀ n, 0 < G.capital G.start (prefixList x n))
    (N₀ : ℕ) (hstate : ∀ n : ℕ, N₀ ≤ n → G.PositiveState (G.run G.start (prefixList x n)))
    (h : ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (G.positiveVersion.capital G.positiveVersion.start (prefixList x n)) / n < -ρ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (G.capital G.start (prefixList x n)) / n < -ρ := by
  obtain ⟨ρ, hρ, N₁, hN₁⟩ := h
  let H := G.positiveVersion
  let C : ℝ := Real.log (G.capital G.start (prefixList x N₀)) -
    Real.log (H.capital H.start (prefixList x N₀))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat C).eventually
      (gt_mem_nhds (show (0 : ℝ) < ρ / 2 by positivity)))
  refine ⟨ρ / 2, by positivity, N₀ + N₁ + N₂, fun n hn => ?_⟩
  have hd := G.log_difference_constant x hcap N₀ hstate n (by omega)
  have he : Real.log (G.capital G.start (prefixList x n)) =
      Real.log (H.capital H.start (prefixList x n)) + C := by
    change Real.log (G.capital G.start (prefixList x n)) -
      Real.log (H.capital H.start (prefixList x n)) = C at hd
    linarith
  rw [he, add_div]
  have h₁ := hN₁ n (by omega)
  have h₂ := hN₂ n (by omega)
  change Real.log (H.capital H.start (prefixList x n)) / (n : ℝ) < -ρ at h₁
  linarith

open Classical in
theorem eventual_exp_bound_of_negative_log_rate (G : NonnegativeGambler (Fin b) Q)
    (x : ℕ → Fin b) (hcap : ∀ n, 0 < G.capital G.start (prefixList x n))
    (h : ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (G.capital G.start (prefixList x n)) / (n : ℝ) < -ρ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) ≤ r ^ n := by
  obtain ⟨ρ, hρ, N, hN⟩ := h
  refine ⟨Real.exp (-ρ), Real.exp_pos _, ?_, max N 1, fun n hn => ?_⟩
  · simpa using Real.exp_lt_exp.mpr (show -ρ < 0 by linarith)
  · have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
    have he := Real.exp_lt_exp.mpr ((div_lt_iff₀ hnR).mp (hN n hnN))
    have hpow : Real.exp (-ρ * (n : ℝ)) = (Real.exp (-ρ)) ^ n := by
      rw [mul_comm, Real.exp_natCast_mul]
    rw [Real.exp_log (hcap n), hpow] at he
    exact le_of_lt he

open Classical in
theorem eventual_constant_of_positiveVersion (G : NonnegativeGambler (Fin b) Q)
    (x : ℕ → Fin b) (N₀ : ℕ)
    (hstate : ∀ n : ℕ, N₀ ≤ n → G.PositiveState (G.run G.start (prefixList x n)))
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.positiveVersion.capital G.positiveVersion.start (prefixList x n) =
        G.positiveVersion.capital G.positiveVersion.start (prefixList x (n + 1))) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) = G.capital G.start (prefixList x (n + 1)) := by
  obtain ⟨N₁, hN₁⟩ := h
  let H := G.positiveVersion
  refine ⟨N₀ + N₁, fun n hn => ?_⟩
  have hh := hN₁ n (by omega)
  rw [PositiveGambler.capital_prefix_succ] at hh
  have hfac : H.factor (H.run H.start (prefixList x n)) (x n) = 1 := by
    apply mul_left_cancel₀ (ne_of_gt (H.capital_pos H.start (prefixList x n)))
    simpa only [mul_one] using hh.symm
  have he : H.factor (H.run H.start (prefixList x n)) (x n) =
      G.factor (G.run G.start (prefixList x n)) (x n) :=
    G.positiveVersion_factor_of_positiveState _ (hstate n (by omega)) _
  have hraw := he.symm.trans hfac
  rw [G.capital_prefix_succ, hraw, mul_one]

open Classical in
/-- The uniform-base Schnorr–Stimm normal-input dichotomy, including zero multipliers. -/
theorem schnorr_stimm_dichotomy [Finite Q] (G : NonnegativeGambler (Fin b) Q)
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : IsNormal x) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) = G.capital G.start (prefixList x (n + 1))) ∨
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) ≤ r ^ n) := by
  let := Fintype.ofFinite Q
  by_cases hzero : ∃ N : ℕ, G.capital G.start (prefixList x N) = 0
  · obtain ⟨N, hN⟩ := hzero
    refine Or.inl ⟨N, fun n hn => ?_⟩
    rw [G.eventual_zero_of_zero_prefix x N hN n hn,
      G.eventual_zero_of_zero_prefix x N hN (n + 1) (by omega)]
  · have hcap (n : ℕ) : 0 < G.capital G.start (prefixList x n) := by
      rcases eq_or_lt_of_le (G.capital_nonneg G.start (prefixList x n)) with he | hp
      · exact False.elim (hzero ⟨n, he.symm⟩)
      · exact hp
    obtain ⟨N₀, hstate⟩ := G.eventually_positiveState hb x hx hcap
    let H := G.positiveVersion
    by_cases hex : ∃ q : Q, (∃ a : Fin b, H.factor q a ≠ 1) ∧
        (H.visitSelector q).InfiniteOutput x
    · obtain ⟨q, hbad, hI⟩ := hex
      exact Or.inr (G.eventual_exp_bound_of_negative_log_rate x hcap
        (G.negative_log_rate_of_positiveVersion x hcap N₀ hstate
          (H.negative_log_rate_of_infinite_nonneutral hb x hx q hbad hI)))
    · exact Or.inl (G.eventual_constant_of_positiveVersion x N₀ hstate
        (H.eventual_constant_of_no_infinite_nonneutral x
          (fun q hbad hI => hex ⟨q, hbad, hI⟩)))

end
end NonnegativeGambler
end Agafonov
