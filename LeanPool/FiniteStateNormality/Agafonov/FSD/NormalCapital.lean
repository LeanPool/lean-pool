/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.UniformGambler
public import LeanPool.FiniteStateNormality.Agafonov.SchnorrStimm

/-!
# Capital on a normal input

Dai, Lathrop, Lutz and Mayordomo (2004), Theorem 6.1.
Uniform weighted transport gives the unit-seed capital to which the
Schnorr–Stimm dichotomy applies. Enlarging the decay base absorbs the
account's fixed seed and yields the stated strict bound.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology
open scoped BigOperators

private def normalInputGambler {Q : Type} (H : WeightedGambler binaryLaw Q) :
    NonnegativeGambler (Fin 2) Q where
  start := H.start
  step := H.step
  factor := H.factor
  factor_nonneg := H.factor_nonneg
  fair := by
    intro q
    have hp (a : Fin 2) : binaryLaw.prob a = 1 / 2 := by
      change ((2 : ℕ) : ℝ)⁻¹ = _
      norm_num
    have h := H.fair q
    simp_rw [hp, ← Finset.mul_sum] at h
    rw [Fintype.card_fin, Nat.cast_ofNat]
    linarith only [h]

private theorem normalInputGambler_capital {Q : Type} (H : WeightedGambler binaryLaw Q)
    (q : Q) (w : List (Fin 2)) :
    (normalInputGambler H).capital q w = H.capital q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      change H.factor q a * (normalInputGambler H).capital (H.step q a) w = _
      rw [ih]
      rfl

private theorem capital_le_exp_absorb_seed (c r a : ℝ) (hr : 0 < r) (hra : r < a) :
    ∃ N : ℕ, ∀ n ≥ N, c * r ^ n < a ^ n := by
  have ha := hr.trans hra
  have ht : Tendsto (fun n : ℕ => c * (r / a) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le ha.le)
      ((div_lt_one ha).mpr hra)).const_mul c
    simpa only [mul_zero] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨N, fun n hn => ?_⟩
  have h : c * (r / a) ^ n < 1 := hN n hn
  rw [div_pow, ← mul_div_assoc] at h
  simpa only [one_mul] using (div_lt_iff₀ (pow_pos ha n)).mp h

/-- Capital on a normal stream is eventually constant or decays strictly
below a geometric bound with base less than one. -/
theorem normalCapitalDichotomy_holds : normalCapitalDichotomyStatement := by
  intro G S hG hS
  obtain ⟨H, _, htrans⟩ := exists_weighted_transport G hG
  let K := normalInputGambler H
  let x := encodeBit ∘ S
  let c : ℝ := G.seed (G.sole hG)
  have hc : 0 ≤ c := by
    change 0 ≤ (G.seed (G.sole hG) : ℝ)
    exact_mod_cast G.seed_nonneg _
  have he (n : ℕ) : (G.capital (pref S n) : ℝ) =
      c * K.capital K.start (prefixList x n) := by
    have h := htrans 1 (pref S n)
    have hmap : (pref S n).map encodeBit = prefixList x n := List.map_ofFn
    simp only [Gambler.gale, sub_self, zero_mul, Real.rpow_zero, one_mul,
      WeightedGambler.galeValue, hmap] at h
    change _ = c * (normalInputGambler H).capital H.start (prefixList x n)
    rw [normalInputGambler_capital]
    exact h
  rcases K.schnorr_stimm_dichotomy (by decide) x hS with h | h
  · obtain ⟨N, hN⟩ := h
    refine Or.inl ⟨N, fun n hn => ?_⟩
    apply Rat.cast_injective (α := ℝ)
    rw [he, he, hN n hn]
  · obtain ⟨r, hr, hr₁, N, hN⟩ := h
    obtain ⟨a, hra, ha₁⟩ := exists_between hr₁
    obtain ⟨M, hM⟩ := capital_le_exp_absorb_seed c r a hr hra
    refine Or.inr ⟨a, hr.trans hra, ha₁, max N M, fun n hn => ?_⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hN n ((le_max_left _ _).trans hn)) hc).trans_lt
      (hM n ((le_max_right _ _).trans hn))

end Agafonov.FSD
