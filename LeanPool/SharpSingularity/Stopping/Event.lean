/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Stopping.PairCount

/-!
# Small stopping sets: event inclusion and union bound

If the graph of a pairing has a stopping set `S` with `3 ≤ |S| ≤ t`, then some vertex set
`U` with `3 ≤ |U| = u ≤ (d+2)t/2` carries at least `u + max (d-1) ((d-2)u/(d+2))` internal
pairs. Summing the probability bound of `prob_pairsIn_ge_le` over all such `U` gives the
union bound used in Lemma 3.1.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {n d : ℕ}

/-- The number of internal pairs forced on a set of size `u`. -/
def denseK (d u : ℕ) : ℕ := u + max (d - 1) ((d - 2) * u / (d + 2))

/-- **Event inclusion.** A small stopping set yields a dense set. -/
theorem exists_dense_of_hasSmallStopping (hd : 3 ≤ d) {σ : Equiv.Perm (Fin n × Fin d)}
    (hp : IsPairing σ) {t : ℕ} (h : HasSmallStopping (pairGraph σ) t) :
    ∃ u ∈ Icc 3 ((d + 2) * t / 2), ∃ U ∈ (univ : Finset (Fin n)).powersetCard u,
      denseK d u ≤ (pairsIn σ U).card := by
  obtain ⟨S, hS3, hSt, hS⟩ := h
  obtain ⟨U, hSU, h1, h2⟩ := dense_of_stopping (by omega) hp hS
  rw [card_inStubs_eq hp] at h2
  have hSU' : S.card ≤ U.card := card_le_card hSU
  set s := S.card
  set u := U.card
  set P := (pairsIn σ U).card
  set e := d - 2 with he
  have hd' : d = e + 2 := by omega
  have hes : 3 * e ≤ e * s := by rw [Nat.mul_comm 3 e]; exact Nat.mul_le_mul_left e hS3
  refine ⟨u, mem_Icc.mpr ⟨by omega, ?_⟩, U, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
    exact h1.trans (Nat.mul_le_mul_left _ hSt)
  · unfold denseK
    have hA : d - 1 ≤ P - u := by
      generalize e * s = es at h2 hes
      omega
    have hB : (d - 2) * u / (d + 2) ≤ P - u := by
      refine Nat.div_le_of_le_mul ?_
      -- `(d+2)(P-u) ≥ (d-2)u` from `2(P-u) ≥ (d-2)s` and `2u ≤ (d+2)s`
      have hPu : e * s ≤ 2 * (P - u) := by omega
      rw [← he]
      have : 2 * (e * u) ≤ 2 * ((d + 2) * (P - u)) := by
        calc 2 * (e * u) = e * (2 * u) := by ring
          _ ≤ e * ((d + 2) * s) := Nat.mul_le_mul_left _ h1
          _ = (d + 2) * (e * s) := by ring
          _ ≤ (d + 2) * (2 * (P - u)) := Nat.mul_le_mul_left _ hPu
          _ = 2 * ((d + 2) * (P - u)) := by ring
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
    have := max_le hA hB
    omega

open Classical in
/-- **Union bound** in the pairing model. -/
theorem card_hasSmallStopping_le (hd : 3 ≤ d) (t : ℕ) :
    ((pairings n d).filter fun σ => HasSmallStopping (pairGraph σ) t).card ≤
      ∑ u ∈ Icc 3 ((d + 2) * t / 2), ∑ U ∈ (univ : Finset (Fin n)).powersetCard u,
        ((pairings n d).filter fun σ => denseK d u ≤ (pairsIn σ U).card).card := by
  refine le_trans (card_le_card ?_) (card_biUnion_le.trans (sum_le_sum fun u _ =>
    card_biUnion_le))
  intro σ hσ
  rw [mem_filter] at hσ
  obtain ⟨u, hu, U, hU, hk⟩ := exists_dense_of_hasSmallStopping hd (isPairing_of_mem hσ.1) hσ.2
  rw [mem_biUnion]
  refine ⟨u, hu, mem_biUnion.mpr ⟨U, hU, mem_filter.mpr ⟨hσ.1, hk⟩⟩⟩

open Classical in
/-- **Union bound, probabilistic form.** If `4 denseK d u ≤ nd` for every `u` in range, then
`P(small stopping set) ≤ Σ_u C(n,u) (du)^(2k)/k! (2/(nd))^k` with `k = denseK d u`. -/
theorem prob_hasSmallStopping_le (hd : 3 ≤ d) (t : ℕ) (hN : Even (n * d))
    (hk : ∀ u ∈ Icc 3 ((d + 2) * t / 2), 4 * denseK d u ≤ n * d) :
    pairProb n d (fun σ => HasSmallStopping (pairGraph σ) t) ≤
      ∑ u ∈ Icc 3 ((d + 2) * t / 2), (n.choose u : ℝ) *
        ((((d * u : ℕ) : ℝ) ^ (2 * denseK d u) / (denseK d u).factorial) *
          (2 / ((n : ℝ) * d)) ^ denseK d u) := by
  unfold pairProb
  have hc : (0 : ℝ) ≤ (pairings n d).card := Nat.cast_nonneg _
  calc (((pairings n d).filter fun σ => HasSmallStopping (pairGraph σ) t).card : ℝ) /
        (pairings n d).card
      ≤ (∑ u ∈ Icc 3 ((d + 2) * t / 2), ∑ U ∈ (univ : Finset (Fin n)).powersetCard u,
          (((pairings n d).filter fun σ => denseK d u ≤ (pairsIn σ U).card).card : ℝ)) /
          (pairings n d).card := by
        refine div_le_div_of_nonneg_right ?_ hc
        exact_mod_cast card_hasSmallStopping_le hd t
    _ = ∑ u ∈ Icc 3 ((d + 2) * t / 2), ∑ U ∈ (univ : Finset (Fin n)).powersetCard u,
          (((pairings n d).filter fun σ => denseK d u ≤ (pairsIn σ U).card).card : ℝ) /
          (pairings n d).card := by
        rw [sum_div]; exact sum_congr rfl fun u _ => sum_div _ _ _
    _ ≤ _ := by
        refine sum_le_sum fun u hu => ?_
        have hcard : ((univ : Finset (Fin n)).powersetCard u).card = n.choose u := by simp
        rw [← hcard, ← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun U hU => ?_
        have := prob_pairsIn_ge_le (n := n) (d := d) U (denseK d u) hN (hk u hu)
        rwa [(mem_powersetCard.mp hU).2] at this

end SharpSingularity
