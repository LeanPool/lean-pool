/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Stopping.Dense

/-!
# Internal pairs of a vertex set and their probability

`pairsIn σ U` is the set of pairs of `σ` with both endpoints at vertices of `U`; it has
exactly half as many elements as `inStubs σ U`. The probability that a fixed `U` with
`|U| = u` has at least `k` internal pairs is at most `(du)^(2k)/k! · (2/N)^k`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {n d : ℕ}

/-- The pairs of `σ` with both endpoints at `U`. -/
noncomputable def pairsIn (σ : Equiv.Perm (Fin n × Fin d)) (U : Finset (Fin n)) :
    Finset (Sym2 (Fin n × Fin d)) :=
  (inStubs σ U).image fun x => s(x, σ x)

/-- The stubs at `U`. -/
noncomputable def stubsAt (U : Finset (Fin n)) : Finset (Fin n × Fin d) := by
  classical
  exact univ.filter fun x => x.1 ∈ U

theorem mem_stubsAt {U : Finset (Fin n)} {x : Fin n × Fin d} : x ∈ stubsAt U ↔ x.1 ∈ U := by
  classical
  unfold stubsAt
  simp

theorem card_stubsAt (U : Finset (Fin n)) : (stubsAt (d := d) U).card = d * U.card := by
  classical
  unfold stubsAt
  exact card_stubs_at U

theorem pairings_eq_allPairings : pairings n d = allPairings (Fin n × Fin d) := rfl

theorem card_inStubs_eq {σ : Equiv.Perm (Fin n × Fin d)} (hp : IsPairing σ) (U : Finset (Fin n)) :
    (inStubs σ U).card = 2 * (pairsIn σ U).card := by
  classical
  unfold pairsIn
  rw [card_eq_sum_card_fiberwise (f := fun x => s(x, σ x)) (t := (inStubs σ U).image
    fun x => s(x, σ x)) (fun x hx => mem_image_of_mem _ hx), mul_comm, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp he
  have hy' : σ y ∈ inStubs σ U := by
    rw [mem_inStubs] at hy ⊢
    exact ⟨hy.2, by rw [(hp y).1]; exact hy.1⟩
  have : (inStubs σ U).filter (fun x => s(x, σ x) = s(y, σ y)) = {y, σ y} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨hy, rfl⟩
      · refine ⟨hy', ?_⟩
        rw [(hp y).1]
        exact Sym2.eq_swap
  rw [this, card_pair (hp y).2.symm]

theorem pairsIn_subset_sym2 (σ : Equiv.Perm (Fin n × Fin d)) (U : Finset (Fin n)) :
    pairsIn σ U ⊆ (stubsAt U).sym2 := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp he
  rw [mem_inStubs] at hx
  rw [mem_sym2_iff]
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact mem_stubsAt.mpr hx.1
  · exact mem_stubsAt.mpr hx.2

theorem containsPairs_of_subset_pairsIn {σ : Equiv.Perm (Fin n × Fin d)} (hp : IsPairing σ)
    {U : Finset (Fin n)} {R : Finset (Sym2 (Fin n × Fin d))} (hR : R ⊆ pairsIn σ U) :
    ContainsPairs σ R := by
  intro e he
  obtain ⟨x, -, rfl⟩ := mem_image.mp (hR he)
  exact (isPairOf_mk_iff (β := Fin n × Fin d) hp).mpr rfl

open Classical in
/-- Pairings with at least `k` internal pairs at `U`, counted through `k`-sets of pairs. -/
theorem card_pairsIn_ge_le (U : Finset (Fin n)) (k : ℕ) :
    ((pairings n d).filter fun σ => k ≤ (pairsIn σ U).card).card ≤
      ((stubsAt (d := d) U).sym2.powersetCard k).card * pairCount (n * d - 2 * k) := by
  have hsub : (pairings n d).filter (fun σ => k ≤ (pairsIn σ U).card) ⊆
      ((stubsAt (d := d) U).sym2.powersetCard k).biUnion
        fun R => (allPairings (Fin n × Fin d)).filter (ContainsPairs · R) := by
    intro σ hσ
    rw [mem_filter] at hσ
    obtain ⟨R, hRsub, hRk⟩ := exists_subset_card_eq hσ.2
    rw [mem_biUnion]
    refine ⟨R, mem_powersetCard.mpr ⟨hRsub.trans (pairsIn_subset_sym2 σ U), hRk⟩, ?_⟩
    rw [mem_filter]
    exact ⟨hσ.1, containsPairs_of_subset_pairsIn (isPairing_of_mem hσ.1) hRsub⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun R hR => ?_
  have := card_containsPairs_le (α := Fin n × Fin d) R
  rw [(mem_powersetCard.mp hR).2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  exact this

open Classical in
/-- **Probability of a dense set.** For `4k ≤ nd` with `nd` even,
`P(U has ≥ k internal pairs) ≤ (d|U|)^(2k)/k! · (2/(nd))^k`. -/
theorem prob_pairsIn_ge_le (U : Finset (Fin n)) (k : ℕ) (hN : Even (n * d))
    (hk : 4 * k ≤ n * d) :
    (((pairings n d).filter fun σ => k ≤ (pairsIn σ U).card).card : ℝ) / (pairings n d).card ≤
      (((d * U.card : ℕ) : ℝ) ^ (2 * k) / k.factorial) * (2 / ((n : ℝ) * d)) ^ k := by
  have hpc : (0 : ℝ) < pairCount (n * d) := by exact_mod_cast pairCount_pos hN
  rw [card_pairings]
  have h1 := card_pairsIn_ge_le (n := n) (d := d) U k
  have h1' : (((pairings n d).filter fun σ => k ≤ (pairsIn σ U).card).card : ℝ) ≤
      (((stubsAt (d := d) U).sym2.powersetCard k).card : ℝ) * pairCount (n * d - 2 * k) := by
    exact_mod_cast h1
  have h2 : (((stubsAt (d := d) U).sym2.powersetCard k).card : ℝ) ≤
      ((d * U.card : ℕ) : ℝ) ^ (2 * k) / k.factorial := by
    rw [card_powersetCard]
    refine (Nat.choose_le_pow_div k _).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [pow_mul]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k
    rw [card_sym2, card_stubsAt]
    set m := d * U.card
    have : (m + 1).choose 2 ≤ m ^ 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      refine Nat.div_le_of_le_mul ?_
      nlinarith
    exact_mod_cast this
  have h3 : pairRatio (n * d) k ≤ (2 / ((n : ℝ) * d)) ^ k := by
    have := pairRatio_le hN hk
    push_cast at this
    exact this
  calc (((pairings n d).filter fun σ => k ≤ (pairsIn σ U).card).card : ℝ) / pairCount (n * d)
      ≤ (((stubsAt (d := d) U).sym2.powersetCard k).card : ℝ) * pairCount (n * d - 2 * k) /
          pairCount (n * d) := div_le_div_of_nonneg_right h1' hpc.le
    _ = (((stubsAt (d := d) U).sym2.powersetCard k).card : ℝ) * pairRatio (n * d) k := by
          unfold pairRatio; ring
    _ ≤ (((d * U.card : ℕ) : ℝ) ^ (2 * k) / k.factorial) * (2 / ((n : ℝ) * d)) ^ k :=
          mul_le_mul h2 h3 (pairRatio_nonneg _ _) (by positivity)

end SharpSingularity
