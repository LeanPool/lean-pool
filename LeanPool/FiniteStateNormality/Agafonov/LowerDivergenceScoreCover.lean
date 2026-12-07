/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.DivergenceRationalScore
public import LeanPool.FiniteStateNormality.Agafonov.OrdinaryDimensionBound

/-!
# Lower Divergence Score Cover
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

open Classical in
/-- Lower divergence never exceeds upper divergence, for the literal aligned laws. -/
theorem lowerDivergence_le_upperDivergence {b : ℕ}
    (x : ℕ → Fin b) (α : LetterDistribution b) :
    lowerDivergence x α ≤ upperDivergence x α := by
  apply iSup_le
  intro k
  exact (ENNReal.div_le_div_right (show lowerBlockDivergence x α (k+1) ≤
    upperBlockDivergence x α (k+1) from liminf_le_limsup) (k+1 : ℕ)).trans
      (le_iSup (fun k : ℕ => upperBlockDivergence x α (k+1) / (k+1 : ℕ)) k)

open Classical in
/-- A fixed finite rational family covers every sufficiently late empirical law.
The index may change with the empirical law; no eventual fixed expert is asserted. -/
theorem exists_eventual_rational_block_score_cover_of_lt_lowerDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (r : ℝ) (hr : 0 ≤ r) (h : ENNReal.ofReal r < lowerDivergence x α) :
    ∃ k : ℕ, ∃ _ : 0 < k, ∃ a : ℝ, r < a ∧
      ∃ N : ℕ, 0 < N ∧
        ∀ᶠ n in atTop, ∃ j : Fin (Fintype.card (Fin k → Fin b)) → Fin (N+1),
          a < (empiricalBlockLaw x k n).logScore
            (LetterDistribution.rationalGridLaw (α.blockLaw k).alphabet_pos N j)
            (α.blockLaw k) / (k : ℝ) := by
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp h
  have ht : ENNReal.ofReal (r * (k+1 : ℕ)) < lowerBlockDivergence x α (k+1) := by
    rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_natCast]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by simp)) (Or.inl (by simp))).mp hk
  obtain ⟨t, ht0, hrt, htl⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
  have hrt' : r * (k+1 : ℕ) < t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hr (Nat.cast_nonneg _))).mp hrt
  let a : ℝ := (r + t / (k+1 : ℕ)) / 2
  have hkp : (0 : ℝ) < (k+1 : ℕ) := by positivity
  have hra : r < a := by dsimp [a]; linarith [(lt_div_iff₀ hkp).mpr hrt']
  have hat : a * (k+1 : ℕ) < t := by
    have hh : a < t / (k+1 : ℕ) := by dsimp [a]; linarith [(lt_div_iff₀ hkp).mpr hrt']
    exact (lt_div_iff₀ hkp).mp hh
  obtain ⟨N, hN, hcover⟩ := LetterDistribution.exists_finite_rational_score_cover
    (α.blockLaw (k+1)).alphabet_pos (α.blockLaw (k+1)) (α.blockLaw_fullSupport hα _)
    (t - a * (k+1 : ℕ)) (sub_pos.mpr hat)
  refine ⟨k+1, Nat.succ_pos _, a, hra, N, hN, ?_⟩
  have he : ∀ᶠ n in atTop, ENNReal.ofReal t < blockKL x α (k+1) n :=
    eventually_lt_of_lt_liminf htl
  apply he.mono
  intro n hn
  obtain ⟨j, hj⟩ := hcover (empiricalBlockLaw x (k+1) n)
  refine ⟨j, (lt_div_iff₀ hkp).mpr ?_⟩
  have hn' := (ENNReal.ofReal_lt_iff_lt_toReal ht0
    (blockKL_ne_top_of_fullSupport x α hα (k+1) n)).mp hn
  change t < ((empiricalBlockLaw x (k+1) n).klBits (α.blockLaw (k+1))).toReal at hn'
  linarith

open Classical in
/-- A finite integer index set packages the same uniform score cover. -/
theorem exists_eventual_finite_block_score_cover {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (r : ℝ) (hr : 0 ≤ r) (h : ENNReal.ofReal r < lowerDivergence x α) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : ℝ, r < a ∧ ∃ J : ℕ, 0 < J ∧
      ∃ β : Fin J → LetterDistribution (Fintype.card (Fin k → Fin b)),
        (∀ j, (β j).FullSupport) ∧
        (∀ j i, ∃ q : ℚ, (q : ℝ) = (β j).prob i) ∧
        ∀ᶠ n in atTop, ∃ j, a <
          (empiricalBlockLaw x k n).logScore (β j) (α.blockLaw k) / (k : ℝ) := by
  obtain ⟨k, hk, a, hra, N, hN, he⟩ :=
    exists_eventual_rational_block_score_cover_of_lt_lowerDivergence α hα x r hr h
  let I := Fin (Fintype.card (Fin k → Fin b)) → Fin (N+1)
  let e := (Fintype.equivFin I).symm
  let β := fun j => LetterDistribution.rationalGridLaw (α.blockLaw k).alphabet_pos N (e j)
  refine ⟨k, hk, a, hra, Fintype.card I, Fintype.card_pos, β,
    fun j => LetterDistribution.rationalGridLaw_fullSupport _ _ _,
    fun j => LetterDistribution.rationalGridLaw_rational _ _ _, ?_⟩
  exact he.mono (fun n hn => by
    obtain ⟨j, hj⟩ := hn
    refine ⟨e.symm j, ?_⟩
    simpa [β] using hj)

open Classical in
/-- Resetting a finite mixture only charges a fixed logarithmic amount per
superblock; sufficiently long superblocks make that per-letter charge small. -/
theorem exists_reset_length {k J : ℕ} (hk : 0 < k)
    {r a : ℝ} (hra : r < a) :
    ∃ M : ℕ, 0 < M ∧ Real.log (J : ℝ) <
      (a-r) * (M : ℝ) * (k : ℝ) * Real.log 2 := by
  have hp : 0 < (a-r) * (k : ℝ) * Real.log 2 :=
    mul_pos (mul_pos (sub_pos.mpr hra) (by exact_mod_cast hk)) (Real.log_pos (by norm_num))
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (Real.log (J : ℝ) / ((a-r) * (k : ℝ) * Real.log 2)))
  have hM0 : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  refine ⟨M, by exact_mod_cast hM0, ?_⟩
  have hh := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hM)
  nlinarith

end
end Agafonov
