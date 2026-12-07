/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveEmpiricalSubadditivity

/-!
# Section Five Empirical Multiples
-/

@[expose] public section

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- Upper limiting empirical block entropy per symbol.
Kamae (1973), Lemma 5.1, pp. 147–148. -/
noncomputable def empiricalEntropyRatioLimsup
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n : ℕ) : ℝ :=
  limsup
    (fun N : ℕ =>
      finiteLawEntropy (empiricalLaw x N n) / (n : ℝ))
    Filter.atTop

private theorem empiricalSampleEntropy_zero_length
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N : ℕ) :
    finiteLawEntropy (empiricalLaw x N 0) = 0 := by
  classical
  let : Unique (Fin 0 → C) :=
    { default := fun j => Fin.elim0 j
      uniq := fun f => funext fun j => Fin.elim0 j }
  by_cases hN : N = 0
  · subst N
    have hz : empiricalLaw x 0 0 = fun _ => 0 := by
      funext w
      simp [empiricalLaw, wordCount]
    rw [hz]
    unfold finiteLawEntropy
    rw [Fintype.sum_unique]
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hsum : (∑ w : Fin 0 → C, empiricalLaw x N 0 w) = 1 :=
      empiricalLaw_sum_eq_one x hNpos 0
    have hdefault :
        empiricalLaw x N 0 (default : Fin 0 → C) = 1 := by
      simpa only [Fintype.sum_unique] using hsum
    have hmass : ∀ w : Fin 0 → C, empiricalLaw x N 0 w = 1 := by
      intro w
      have hw : w = (default : Fin 0 → C) := Unique.eq_default w
      rw [hw]
      exact hdefault
    unfold finiteLawEntropy
    rw [Fintype.sum_unique]
    simp [hmass]

private theorem empiricalEntropyLimsup_zero
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) :
    empiricalEntropyLimsup x 0 = 0 := by
  unfold empiricalEntropyLimsup
  have hseq :
      (fun N : ℕ => finiteLawEntropy (empiricalLaw x N 0)) =
        fun _ => (0 : ℝ) := by
    funext N
    exact empiricalSampleEntropy_zero_length x N
  rw [hseq]
  simp

/-- The upper limiting empirical entropy at a multiple of a positive
block length is bounded by the corresponding multiple of the entropy
at that block length. The zero multiple follows from the empty block.
Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem empiricalEntropyLimsup_mul_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n k : ℕ) (hn : 1 ≤ n) :
    empiricalEntropyLimsup x (k * n) ≤
      (k : ℝ) * empiricalEntropyLimsup x n := by
  induction k with
  | zero =>
      simp [empiricalEntropyLimsup_zero]
  | succ k ih =>
      by_cases hk : k = 0
      · subst k
        simp
      · have hmk : 1 ≤ k * n :=
          Nat.mul_pos (Nat.pos_of_ne_zero hk)
            (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
        have hsub :=
          empiricalEntropyLimsup_subadditive x (k * n) n hmk hn
        have hindex : (k + 1) * n = k * n + n := by
          rw [Nat.add_mul, one_mul]
        calc
          empiricalEntropyLimsup x ((k + 1) * n) =
              empiricalEntropyLimsup x (k * n + n) := by rw [hindex]
          _ ≤ empiricalEntropyLimsup x (k * n) +
                empiricalEntropyLimsup x n := hsub
          _ ≤ (k : ℝ) * empiricalEntropyLimsup x n +
                empiricalEntropyLimsup x n := add_le_add ih le_rfl
          _ = ((k + 1 : ℕ) : ℝ) * empiricalEntropyLimsup x n := by
                rw [Nat.cast_add, Nat.cast_one]
                ring

private theorem ratioSampleEntropy_le_card
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) :
    finiteLawEntropy (empiricalLaw x N n) ≤
      (Fintype.card (Fin n → C) : ℝ) := by
  classical
  unfold finiteLawEntropy
  calc
    (∑ w : Fin n → C, Real.negMulLog (empiricalLaw x N n w)) ≤
        ∑ _w : Fin n → C, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro w _
      exact (Real.negMulLog_le_one_sub_self
        (empiricalLaw_nonneg x N n w)).trans
        (sub_le_self 1 (empiricalLaw_nonneg x N n w))
    _ = (Fintype.card (Fin n → C) : ℝ) := by simp

private theorem ratioSampleEntropy_boundedAbove
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n : ℕ) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun N : ℕ => finiteLawEntropy (empiricalLaw x N n)) := by
  apply isBoundedUnder_of_eventually_le
  exact Eventually.of_forall (fun N => ratioSampleEntropy_le_card x N n)

private theorem ratioSampleEntropy_boundedBelow
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n : ℕ) :
    atTop.IsBoundedUnder (· ≥ ·)
      (fun N : ℕ => finiteLawEntropy (empiricalLaw x N n)) := by
  exact isBoundedUnder_of_eventually_ge <| by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact finiteLawEntropy_nonneg (empiricalLaw x N n)
      (empiricalLaw_nonneg x N n) (empiricalLaw_sum_eq_one x hN n)

/-- Dividing the empirical entropy limsup by a fixed positive block
length is the same as taking the limsup of the normalized entropies.
Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem empiricalEntropyRatioLimsup_eq
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (hn : 1 ≤ n) :
    empiricalEntropyRatioLimsup x n =
      empiricalEntropyLimsup x n / (n : ℝ) := by
  classical
  let a : ℕ → ℝ := fun N =>
    finiteLawEntropy (empiricalLaw x N n)
  let c : ℝ := (n : ℝ)⁻¹
  have hnreal : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hc : 0 ≤ c := by
    dsimp [c]
    exact inv_nonneg.mpr hnreal.le
  have hmono : Monotone (fun y : ℝ => y * c) := by
    intro u v huv
    exact mul_le_mul_of_nonneg_right huv hc
  have hcont :
      ContinuousAt (fun y : ℝ => y * c) (limsup a atTop) :=
    (continuous_id.mul continuous_const).continuousAt
  have hscale :
      (limsup a atTop) * c =
        limsup (fun N : ℕ => a N * c) atTop :=
    hmono.map_limsup_of_continuousAt a hcont
      (ratioSampleEntropy_boundedAbove x n)
      (ratioSampleEntropy_boundedBelow x n).isCobounded_flip
  simpa [empiricalEntropyRatioLimsup, empiricalEntropyLimsup, a, c,
    div_eq_mul_inv] using hscale.symm

/-- The normalized upper limiting empirical entropy cannot increase
when the block length is replaced by a positive multiple.
Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem empiricalEntropyRatioLimsup_le_of_dvd
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hdiv : m ∣ n) :
    empiricalEntropyRatioLimsup x n ≤
      empiricalEntropyRatioLimsup x m := by
  obtain ⟨k, hk⟩ := hdiv
  have hEn :
      empiricalEntropyLimsup x n ≤
        (k : ℝ) * empiricalEntropyLimsup x m := by
    rw [hk]
    simpa [Nat.mul_comm] using
      empiricalEntropyLimsup_mul_le x m k hm
  have hmreal : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hnreal : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hcast : (n : ℝ) = (m : ℝ) * (k : ℝ) := by
    rw [hk, Nat.cast_mul]
  have hnum :
      empiricalEntropyLimsup x n * (m : ℝ) ≤
        empiricalEntropyLimsup x m * (n : ℝ) := by
    calc
      empiricalEntropyLimsup x n * (m : ℝ) ≤
          ((k : ℝ) * empiricalEntropyLimsup x m) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hEn hmreal.le
      _ = empiricalEntropyLimsup x m * (n : ℝ) := by
        rw [hcast]
        ring
  rw [empiricalEntropyRatioLimsup_eq x hn,
    empiricalEntropyRatioLimsup_eq x hm]
  exact (div_le_div_iff₀ hnreal hmreal).2 hnum

end Agafonov.Kamae1973
