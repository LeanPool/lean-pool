/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveEmpiricalSplitLaw
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Subadditivity of empirical entropy limsups

For a fixed finite alphabet, the empirical entropy at block length m + n
is bounded by the sum of the prefix entropy and the entropy of a shifted
suffix.  The fixed shift vanishes in the limsup, giving the finite-block
subadditivity step of Kamae (1973), Lemma 5.1, pp. 147–148.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Upper limiting Shannon entropy of the sliding empirical block law,
denoted E_x(n) in Kamae (1973), Lemma 5.1, pp. 147–148. -/
noncomputable def empiricalEntropyLimsup
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n : ℕ) : ℝ :=
  limsup
    (fun N : ℕ => finiteLawEntropy (empiricalLaw x N n))
    Filter.atTop

/-- Empirical entropy is nonnegative, even at the zero cutoff.  The
zero-cutoff law is the zero array; positive cutoffs give probability
laws.  This handles the boundary case of Kamae (1973), Lemma 5.1. -/
private theorem empiricalSampleEntropy_nonneg
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N n : ℕ) :
    0 ≤ finiteLawEntropy (empiricalLaw x N n) := by
  by_cases hN : N = 0
  · subst N
    have hzero : empiricalLaw x 0 n = fun _ => 0 := by
      funext w
      simp [empiricalLaw, wordCount]
    rw [hzero]
    simp [finiteLawEntropy]
  · exact finiteLawEntropy_nonneg
      (empiricalLaw x N n)
      (empiricalLaw_nonneg x N n)
      (empiricalLaw_sum_eq_one x (Nat.pos_of_ne_zero hN) n)

/-- On a fixed finite alphabet, each nonnegative coordinate contributes
at most one nat to the Shannon entropy.  This supplies a uniform finite
bound for the limsup in Kamae (1973), Lemma 5.1. -/
private theorem empiricalSampleEntropy_le_card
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

/-- Fixed-length empirical entropies are bounded above along the
cutoff filter, as required for limsup algebra in Kamae (1973),
Lemma 5.1. -/
private theorem empiricalSampleEntropy_boundedAbove
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n : ℕ) :
    atTop.IsBoundedUnder (· ≤ ·)
      (fun N : ℕ => finiteLawEntropy (empiricalLaw x N n)) := by
  apply isBoundedUnder_of_eventually_le
  exact Eventually.of_forall (fun N => empiricalSampleEntropy_le_card x N n)

/-- Fixed-length empirical entropies are bounded below along the
cutoff filter, including the zero-cutoff case of Kamae (1973),
Lemma 5.1. -/
private theorem empiricalSampleEntropy_boundedBelow
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (n : ℕ) :
    atTop.IsBoundedUnder (· ≥ ·)
      (fun N : ℕ => finiteLawEntropy (empiricalLaw x N n)) := by
  apply isBoundedUnder_of_eventually_ge
  exact Eventually.of_forall (fun N => empiricalSampleEntropy_nonneg x N n)

/-- An eventual pointwise sum bound transports to limsups whenever
the three real sequences have the indicated finite bounds.  This is
the limsup step in Kamae (1973), Lemma 5.1. -/
private theorem limsup_le_sum_of_eventually
    (a b c : ℕ → ℝ)
    (ha : atTop.IsCoboundedUnder (· ≤ ·) a)
    (hbBelow : atTop.IsBoundedUnder (· ≥ ·) b)
    (hbAbove : atTop.IsBoundedUnder (· ≤ ·) b)
    (hcBelow : atTop.IsBoundedUnder (· ≥ ·) c)
    (hcAbove : atTop.IsBoundedUnder (· ≤ ·) c)
    (hpoint : ∀ᶠ N in atTop, a N ≤ b N + c N) :
    limsup a atTop ≤ limsup b atTop + limsup c atTop := by
  have hpoint' : a ≤ᶠ[atTop] (b + c) := by
    exact hpoint
  calc
    limsup a atTop ≤ limsup (b + c) atTop :=
      Filter.limsup_le_limsup hpoint' ha
        (isBoundedUnder_le_add hbAbove hcAbove)
    _ ≤ limsup b atTop + limsup c atTop :=
      limsup_add_le hbBelow hbAbove
        hcBelow.isCobounded_flip hcAbove

/-- Shifting the starting position by a fixed amount cannot increase
the upper limiting block entropy: the entropy error tends to zero.
This is the boundary-shift argument in Kamae (1973), Lemma 5.1. -/
private theorem limsup_empiricalEntropy_shift_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (s n : ℕ) :
    limsup
        (fun N : ℕ =>
          finiteLawEntropy (empiricalLaw (shiftSequence x s) N n))
        atTop ≤
      limsup
        (fun N : ℕ => finiteLawEntropy (empiricalLaw x N n))
        atTop := by
  let base : ℕ → ℝ := fun N =>
    finiteLawEntropy (empiricalLaw x N n)
  let shifted : ℕ → ℝ := fun N =>
    finiteLawEntropy (empiricalLaw (shiftSequence x s) N n)
  let err : ℕ → ℝ := fun N => shifted N - base N
  have herr : Tendsto err atTop (𝓝 (0 : ℝ)) := by
    exact finiteLawEntropy_shift_sub_tendsto_zero x s n
  have hfun : shifted = base + err := by
    funext N
    change shifted N = base N + (shifted N - base N)
    ring
  change limsup shifted atTop ≤ limsup base atTop
  calc
    limsup shifted atTop = limsup (base + err) atTop :=
      congrArg (fun f : ℕ → ℝ => limsup f atTop) hfun
    _ ≤ limsup base atTop + limsup err atTop := by
      exact limsup_add_le
        (empiricalSampleEntropy_boundedBelow x n)
        (empiricalSampleEntropy_boundedAbove x n)
        herr.isBoundedUnder_ge.isCobounded_flip
        herr.isBoundedUnder_le
    _ = limsup base atTop := by
      rw [herr.limsup_eq, add_zero]

/-- The limiting empirical Shannon entropies satisfy subadditivity in
the block length.  Split the long word, apply finite joint-entropy
subadditivity, and discard the shifted suffix boundary error.
Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem empiricalEntropyLimsup_subadditive
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (m n : ℕ)
    (_hm : 1 ≤ m) (_hn : 1 ≤ n) :
    empiricalEntropyLimsup x (m + n) ≤
      empiricalEntropyLimsup x m + empiricalEntropyLimsup x n := by
  let long : ℕ → ℝ := fun N =>
    finiteLawEntropy (empiricalLaw x N (m + n))
  let left : ℕ → ℝ := fun N =>
    finiteLawEntropy (empiricalLaw x N m)
  let right : ℕ → ℝ := fun N =>
    finiteLawEntropy (empiricalLaw (shiftSequence x m) N n)
  have hpoint :
      ∀ᶠ N : ℕ in atTop, long N ≤ left N + right N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : 0 < N := Nat.zero_lt_one.trans_le hN
    exact finiteLawEntropy_empirical_add_le x hNpos m n
  have hbound :
      limsup long atTop ≤ limsup left atTop + limsup right atTop :=
    limsup_le_sum_of_eventually long left right
      (empiricalSampleEntropy_boundedBelow x (m + n)).isCobounded_flip
      (empiricalSampleEntropy_boundedBelow x m)
      (empiricalSampleEntropy_boundedAbove x m)
      (empiricalSampleEntropy_boundedBelow (shiftSequence x m) n)
      (empiricalSampleEntropy_boundedAbove (shiftSequence x m) n)
      hpoint
  change limsup long atTop ≤ limsup left atTop +
    limsup
      (fun N : ℕ => finiteLawEntropy (empiricalLaw x N n))
      atTop
  exact hbound.trans
    (add_le_add le_rfl (limsup_empiricalEntropy_shift_le x m n))

end

end Agafonov.Kamae1973
