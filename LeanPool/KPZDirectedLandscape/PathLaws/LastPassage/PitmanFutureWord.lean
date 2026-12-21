/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanEndpointReversal
import Mathlib.Tactic

/-! # Pitman future word -/

@[expose] public section

open Set
open scoped NNReal

namespace PathLaws.DL

/-- BBO (5.3): the type-A root e_p - e_q. -/
def futureWordRoot {n : ℕ} (p q : Fin n) (j : Fin n) : ℝ :=
  (if j = p then 1 else 0) - (if j = q then 1 else 0)

/-- BBO (5.3): finite time reversal of increments, using truncated subtraction. -/
def futureWordReverse (T : ℝ≥0) {n : ℕ} (f : Fin n → NonnegativePath) :
    Fin n → NonnegativePath := fun j =>
  ⟨fun t => f j T - f j (T - t),
    continuous_const.sub ((f j).continuous.comp (continuous_const.sub continuous_id))⟩

/-- BBO (5.3): the root operation Q, with the supremum written as the negative
of the accepted running minimum of the opposite gap. -/
noncomputable def futureWordQ {n : ℕ} (p q : Fin n)
    (f : Fin n → NonnegativePath) : Fin n → NonnegativePath := fun j =>
  ⟨fun t => f ((Equiv.swap p q) j) t - futureWordRoot p q j *
      runningGapMinimum (f q) (f p) t,
    ((f ((Equiv.swap p q) j)).continuous).sub
      (continuous_const.mul (continuous_runningGapMinimum (f q) (f p)))⟩

/-- BBO (5.4): the finite future root operation, obtained by conjugating Q
with time reversal of increments. -/
noncomputable def futureWordD (T : ℝ≥0) {n : ℕ} (p q : Fin n)
    (f : Fin n → NonnegativePath) : Fin n → NonnegativePath :=
  futureWordReverse T (futureWordQ p q (futureWordReverse T f))

/-- BBO (5.3): reversal exchanges the minimum reversed opposite gap with
the minimum original gap, shifted by the terminal gap. -/
theorem futureWordReverse_gapMinimum {n : ℕ} (T : ℝ≥0)
    (f : Fin n → NonnegativePath) (p q : Fin n) :
    runningGapMinimum (futureWordReverse T f q) (futureWordReverse T f p) T =
      runningGapMinimum (f p) (f q) T - (f p T - f q T) := by
  -- The reflection t ↦ T - t permutes the compact interval.
  obtain ⟨s, hs, hmin, hsmin⟩ := runningGapMinimum_attained (f p) (f q) T
  obtain ⟨u, hu, hrev, humin⟩ := runningGapMinimum_attained
    (futureWordReverse T f q) (futureWordReverse T f p) T
  have hTs : T - (T - s) = s := tsub_tsub_cancel_of_le hs.2
  have h1 := humin (T - s) ⟨zero_le, tsub_le_self⟩
  have h2 := hsmin (T - u) ⟨zero_le, tsub_le_self⟩
  -- Compare the two attained minima at reflected minimizers.
  simp only [futureWordReverse, ContinuousMap.coe_mk, hTs] at h1
  rw [hrev]
  rw [hmin] at *
  simp only [futureWordReverse, ContinuousMap.coe_mk]
  linarith

/-- BBO (5.4): at the horizon the future operation is a root shift; the
coefficient is nonnegative for a zero-start gap. -/
theorem futureWordD_terminal {n : ℕ} (T : ℝ≥0)
    (f : Fin n → NonnegativePath) (p q : Fin n)
    (hzero : ∀ j, f j 0 = 0) :
    (∀ j, futureWordD T p q f j T =
      f j T + (-runningGapMinimum (f p) (f q) T) * futureWordRoot p q j) ∧
    0 ≤ -runningGapMinimum (f p) (f q) T := by
  -- Reversal starts at zero; evaluate its Q operation at both endpoints.
  have hm := futureWordReverse_gapMinimum T f p q
  have hm0 := runningGapMinimum_zero (futureWordReverse T f q) (futureWordReverse T f p)
  have hle := runningGapMinimum_le (f p) (f q) T 0 zero_le
  constructor
  · intro j
    simp only [futureWordD, futureWordReverse, futureWordQ, ContinuousMap.coe_mk,
      tsub_self, tsub_zero] at *
    rw [hm, hm0]
    simp only [sub_self, sub_zero, mul_zero, hzero]
    by_cases hjp : j = p
    · subst j
      simp only [futureWordRoot, ↓reduceIte, Equiv.swap_apply_left]
      by_cases hpq : p = q <;> simp [hpq] ; ring
    · by_cases hjq : j = q
      · subst j
        simp only [futureWordRoot, hjp, ↓reduceIte, Equiv.swap_apply_right]
        ring
      · simp only [futureWordRoot, hjp, hjq, ↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]; ring
  · simp only [hzero, sub_self] at hle
    linarith

/-- BBO (5.4): on a finite horizon the reversed running minimum is the
future infimum of the original gap, shifted by its terminal value. -/
theorem futureWordReverse_futureInf {n : ℕ} (T t : ℝ≥0) (ht : t ≤ T)
    (f : Fin n → NonnegativePath) (p q : Fin n) :
    runningGapMinimum (futureWordReverse T f q) (futureWordReverse T f p) (T - t) =
      sInf ((fun s : ℝ≥0 => f p s - f q s) '' Icc t T) - (f p T - f q T) := by
  -- Compactness supplies a minimizer of the future gap.
  have hc : Continuous (fun s : ℝ≥0 => f p s - f q s) :=
    (f p).continuous.sub (f q).continuous
  obtain ⟨s, hs, hsmin⟩ := (isCompact_Icc : IsCompact (Icc t T)).exists_isMinOn
    ⟨t, le_rfl, ht⟩ hc.continuousOn
  have hinf : sInf ((fun s : ℝ≥0 => f p s - f q s) '' Icc t T) =
      f p s - f q s := by
    apply le_antisymm
    · exact csInf_le (isCompact_Icc.bddBelow_image hc.continuousOn) ⟨s, hs, rfl⟩
    · exact le_csInf ⟨_, ⟨s, hs, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hsmin hu)
  -- Reflect minimizers between [t,T] and [0,T-t].
  obtain ⟨u, hu, hrev, humin⟩ := runningGapMinimum_attained
    (futureWordReverse T f q) (futureWordReverse T f p) (T - t)
  have hsref : T - s ≤ T - t := tsub_le_tsub_left hs.1 T
  have huref : t ≤ T - u := by
    have h := tsub_le_tsub_left hu.2 T
    simpa only [tsub_tsub_cancel_of_le ht] using h
  have h1 := humin (T - s) ⟨zero_le, hsref⟩
  have h2 := hsmin ⟨huref, tsub_le_self⟩
  change f p s - f q s ≤ f p (T - u) - f q (T - u) at h2
  have hTs : T - (T - s) = s := tsub_tsub_cancel_of_le hs.2
  simp only [futureWordReverse, ContinuousMap.coe_mk, hTs] at h1
  rw [hinf, hrev]
  simp only [futureWordReverse, ContinuousMap.coe_mk]
  linarith

/-- BBO (5.4): the finite future root operation is the swapped path plus the
change in the future infimum of the root gap. -/
theorem futureWordD_futureInf {n : ℕ} (T t : ℝ≥0) (ht : t ≤ T)
    (f : Fin n → NonnegativePath) (p q j : Fin n) (hzero : ∀ j, f j 0 = 0) :
    futureWordD T p q f j t = f ((Equiv.swap p q) j) t +
      futureWordRoot p q j *
        (sInf ((fun s : ℝ≥0 => f p s - f q s) '' Icc t T) -
          sInf ((fun s : ℝ≥0 => f p s - f q s) '' Icc 0 T)) := by
  -- Apply the reflected-infimum identity at both ends of the reversed window.
  have h := futureWordReverse_futureInf T t ht f p q
  have h0 := futureWordReverse_futureInf T 0 zero_le f p q
  simp only [tsub_zero] at h0
  have htime : T - (T - t) = t := tsub_tsub_cancel_of_le ht
  simp only [futureWordD, futureWordReverse, futureWordQ, ContinuousMap.coe_mk,
    htime, tsub_self, hzero] at *
  rw [h0, h]
  ring


/-- BBO (5.3): compose a list of path maps with its first map outermost. -/
def futureWordMaps {α : Type*} : List ((α → α) × Equiv.Perm α) → α → α
  | [], x => x
  | (P, _) :: w, x => P (futureWordMaps w x)

/-- BBO (5.3): compose the associated swap permutations in the same order. -/
def futureWordSwaps {α : Type*} : List ((α → α) × Equiv.Perm α) → α → α
  | [], x => x
  | (_, s) :: w, x => s (futureWordSwaps w x)

/-- BBO (5.3): conjugate each map followed by the inverse swap by the
product of the preceding swaps. -/
def futureWordConjugates {α : Type*} (σ : Equiv.Perm α) :
    List ((α → α) × Equiv.Perm α) → α → α
  | [], x => x
  | (P, s) :: w, x =>
      σ (P (s.symm (σ.symm (futureWordConjugates (s.trans σ) w x))))

/-- BBO (5.3)–(5.4): a product of conjugated root maps followed by the swap
word equals the original word, with the first listed map outermost. -/
theorem futureWordConjugates_swaps {α : Type*}
    (w : List ((α → α) × Equiv.Perm α)) (σ : Equiv.Perm α) (x : α) :
    futureWordConjugates σ w (σ (futureWordSwaps w x)) =
      σ (futureWordMaps w x) := by
  -- Cancel the accumulated permutation, then cancel the next swap.
  induction w generalizing σ with
  | nil => rfl
  | cons a w ih =>
      obtain ⟨P, s⟩ := a
      simp only [futureWordConjugates, futureWordSwaps, futureWordMaps]
      change σ (P (s.symm (σ.symm
        (futureWordConjugates (s.trans σ) w ((s.trans σ) (futureWordSwaps w x)))))) = _
      rw [ih]
      simp


/-- BBO (5.3): the swap word as a permutation, with the first swap outermost. -/
def futureWordSwapPerm {α : Type*} : List ((α → α) × Equiv.Perm α) → Equiv.Perm α
  | [] => Equiv.refl α
  | (_, s) :: w => (futureWordSwapPerm w).trans s

/-- BBO (5.3): the swap permutation evaluates to the swap word. -/
theorem futureWordSwapPerm_apply {α : Type*}
    (w : List ((α → α) × Equiv.Perm α)) (x : α) :
    futureWordSwapPerm w x = futureWordSwaps w x := by
  -- Evaluate the nested permutation compositions in list order.
  induction w with
  | nil => rfl
  | cons a w ih =>
      obtain ⟨P, s⟩ := a
      simp only [futureWordSwapPerm, futureWordSwaps, Equiv.trans_apply, ih]

/-- BBO (5.3)–(5.4): the conjugate root word is the P word followed by the
inverse of the associated swap permutation. -/
theorem futureWordConjugates_eq_maps_inverse {α : Type*}
    (w : List ((α → α) × Equiv.Perm α)) (x : α) :
    futureWordConjugates (Equiv.refl α) w x =
      futureWordMaps w ((futureWordSwapPerm w).symm x) := by
  -- Evaluate the preceding cancellation identity at the inverse-swapped input.
  have h := futureWordConjugates_swaps w (Equiv.refl α) ((futureWordSwapPerm w).symm x)
  simpa only [Equiv.refl_apply, ← futureWordSwapPerm_apply, Equiv.apply_symm_apply] using h

/-- BBO (5.3): permute the coordinates of a path ensemble. -/
def futureWordPermute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : Fin n → NonnegativePath) : Fin n → NonnegativePath := fun j => f (σ j)

/-- BBO (5.3): a coordinate permutation transports Q to the corresponding
permuted root, including its swap and gap supremum. -/
theorem futureWordQ_permute {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : Fin n → NonnegativePath) (p q : Fin n) :
    futureWordQ p q (futureWordPermute σ f) =
      futureWordPermute σ (futureWordQ (σ p) (σ q) f) := by
  -- Injectivity transports the two root indicators and the swap.
  funext j
  ext t
  simp only [futureWordQ, futureWordPermute, ContinuousMap.coe_mk, futureWordRoot,
    Equiv.swap_apply_def, σ.injective.eq_iff]
  split_ifs <;> rfl


/-- BBO (5.3), together with DOV E:W-Gdef: on zero-start paths the adjacent
Pitman update is Q after the corresponding coordinate swap. -/
theorem futureWordQ_swap_eq_adjacentPitmanUpdate {n : ℕ} (i : Fin n)
    (hi : i.val + 1 < n) (f : Fin n → NonnegativePath)
    (hzero : ∀ j, f j 0 = 0) :
    futureWordQ i ⟨i.val + 1, hi⟩
      (futureWordPermute (Equiv.swap i ⟨i.val + 1, hi⟩) f) =
      adjacentPitmanUpdate i hi f := by
  -- The swap changes the opposite gap to the adjacent update's gap.
  let k : Fin n := ⟨i.val + 1, hi⟩
  have hki : k ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [k] at hv
    omega
  funext j
  ext t
  by_cases hji : j = i
  · subst j
    simp [futureWordQ, futureWordPermute, futureWordRoot, adjacentPitmanUpdate,
      adjacentPitmanFirst, hzero, k, Ne.symm hki]
  · by_cases hjk : j = k
    · subst j
      simp [futureWordQ, futureWordPermute, futureWordRoot, adjacentPitmanUpdate,
        adjacentPitmanSecond, hzero, k, hki]
    · simp [futureWordQ, futureWordPermute, futureWordRoot, adjacentPitmanUpdate,
        hji, hjk, k]


/-- BBO (5.4): finite increment reversal is an involution on the horizon
for zero-start paths. -/
theorem futureWordReverse_involutive_on {n : ℕ} (T t : ℝ≥0) (ht : t ≤ T)
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) (j : Fin n) :
    futureWordReverse T (futureWordReverse T f) j t = f j t := by
  -- The two reflected times cancel inside the finite horizon.
  have htime : T - (T - t) = t := tsub_tsub_cancel_of_le ht
  simp only [futureWordReverse, ContinuousMap.coe_mk, tsub_self, htime, hzero]
  ring

/-- BBO (5.4): each finite future root transform starts at zero. -/
theorem futureWordD_zero {n : ℕ} (T : ℝ≥0) (p q : Fin n)
    (f : Fin n → NonnegativePath) (j : Fin n) : futureWordD T p q f j 0 = 0 := by
  -- An increment reversal vanishes at its initial time.
  simp [futureWordD, futureWordReverse]


/-- BBO (5.3): the accepted opposite-gap minimum is the negative of the
supremum of the root gap over the compact past interval. -/
theorem futureWordQ_gapSup {n : ℕ} (f : Fin n → NonnegativePath)
    (p q : Fin n) (t : ℝ≥0) :
    -runningGapMinimum (f q) (f p) t =
      sSup ((fun s : ℝ≥0 => f p s - f q s) '' Icc 0 t) := by
  -- Negating an attained minimum of the opposite gap gives an attained maximum.
  obtain ⟨s, hs, hmin, hsmin⟩ := runningGapMinimum_attained (f q) (f p) t
  have hc : Continuous (fun s : ℝ≥0 => f p s - f q s) :=
    (f p).continuous.sub (f q).continuous
  rw [hmin]
  apply le_antisymm
  · have h := le_csSup (isCompact_Icc.bddAbove_image hc.continuousOn)
      (show f p s - f q s ∈ (fun s : ℝ≥0 => f p s - f q s) '' Icc 0 t from
        ⟨s, hs, rfl⟩)
    linarith
  · apply csSup_le (show ((fun u : ℝ≥0 => f p u - f q u) '' Icc 0 t).Nonempty from ⟨_, ⟨s, hs,
    rfl⟩⟩)
    rintro _ ⟨u, hu, rfl⟩
    have h := hsmin u hu
    linarith

/-- BBO (5.3): Q is the root swap plus the root multiplied by the running
supremum of the gap. -/
theorem futureWordQ_apply {n : ℕ} (f : Fin n → NonnegativePath)
    (p q j : Fin n) (t : ℝ≥0) :
    futureWordQ p q f j t = f ((Equiv.swap p q) j) t +
      futureWordRoot p q j * sSup ((fun s : ℝ≥0 => f p s - f q s) '' Icc 0 t) := by
  -- Substitute the supremum identity in the continuous definition of Q.
  rw [← futureWordQ_gapSup]
  simp only [futureWordQ, ContinuousMap.coe_mk]
  ring


/-- BBO (5.3): the adjacent transposition on natural labels. -/
def futureWordNatSwap (i x : ℕ) : ℕ :=
  if x = i then i + 1 else if x = i + 1 then i else x

/-- BBO (5.3): compose adjacent transpositions with the first outermost. -/
def futureWordNatSwaps : List ℕ → ℕ → ℕ
  | [], x => x
  | i :: w, x => futureWordNatSwap i (futureWordNatSwaps w x)

private theorem futureWordNatSwaps_append (u v : List ℕ) (x : ℕ) :
    futureWordNatSwaps (u ++ v) x = futureWordNatSwaps u (futureWordNatSwaps v x) := by
  -- Unfold the outermost-first composition along the first list.
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, futureWordNatSwaps, ih]

private theorem futureWordNatSwaps_sweep (n x : ℕ) :
    futureWordNatSwaps (pitmanSweep n) x =
      if x = 0 then n else if x ≤ n then x - 1 else x := by
  -- A descending sweep sends zero to its end and lowers each other label once.
  induction n with
  | zero => simp [pitmanSweep, futureWordNatSwaps]; split_ifs <;> omega
  | succ n ih =>
      simp only [pitmanSweep, futureWordNatSwaps, ih, futureWordNatSwap]
      split_ifs <;> omega

/-- BBO (5.3): the canonical triangular swap word reverses its first n
natural labels and fixes every label outside that range. -/
theorem futureWordNatSwaps_canonical (n x : ℕ) :
    futureWordNatSwaps (pitmanCanonicalWord n) x =
      if x < n then n - 1 - x else x := by
  -- The last sweep moves zero to the new end and shifts the other labels down.
  induction n generalizing x with
  | zero => simp [pitmanCanonicalWord, futureWordNatSwaps]
  | succ n ih =>
      simp only [pitmanCanonicalWord, futureWordNatSwaps_append,
        futureWordNatSwaps_sweep, ih]
      split_ifs <;> omega


/-- BBO (5.3): an adjacent transposition on finite coordinate labels, with
indices beyond the last adjacent pair acting trivially. -/
def futureWordFinSwap (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : i + 1 < n then Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ else Equiv.refl _

/-- BBO (5.3): the permutation of a finite word of adjacent transpositions,
with its first transposition outermost. -/
def futureWordFinSwaps (n : ℕ) : List ℕ → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | i :: w => (futureWordFinSwaps n w).trans (futureWordFinSwap n i)

private theorem futureWordFinSwap_val (n i : ℕ) (hi : i + 1 < n) (x : Fin n) :
    (futureWordFinSwap n i x).val = futureWordNatSwap i x.val := by
  -- Finite and natural adjacent swaps agree when both indices are valid.
  simp only [futureWordFinSwap, dite_eq_left hi, Equiv.swap_apply_def, futureWordNatSwap,
    Fin.ext_iff]
  split_ifs <;> rfl

private theorem futureWordFinSwaps_val (n : ℕ) (w : List ℕ)
    (hw : ∀ i ∈ w, i + 1 < n) (x : Fin n) :
    (futureWordFinSwaps n w x).val = futureWordNatSwaps w x.val := by
  -- Transfer each valid swap through the first-outermost composition.
  induction w with
  | nil => rfl
  | cons i w ih =>
      simp only [futureWordFinSwaps, futureWordNatSwaps, Equiv.trans_apply]
      rw [futureWordFinSwap_val n i (hw i (by simp)), ih (by
        intro j hj
        exact hw j (by simp [hj]))]

/-- BBO (5.3): the canonical triangular adjacent-swap word is `Fin.rev`. -/
theorem futureWordFinSwaps_canonical (n : ℕ) :
    futureWordFinSwaps n (pitmanCanonicalWord n) = Fin.revPerm := by
  -- The natural-label formula is the value formula for finite reversal.
  ext x
  rw [futureWordFinSwaps_val n _ (by
    intro i hi
    exact mem_pitmanCanonicalWord_valid hi), futureWordNatSwaps_canonical]
  simp only [x.isLt, ↓reduceIte, Fin.revPerm_apply, Fin.val_rev]
  omega


/-- BBO (5.3): every successive conjugated adjacent root is positive, relative
to the permutation represented by the initial label map. -/
def futureWordNatPositive (φ : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | i :: w => φ i < φ (i + 1) ∧
      futureWordNatPositive (fun x => φ (futureWordNatSwap i x)) w

private theorem futureWordNatPositive_append (φ : ℕ → ℕ) (u v : List ℕ) :
    futureWordNatPositive φ (u ++ v) ↔
      futureWordNatPositive φ u ∧
      futureWordNatPositive (fun x => φ (futureWordNatSwaps u x)) v := by
  -- After the first block, its swap product is the new label map.
  induction u generalizing φ with
  | nil => simp [futureWordNatPositive, futureWordNatSwaps]
  | cons i u ih =>
      simp only [List.cons_append, futureWordNatPositive, futureWordNatSwaps, ih]
      tauto

private theorem futureWordNatPositive_range' (a k : ℕ) (φ : ℕ → ℕ)
    (hφ : ∀ x y, a ≤ x → x < y → y ≤ a + k → φ x < φ y) :
    futureWordNatPositive φ (List.range' a k) := by
  -- Each ascending swap sends the smallest remaining label to the next site.
  induction k generalizing a φ with
  | zero => simp [futureWordNatPositive]
  | succ k ih =>
      rw [List.range'_succ]
      simp only [futureWordNatPositive]
      refine ⟨hφ a (a + 1) (by omega) (by omega) (by omega), ?_⟩
      apply ih
      intro x y hax hxy hy
      have hya : y ≠ a := by omega
      have hya1 : y ≠ a + 1 := by omega
      by_cases hx : x = a + 1
      · subst x
        simpa [futureWordNatSwap, hya, hya1] using
          hφ a y (by omega) (by omega) (by omega)
      · have hxa : x ≠ a := by omega
        simpa [futureWordNatSwap, hxa, hx, hya, hya1] using
          hφ x y (by omega) hxy (by omega)

private theorem futureWordNatSwaps_range (n x : ℕ) :
    futureWordNatSwaps (List.range n) x =
      if x < n then x + 1 else if x = n then 0 else x := by
  -- An ascending sweep shifts earlier labels up and sends its end to zero.
  induction n generalizing x with
  | zero => simp [futureWordNatSwaps]
  | succ n ih =>
      rw [List.range_succ, futureWordNatSwaps_append]
      simp only [futureWordNatSwaps]
      rw [ih]
      simp only [futureWordNatSwap]
      split_ifs <;> omega

private theorem futureWordNatPositive_congr (m : ℕ) (w : List ℕ)
    (hw : ∀ i ∈ w, i + 1 < m) (φ ψ : ℕ → ℕ)
    (h : ∀ x < m, φ x = ψ x) :
    futureWordNatPositive φ w ↔ futureWordNatPositive ψ w := by
  -- Valid swaps preserve the bounded label set where the maps agree.
  induction w generalizing φ ψ with
  | nil => rfl
  | cons i w ih =>
      have hi := hw i (by simp)
      have htail : ∀ j ∈ w, j + 1 < m := by
        intro j hj
        exact hw j (by simp [hj])
      simp only [futureWordNatPositive, h i (by omega), h (i + 1) hi]
      apply and_congr Iff.rfl
      apply ih htail
      intro x hx
      apply h
      simp only [futureWordNatSwap]
      split_ifs <;> omega

private theorem futureWordNatPositive_shift (w : List ℕ) (φ : ℕ → ℕ) :
    futureWordNatPositive (fun x => φ x + 1) w ↔ futureWordNatPositive φ w := by
  -- Adding one to all labels preserves every strict comparison.
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih =>
      simp only [futureWordNatPositive, Nat.add_lt_add_iff_right, ih]

private theorem futureWordSweep_reverse (n : ℕ) : (pitmanSweep n).reverse = List.range n := by
  -- Reversing the descending sweep gives the ascending range.
  induction n with
  | zero => rfl
  | succ n ih => simp [pitmanSweep, ih, List.range_succ]

/-- BBO (5.3): in the first-outermost canonical triangular word, all
conjugated adjacent roots have their first label strictly below their second. -/
theorem futureWordNatPositive_canonical (n : ℕ) :
    futureWordNatPositive id (pitmanCanonicalWord n).reverse := by
  -- The first ascending block is positive; it raises the labels used by the
  -- remaining triangular word by one, preserving all of its inequalities.
  induction n with
  | zero => simp [pitmanCanonicalWord, futureWordNatPositive]
  | succ n ih =>
      simp only [pitmanCanonicalWord, List.reverse_append, futureWordSweep_reverse,
        futureWordNatPositive_append]
      constructor
      · rw [List.range_eq_range']
        exact futureWordNatPositive_range' 0 n id (by intro x y _ h _; exact h)
      · have hw : ∀ i ∈ (pitmanCanonicalWord n).reverse, i + 1 < n := by
          intro i hi
          exact mem_pitmanCanonicalWord_valid (by simpa using hi)
        have hcongr := futureWordNatPositive_congr n (pitmanCanonicalWord n).reverse hw
          (fun x => id (futureWordNatSwaps (List.range n) x)) (fun x => x + 1) (by
            intro x hx
            simp [futureWordNatSwaps_range, hx])
        rw [hcongr, futureWordNatPositive_shift]
        exact ih


private theorem futureWordNatPositive_prefix (φ : ℕ → ℕ) (u v : List ℕ) (i : ℕ)
    (h : futureWordNatPositive φ (u ++ i :: v)) :
    φ (futureWordNatSwaps u i) < φ (futureWordNatSwaps u (i + 1)) := by
  -- Advance through the prefix, accumulating its swaps in the label map.
  induction u generalizing φ with
  | nil => exact h.1
  | cons j u ih =>
      simp only [List.cons_append, futureWordNatPositive] at h
      simpa only [futureWordNatSwaps] using ih _ h.2

/-- BBO (5.3): for each occurrence in the canonical first-outermost word,
the preceding swaps turn its adjacent root into a positive finite root. -/
theorem futureWordFinSwaps_canonical_positive (n : ℕ) (u v : List ℕ) (i : ℕ)
    (hword : (pitmanCanonicalWord n).reverse = u ++ i :: v) :
    ∃ hi : i + 1 < n,
      futureWordFinSwaps n u ⟨i, by omega⟩ < futureWordFinSwaps n u ⟨i + 1, hi⟩ := by
  -- Every listed index is valid, including those in the prefix.
  have hall : ∀ j ∈ u ++ i :: v, j + 1 < n := by
    intro j hj
    apply mem_pitmanCanonicalWord_valid
    have hm : j ∈ (pitmanCanonicalWord n).reverse := by rw [hword]; exact hj
    simpa using hm
  have hi : i + 1 < n := hall i (by simp)
  have hu : ∀ j ∈ u, j + 1 < n := by
    intro j hj
    exact hall j (by simp [hj])
  refine ⟨hi, ?_⟩
  -- Transfer the strict natural-label comparison to finite coordinates.
  have hp := futureWordNatPositive_canonical n
  rw [hword] at hp
  have h := futureWordNatPositive_prefix id u v i hp
  change (futureWordFinSwaps n u ⟨i, by omega⟩).val <
    (futureWordFinSwaps n u ⟨i + 1, hi⟩).val
  simpa only [futureWordFinSwaps_val n u hu, id_eq] using h


/-- BBO (5.3): concatenating words composes their finite swap permutations. -/
theorem futureWordFinSwaps_append (n : ℕ) (u v : List ℕ) :
    futureWordFinSwaps n (u ++ v) =
      (futureWordFinSwaps n v).trans (futureWordFinSwaps n u) := by
  -- Composition follows the first-outermost list order.
  induction u with
  | nil => ext x; rfl
  | cons i u ih =>
      simp only [List.cons_append, futureWordFinSwaps, ih, Equiv.trans_assoc]

private theorem futureWordFinSwap_symm (n i : ℕ) :
    (futureWordFinSwap n i).symm = futureWordFinSwap n i := by
  -- Both an adjacent swap and the identity are involutions.
  by_cases h : i + 1 < n
  · simp [futureWordFinSwap, h]
  · simp [futureWordFinSwap, h]

private theorem futureWordFinSwaps_reverse (n : ℕ) (w : List ℕ) :
    futureWordFinSwaps n w.reverse = (futureWordFinSwaps n w).symm := by
  -- Reversing a product of involutions gives its inverse.
  induction w with
  | nil => rfl
  | cons i w ih =>
      simp only [List.reverse_cons, futureWordFinSwaps_append, futureWordFinSwaps,
        Equiv.refl_trans, ih, Equiv.symm_trans, futureWordFinSwap_symm]

/-- BBO (5.3): in first-outermost order the canonical swap permutation,
and hence its inverse, is coordinate reversal. -/
theorem futureWordFinSwaps_canonical_reverse (n : ℕ) :
    futureWordFinSwaps n (pitmanCanonicalWord n).reverse = Fin.revPerm := by
  -- Reverse the swap product and use involutivity of finite reversal.
  rw [futureWordFinSwaps_reverse, futureWordFinSwaps_canonical]
  rfl

/-- BBO (5.3): evaluate the Q word with roots transported by preceding swaps. -/
noncomputable def futureWordQAction {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    List ℕ → (Fin n → NonnegativePath) → Fin n → NonnegativePath
  | [], f => f
  | i :: w, f => if h : i + 1 < n then
      futureWordQ (σ ⟨i, by omega⟩) (σ ⟨i + 1, h⟩)
        (futureWordQAction ((futureWordFinSwap n i).trans σ) w f)
    else futureWordQAction σ w f

/-- BBO (5.3): transporting the adjacent roots factors the reverse-coordinate
Pitman action, with the preceding swaps acting on each successive root. -/
theorem futureWordQAction_eq {n : ℕ} (w : List ℕ) (σ : Equiv.Perm (Fin n))
    (f : Fin n → NonnegativePath) (hzero : ∀ j, f j 0 = 0) :
    let g := pitmanWordAction w.reverse (futureWordPermute ((futureWordFinSwaps n w).trans σ) f)
    futureWordQAction σ w f = futureWordPermute σ.symm g ∧ ∀ j, g j 0 = 0 := by
  -- Cancel the accumulated permutation at the empty word.
  induction w generalizing σ with
  | nil => exact ⟨funext fun j => congrArg f (σ.apply_symm_apply j).symm, fun _ => hzero _⟩
  | cons i w ih =>
    -- Transport the outer Q back to the adjacent root and absorb its swap.
    simp only [List.reverse_cons, pitmanWordAction, List.foldl_append, List.foldl_cons,
      List.foldl_nil, futureWordFinSwaps, Equiv.trans_assoc] at ih ⊢
    by_cases h : i + 1 < n
    · rw [futureWordQAction, dite_eq_left h, (ih ((futureWordFinSwap n i).trans σ)).1]
      simp only [futureWordFinSwap, dite_eq_left h, Equiv.symm_trans, Equiv.symm_swap, pitmanStep]
        at *
      have hz := (ih ((Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩).trans σ)).2
      have hp (g : Fin n → NonnegativePath) := futureWordQ_permute σ.symm
        (futureWordPermute (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) g)
        (σ ⟨i, by omega⟩) (σ ⟨i + 1, h⟩)
      simp only [Equiv.symm_apply_apply] at hp
      have hP := futureWordQ_swap_eq_adjacentPitmanUpdate ⟨i, by omega⟩ h _ hz
      exact ⟨(hp _).trans (congrArg (futureWordPermute σ.symm) hP),
        adjacentPitmanUpdate_zero _ h _ hz⟩
    · simpa [futureWordQAction, futureWordFinSwap, pitmanStep, h] using ih σ

end PathLaws.DL

end
