/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawCalculus
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Typical Bernoulli words and their first moments

Finite word probabilities and the expected internal frequency of a prescribed
word under the Bernoulli block law. These are the first-moment ingredients in
the block-painting proof of Kamae (1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

namespace Kamae1973

/-- Number of starts at which `w` occurs wholly inside the finite word `u`.
This is the internal-occurrence count in the typical-block step of Kamae
(1973), Theorem 3, p. 139. -/
def internalOccurrenceCount {b L r : ℕ}
    (u : Fin L → Fin b) (w : Fin r → Fin b) : ℕ :=
  ((Finset.univ : Finset (Fin (L + 1 - r))).filter fun
      (j : Fin (L + 1 - r)) =>
    ((List.ofFn u).drop j.1).take r = List.ofFn w).card

/-- Internal word frequency normalized by the ambient block length `L`, as in
the typical-block construction for Kamae (1973), Theorem 3, p. 139. -/
noncomputable def internalFrequency {b L r : ℕ}
    (u : Fin L → Fin b) (w : Fin r → Fin b) : ℝ :=
  (internalOccurrenceCount u w : ℝ) / (L : ℝ)

/-- Product probability of a length-`L` word under the letter law `P`. -/
noncomputable def bernoulliWordLaw {b : ℕ}
    (P : LetterDistribution b) (L : ℕ) : (Fin L → Fin b) → ℝ :=
  fun u => P.wordMass (List.ofFn u)

/-- A word is typical when every positive length at most `R` has internal
frequency within `β` of its Bernoulli mass. This is the finite typical-word
notion used in Kamae (1973), Theorem 3, p. 139. -/
def IsTypicalWord {b : ℕ} (P : LetterDistribution b)
    (L R : ℕ) (β : ℝ) (u : Fin L → Fin b) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ R →
    ∀ w : Fin r → Fin b,
      |internalFrequency u w - P.wordMass (List.ofFn w)| ≤ β

end Kamae1973

/-- Every finite probability vector has a letter of strictly positive mass.
This supplies the filler letter in the block-painting proof of Kamae (1973),
Theorem 3, p. 139. -/
theorem LetterDistribution.exists_prob_pos {b : ℕ}
    (P : LetterDistribution b) :
    ∃ a : Fin b, 0 < P.prob a := by
  classical
  by_contra h
  have hnonpos : ∀ a : Fin b, P.prob a ≤ 0 := by
    intro a
    exact le_of_not_gt fun ha => h ⟨a, ha⟩
  have hzero : ∀ a : Fin b, P.prob a = 0 := by
    intro a
    exact le_antisymm (hnonpos a) (P.nonneg a)
  have hsum : (∑ a : Fin b, P.prob a) = 0 := by
    simp [hzero]
  linarith [P.sum_eq_one]

/-- A chosen positive-mass letter of `P`. -/
noncomputable def LetterDistribution.positiveLetter {b : ℕ}
    (P : LetterDistribution b) : Fin b :=
  Classical.choose P.exists_prob_pos

/-- The chosen positive letter has strictly positive mass. -/
theorem LetterDistribution.positiveLetter_spec {b : ℕ}
    (P : LetterDistribution b) :
    0 < P.prob P.positiveLetter := by
  exact Classical.choose_spec P.exists_prob_pos

namespace Kamae1973

/-- Bernoulli word masses are nonnegative. -/
theorem bernoulliWordLaw_nonneg {b : ℕ}
    (P : LetterDistribution b) (L : ℕ) (u : Fin L → Fin b) :
    0 ≤ bernoulliWordLaw P L u := by
  exact P.wordMass_nonneg (List.ofFn u)

/-- Bernoulli word masses of a fixed length sum to one. -/
theorem bernoulliWordLaw_sum {b : ℕ}
    (P : LetterDistribution b) (L : ℕ) :
    ∑ u : Fin L → Fin b, bernoulliWordLaw P L u = 1 := by
  exact P.sum_wordMass L

/-- The finite Bernoulli law is definitionally the existing word-mass API. -/
theorem bernoulliWordLaw_eq_wordMass {b L : ℕ}
    (P : LetterDistribution b) (u : Fin L → Fin b) :
    bernoulliWordLaw P L u = P.wordMass (List.ofFn u) := by
  rfl

/-- The internal occurrence count is at most the number of admissible starts. -/
theorem internalOccurrenceCount_le {b L r : ℕ}
    (u : Fin L → Fin b) (w : Fin r → Fin b) :
    internalOccurrenceCount u w ≤ L + 1 - r := by
  unfold internalOccurrenceCount
  calc
    ((Finset.univ : Finset (Fin (L + 1 - r))).filter fun
        (j : Fin (L + 1 - r)) =>
      ((List.ofFn u).drop j.1).take r = List.ofFn w).card ≤
        (Finset.univ : Finset (Fin (L + 1 - r))).card :=
      Finset.card_filter_le _ _
    _ = L + 1 - r := by simp

private def finFunctionCastEquiv {α : Type*} {m n : ℕ} (h : m = n) :
    (Fin m → α) ≃ (Fin n → α) where
  toFun f i := f (Fin.cast h.symm i)
  invFun g i := g (Fin.cast h i)
  left_inv f := by
    funext i
    simp
  right_inv g := by
    funext i
    simp

private def appendFunctionEquiv {α : Type*} (m n : ℕ) :
    ((Fin m → α) × (Fin n → α)) ≃ (Fin (m + n) → α) where
  toFun fg := Fin.append fg.1 fg.2
  invFun f :=
    (fun i => f (Fin.castAdd n i), fun i => f (Fin.natAdd m i))
  left_inv fg := by
    rcases fg with ⟨f, g⟩
    apply Prod.ext
    · funext i
      simp
    · funext i
      simp
  right_inv f := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private def windowWordEquiv {α : Type*} {L r : ℕ}
    (j : ℕ) (hjr : j + r ≤ L) :
    ((Fin j → α) ×
      ((Fin r → α) × (Fin (L - (j + r)) → α))) ≃
        (Fin L → α) :=
  (((Equiv.prodCongr (Equiv.refl (Fin j → α))
      (appendFunctionEquiv r (L - (j + r)))).trans
    (appendFunctionEquiv j (r + (L - (j + r))))).trans
      (finFunctionCastEquiv (by omega)))

private theorem ofFn_finFunctionCastEquiv {α : Type*} {m n : ℕ}
    (h : m = n) (f : Fin m → α) :
    List.ofFn (finFunctionCastEquiv h f) = List.ofFn f := by
  subst n
  rfl

private theorem windowWordEquiv_ofFn {α : Type*} {L r : ℕ}
    (j : ℕ) (hjr : j + r ≤ L)
    (pre : Fin j → α) (middle : Fin r → α)
    (suffix : Fin (L - (j + r)) → α) :
    List.ofFn (windowWordEquiv j hjr (pre, (middle, suffix))) =
      List.ofFn pre ++ (List.ofFn middle ++ List.ofFn suffix) := by
  have hlen : j + (r + (L - (j + r))) = L := by
    omega
  change
    List.ofFn
        (finFunctionCastEquiv hlen
          (Fin.append pre (Fin.append middle suffix))) = _
  rw [ofFn_finFunctionCastEquiv]
  simp only [List.ofFn_fin_append]

private theorem windowWordEquiv_hit {b L r : ℕ}
    (j : ℕ) (hjr : j + r ≤ L)
    (pre : Fin j → Fin b) (middle w : Fin r → Fin b)
    (suffix : Fin (L - (j + r)) → Fin b) :
    ((List.ofFn
        (windowWordEquiv j hjr (pre, (middle, suffix)))).drop j).take r =
          List.ofFn w ↔ middle = w := by
  rw [windowWordEquiv_ofFn]
  have hpre : (List.ofFn pre).length = j := by
    simp
  rw [List.drop_left' hpre]
  have hmiddle : (List.ofFn middle).length = r := by
    simp
  rw [List.take_left' hmiddle, List.ofFn_inj]

private theorem bernoulliWordLaw_windowWordEquiv {b L r : ℕ}
    (P : LetterDistribution b) (j : ℕ) (hjr : j + r ≤ L)
    (pre : Fin j → Fin b) (middle : Fin r → Fin b)
    (suffix : Fin (L - (j + r)) → Fin b) :
    bernoulliWordLaw P L
        (windowWordEquiv j hjr (pre, (middle, suffix))) =
      bernoulliWordLaw P j pre *
        (bernoulliWordLaw P r middle *
          bernoulliWordLaw P (L - (j + r)) suffix) := by
  unfold bernoulliWordLaw
  rw [windowWordEquiv_ofFn, P.wordMass_append, P.wordMass_append]

private theorem sum_bernoulli_window {b L r : ℕ}
    (P : LetterDistribution b) (hr : r ≤ L)
    (j : Fin (L + 1 - r)) (w : Fin r → Fin b) :
    (∑ u : Fin L → Fin b,
      bernoulliWordLaw P L u *
        (if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
         then (1 : ℝ) else 0)) =
      P.wordMass (List.ofFn w) := by
  classical
  have hjr : (j : ℕ) + r ≤ L := by omega
  calc
    (∑ u : Fin L → Fin b,
        bernoulliWordLaw P L u *
          (if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
           then (1 : ℝ) else 0)) =
        ∑ z : (Fin (j : ℕ) → Fin b) ×
            ((Fin r → Fin b) ×
              (Fin (L - ((j : ℕ) + r)) → Fin b)),
          bernoulliWordLaw P L (windowWordEquiv (j : ℕ) hjr z) *
            (if ((List.ofFn
              (windowWordEquiv (j : ℕ) hjr z)).drop (j : ℕ)).take r =
                List.ofFn w then (1 : ℝ) else 0) := by
      exact ((windowWordEquiv (α := Fin b) (j : ℕ) hjr).sum_comp
        (fun u => bernoulliWordLaw P L u *
          (if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
           then (1 : ℝ) else 0))).symm
    _ = ∑ pre : Fin (j : ℕ) → Fin b,
        ∑ middle : Fin r → Fin b,
          ∑ suffix : Fin (L - ((j : ℕ) + r)) → Fin b,
            (bernoulliWordLaw P (j : ℕ) pre *
              (bernoulliWordLaw P r middle *
                bernoulliWordLaw P (L - ((j : ℕ) + r)) suffix)) *
              (if middle = w then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro pre _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro middle _
      apply Finset.sum_congr rfl
      intro suffix _
      rw [bernoulliWordLaw_windowWordEquiv]
      simp only [windowWordEquiv_hit]
    _ = ∑ pre : Fin (j : ℕ) → Fin b,
        ∑ middle : Fin r → Fin b,
          bernoulliWordLaw P (j : ℕ) pre *
            bernoulliWordLaw P r middle *
              (if middle = w then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro pre _
      apply Finset.sum_congr rfl
      intro middle _
      calc
        (∑ suffix : Fin (L - ((j : ℕ) + r)) → Fin b,
            (bernoulliWordLaw P (j : ℕ) pre *
              (bernoulliWordLaw P r middle *
                bernoulliWordLaw P (L - ((j : ℕ) + r)) suffix)) *
              (if middle = w then (1 : ℝ) else 0)) =
            (bernoulliWordLaw P (j : ℕ) pre *
              bernoulliWordLaw P r middle *
                (if middle = w then (1 : ℝ) else 0)) *
              (∑ suffix : Fin (L - ((j : ℕ) + r)) → Fin b,
                bernoulliWordLaw P (L - ((j : ℕ) + r)) suffix) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro suffix _
          ac_rfl
        _ = bernoulliWordLaw P (j : ℕ) pre *
            bernoulliWordLaw P r middle *
              (if middle = w then (1 : ℝ) else 0) := by
          rw [bernoulliWordLaw_sum, mul_one]
    _ = ∑ pre : Fin (j : ℕ) → Fin b,
        bernoulliWordLaw P (j : ℕ) pre *
          bernoulliWordLaw P r w := by
      apply Finset.sum_congr rfl
      intro pre _
      calc
        (∑ middle : Fin r → Fin b,
            bernoulliWordLaw P (j : ℕ) pre *
              bernoulliWordLaw P r middle *
                (if middle = w then (1 : ℝ) else 0)) =
            ∑ middle : Fin r → Fin b,
              if middle = w then
                bernoulliWordLaw P (j : ℕ) pre *
                  bernoulliWordLaw P r middle
              else 0 := by
          apply Finset.sum_congr rfl
          intro middle _
          by_cases hm : middle = w <;> simp [hm]
        _ = bernoulliWordLaw P (j : ℕ) pre *
            bernoulliWordLaw P r w := by
          simp
    _ = bernoulliWordLaw P r w := by
      rw [← Finset.sum_mul, bernoulliWordLaw_sum, one_mul]
    _ = P.wordMass (List.ofFn w) := by rfl

private theorem internalOccurrenceCount_cast_sum {b L r : ℕ}
    (u : Fin L → Fin b) (w : Fin r → Fin b) :
    (internalOccurrenceCount u w : ℝ) =
      ∑ j : Fin (L + 1 - r),
        if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
        then (1 : ℝ) else 0 := by
  classical
  unfold internalOccurrenceCount
  calc
    (((Finset.univ : Finset (Fin (L + 1 - r))).filter fun
        (j : Fin (L + 1 - r)) =>
      ((List.ofFn u).drop j.1).take r = List.ofFn w).card : ℝ) =
        ∑ j ∈ ((Finset.univ : Finset (Fin (L + 1 - r))).filter fun
          (j : Fin (L + 1 - r)) =>
            ((List.ofFn u).drop j.1).take r = List.ofFn w),
          (1 : ℝ) := by simp
    _ = ∑ j : Fin (L + 1 - r),
        if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
        then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]

theorem finiteExpectation_internalOccurrenceCount {b L r : ℕ}
    (P : LetterDistribution b) (hr : r ≤ L)
    (w : Fin r → Fin b) :
    finiteExpectation (bernoulliWordLaw P L)
        (fun u => (internalOccurrenceCount u w : ℝ)) =
      ((L + 1 - r : ℕ) : ℝ) * P.wordMass (List.ofFn w) := by
  classical
  unfold finiteExpectation
  calc
    (∑ u : Fin L → Fin b,
        bernoulliWordLaw P L u * (internalOccurrenceCount u w : ℝ)) =
        ∑ u : Fin L → Fin b,
          bernoulliWordLaw P L u *
            (∑ j : Fin (L + 1 - r),
              if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
              then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [internalOccurrenceCount_cast_sum]
    _ = ∑ u : Fin L → Fin b, ∑ j : Fin (L + 1 - r),
          bernoulliWordLaw P L u *
            (if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
             then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
    _ = ∑ j : Fin (L + 1 - r), ∑ u : Fin L → Fin b,
          bernoulliWordLaw P L u *
            (if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
             then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ _j : Fin (L + 1 - r),
          P.wordMass (List.ofFn w) := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_bernoulli_window P hr j w
    _ = ((L + 1 - r : ℕ) : ℝ) * P.wordMass (List.ofFn w) := by
      simp

/-- The expected internal frequency is the number of admissible starts divided
by `L`, times the prescribed Bernoulli word mass. This is the expectation
identity in the typical-block step of Kamae (1973), Theorem 3, p. 139. -/
theorem finiteExpectation_internalFrequency {b L r : ℕ}
    (P : LetterDistribution b) (_hL : 0 < L) (hr : r ≤ L)
    (w : Fin r → Fin b) :
    finiteExpectation (bernoulliWordLaw P L)
        (fun u => internalFrequency u w) =
      ((L + 1 - r : ℕ) : ℝ) / (L : ℝ) *
        P.wordMass (List.ofFn w) := by
  calc
    finiteExpectation (bernoulliWordLaw P L)
        (fun u => internalFrequency u w) =
        finiteExpectation (bernoulliWordLaw P L)
          (fun u => (internalOccurrenceCount u w : ℝ)) / (L : ℝ) := by
      unfold finiteExpectation internalFrequency
      simp only [div_eq_mul_inv, ← mul_assoc]
      rw [Finset.sum_mul]
    _ = (((L + 1 - r : ℕ) : ℝ) *
          P.wordMass (List.ofFn w)) / (L : ℝ) := by
      rw [finiteExpectation_internalOccurrenceCount P hr]
    _ = ((L + 1 - r : ℕ) : ℝ) / (L : ℝ) *
        P.wordMass (List.ofFn w) := by
      simp only [div_eq_mul_inv]
      ac_rfl

/-- The expected internal frequency differs from the target word mass only by
the deterministic missing-edge proportion. This is the bias estimate in the
typical-block step of Kamae (1973), Theorem 3, p. 139. -/
theorem internalFrequency_expectation_bias {b L r : ℕ}
    (P : LetterDistribution b) (hL : 0 < L) (hr : 1 ≤ r)
    (hrL : r ≤ L) (w : Fin r → Fin b) :
    |finiteExpectation (bernoulliWordLaw P L)
        (fun u => internalFrequency u w) -
      P.wordMass (List.ofFn w)| ≤
      ((r - 1 : ℕ) : ℝ) / (L : ℝ) := by
  rw [finiteExpectation_internalFrequency P hL hrL w]
  have hdle : r - 1 ≤ L := (Nat.sub_le r 1).trans hrL
  have hs : L + 1 - r = L - (r - 1) := by omega
  have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLreal
  have hp0 : 0 ≤ P.wordMass (List.ofFn w) :=
    P.wordMass_nonneg (List.ofFn w)
  have hp1 : P.wordMass (List.ofFn w) ≤ 1 :=
    P.wordMass_le_one (List.ofFn w)
  have hfrac :
      0 ≤ ((r - 1 : ℕ) : ℝ) / (L : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hLreal.le
  rw [hs, Nat.cast_sub hdle, sub_div, div_self hLne]
  have heq :
      (1 - ((r - 1 : ℕ) : ℝ) / (L : ℝ)) *
          P.wordMass (List.ofFn w) - P.wordMass (List.ofFn w) =
        -(((r - 1 : ℕ) : ℝ) / (L : ℝ) *
          P.wordMass (List.ofFn w)) := by
    rw [sub_mul, one_mul]
    linarith
  rw [heq, abs_neg, abs_of_nonneg (mul_nonneg hfrac hp0)]
  simpa using mul_le_mul_of_nonneg_left hp1 hfrac

end Kamae1973

end Agafonov
