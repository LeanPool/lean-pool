/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.TypicalWordExpectation
public import Mathlib.Tactic.Ring

/-!
# Variance of internal word frequencies

The internal occurrence count is written as a sum of Bernoulli indicators.
Indicators at disjoint starts factor, while each start overlaps at most
`2 * r - 1` starts.  This gives the variance estimate in the finite-typical-word
step of Kamae (1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

private def occurrenceIndicator {b L r : ℕ}
    (u : Fin L → Fin b) (j : Fin (L + 1 - r))
    (w : Fin r → Fin b) : ℝ :=
  if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w then 1 else 0

private def varianceFinFunctionCastEquiv {α : Type*} {m n : ℕ}
    (h : m = n) : (Fin m → α) ≃ (Fin n → α) where
  toFun f i := f (Fin.cast h.symm i)
  invFun g i := g (Fin.cast h i)
  left_inv f := by
    funext i
    simp
  right_inv g := by
    funext i
    simp

private def varianceAppendFunctionEquiv {α : Type*} (m n : ℕ) :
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

private def varianceWindowWordEquiv {α : Type*} {L r : ℕ}
    (j : ℕ) (hjr : j + r ≤ L) :
    ((Fin j → α) ×
      ((Fin r → α) × (Fin (L - (j + r)) → α))) ≃
        (Fin L → α) :=
  (((Equiv.prodCongr (Equiv.refl (Fin j → α))
      (varianceAppendFunctionEquiv r (L - (j + r)))).trans
    (varianceAppendFunctionEquiv j (r + (L - (j + r))))).trans
      (varianceFinFunctionCastEquiv (by omega)))

private theorem varianceOfFnFinFunctionCastEquiv {α : Type*} {m n : ℕ}
    (h : m = n) (f : Fin m → α) :
    List.ofFn (varianceFinFunctionCastEquiv h f) = List.ofFn f := by
  subst n
  rfl

private theorem varianceWindowWordEquiv_ofFn {α : Type*} {L r : ℕ}
    (j : ℕ) (hjr : j + r ≤ L)
    (pre : Fin j → α) (middle : Fin r → α)
    (suffix : Fin (L - (j + r)) → α) :
    List.ofFn (varianceWindowWordEquiv j hjr (pre, (middle, suffix))) =
      List.ofFn pre ++ (List.ofFn middle ++ List.ofFn suffix) := by
  have hlen : j + (r + (L - (j + r))) = L := by
    omega
  change
    List.ofFn
        (varianceFinFunctionCastEquiv hlen
          (Fin.append pre (Fin.append middle suffix))) = _
  rw [varianceOfFnFinFunctionCastEquiv]
  simp only [List.ofFn_fin_append]

private theorem varianceWindowWordEquiv_hit {b L r : ℕ}
    (j : ℕ) (hjr : j + r ≤ L)
    (pre : Fin j → Fin b) (middle w : Fin r → Fin b)
    (suffix : Fin (L - (j + r)) → Fin b) :
    ((List.ofFn
        (varianceWindowWordEquiv j hjr (pre, (middle, suffix)))).drop j).take r =
          List.ofFn w ↔ middle = w := by
  rw [varianceWindowWordEquiv_ofFn]
  have hpre : (List.ofFn pre).length = j := by
    simp
  rw [List.drop_left' hpre]
  have hmiddle : (List.ofFn middle).length = r := by
    simp
  rw [List.take_left' hmiddle, List.ofFn_inj]

private theorem bernoulliWordLaw_varianceWindowWordEquiv {b L r : ℕ}
    (P : LetterDistribution b) (j : ℕ) (hjr : j + r ≤ L)
    (pre : Fin j → Fin b) (middle : Fin r → Fin b)
    (suffix : Fin (L - (j + r)) → Fin b) :
    bernoulliWordLaw P L
        (varianceWindowWordEquiv j hjr (pre, (middle, suffix))) =
      bernoulliWordLaw P j pre *
        (bernoulliWordLaw P r middle *
          bernoulliWordLaw P (L - (j + r)) suffix) := by
  unfold bernoulliWordLaw
  rw [varianceWindowWordEquiv_ofFn, P.wordMass_append, P.wordMass_append]

private theorem varianceSumBernoulliWindow {b L r : ℕ}
    (P : LetterDistribution b) (hr : r ≤ L)
    (j : Fin (L + 1 - r)) (w : Fin r → Fin b) :
    (∑ u : Fin L → Fin b,
      bernoulliWordLaw P L u *
        (if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
         then (1 : ℝ) else 0)) =
      P.wordMass (List.ofFn w) := by
  classical
  have hjr : (j : ℕ) + r ≤ L := by
    omega
  calc
    (∑ u : Fin L → Fin b,
        bernoulliWordLaw P L u *
          (if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
           then (1 : ℝ) else 0)) =
        ∑ z : (Fin (j : ℕ) → Fin b) ×
            ((Fin r → Fin b) ×
              (Fin (L - ((j : ℕ) + r)) → Fin b)),
          bernoulliWordLaw P L
              (varianceWindowWordEquiv (j : ℕ) hjr z) *
            (if ((List.ofFn
              (varianceWindowWordEquiv (j : ℕ) hjr z)).drop
                (j : ℕ)).take r = List.ofFn w then (1 : ℝ) else 0) := by
      exact ((varianceWindowWordEquiv (α := Fin b) (j : ℕ) hjr).sum_comp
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
      rw [bernoulliWordLaw_varianceWindowWordEquiv]
      simp only [varianceWindowWordEquiv_hit]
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
          ring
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
    _ = P.wordMass (List.ofFn w) := by
      rfl

private theorem varianceSumOccurrenceIndicator {b L r : ℕ}
    (P : LetterDistribution b) (hr : r ≤ L)
    (j : Fin (L + 1 - r)) (w : Fin r → Fin b) :
    (∑ u : Fin L → Fin b,
      bernoulliWordLaw P L u * occurrenceIndicator u j w) =
      P.wordMass (List.ofFn w) := by
  simpa [occurrenceIndicator] using varianceSumBernoulliWindow P hr j w

private theorem varianceWindowWordEquiv_later_hit {α : Type*} {L r : ℕ}
    (j k : ℕ) (hjr : j + r ≤ L) (hjk : j + r ≤ k)
    (pre : Fin j → α) (middle : Fin r → α)
    (suffix : Fin (L - (j + r)) → α) (w : Fin r → α) :
    ((List.ofFn
        (varianceWindowWordEquiv j hjr (pre, (middle, suffix)))).drop k).take r =
          List.ofFn w ↔
      ((List.ofFn suffix).drop (k - (j + r))).take r = List.ofFn w := by
  rw [varianceWindowWordEquiv_ofFn, ← List.append_assoc]
  have hprefix :
      (List.ofFn pre ++ List.ofFn middle).length = j + r := by
    simp
  have hk : k = (j + r) + (k - (j + r)) := by
    omega
  rw [hk, ← List.drop_drop, List.drop_left' hprefix]
  simp only [Nat.add_sub_cancel_left]

private theorem varianceSumBernoulliSeparatedWindows {b L r : ℕ}
    (P : LetterDistribution b) (hrL : r ≤ L)
    (j k : Fin (L + 1 - r)) (hjk : (j : ℕ) + r ≤ (k : ℕ))
    (w : Fin r → Fin b) :
    (∑ u : Fin L → Fin b,
      bernoulliWordLaw P L u *
        occurrenceIndicator u j w * occurrenceIndicator u k w) =
      P.wordMass (List.ofFn w) ^ 2 := by
  classical
  have hjr : (j : ℕ) + r ≤ L := by
    omega
  have hkr : (k : ℕ) + r ≤ L := by
    omega
  have htailR : r ≤ L - ((j : ℕ) + r) := by
    omega
  let g : Fin ((L - ((j : ℕ) + r)) + 1 - r) :=
    ⟨(k : ℕ) - ((j : ℕ) + r), by omega⟩
  have htailSum :
      (∑ suffix : Fin (L - ((j : ℕ) + r)) → Fin b,
        bernoulliWordLaw P (L - ((j : ℕ) + r)) suffix *
          (if ((List.ofFn suffix).drop
              ((k : ℕ) - ((j : ℕ) + r))).take r = List.ofFn w
           then (1 : ℝ) else 0)) =
        P.wordMass (List.ofFn w) := by
    simpa [g] using varianceSumBernoulliWindow P htailR g w
  calc
    (∑ u : Fin L → Fin b,
        bernoulliWordLaw P L u *
          occurrenceIndicator u j w * occurrenceIndicator u k w) =
        ∑ z : (Fin (j : ℕ) → Fin b) ×
            ((Fin r → Fin b) ×
              (Fin (L - ((j : ℕ) + r)) → Fin b)),
          bernoulliWordLaw P L
              (varianceWindowWordEquiv (j : ℕ) hjr z) *
            occurrenceIndicator
              (varianceWindowWordEquiv (j : ℕ) hjr z) j w *
            occurrenceIndicator
              (varianceWindowWordEquiv (j : ℕ) hjr z) k w := by
      exact ((varianceWindowWordEquiv (α := Fin b) (j : ℕ) hjr).sum_comp
        (fun u => bernoulliWordLaw P L u *
          occurrenceIndicator u j w * occurrenceIndicator u k w)).symm
    _ = ∑ pre : Fin (j : ℕ) → Fin b,
        ∑ middle : Fin r → Fin b,
          ∑ suffix : Fin (L - ((j : ℕ) + r)) → Fin b,
            (bernoulliWordLaw P (j : ℕ) pre *
              (bernoulliWordLaw P r middle *
                bernoulliWordLaw P (L - ((j : ℕ) + r)) suffix)) *
              (if middle = w then (1 : ℝ) else 0) *
              (if ((List.ofFn suffix).drop
                  ((k : ℕ) - ((j : ℕ) + r))).take r = List.ofFn w
               then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro pre _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro middle _
      apply Finset.sum_congr rfl
      intro suffix _
      have hfirst :=
        varianceWindowWordEquiv_hit (j := (j : ℕ)) hjr pre middle w suffix
      have hlater :=
        varianceWindowWordEquiv_later_hit
          (j := (j : ℕ)) (k := (k : ℕ)) hjr hjk pre middle suffix w
      rw [bernoulliWordLaw_varianceWindowWordEquiv]
      unfold occurrenceIndicator
      simp only [hfirst, hlater]
    _ = ∑ pre : Fin (j : ℕ) → Fin b,
        ∑ middle : Fin r → Fin b,
          (bernoulliWordLaw P (j : ℕ) pre *
            bernoulliWordLaw P r middle *
              (if middle = w then (1 : ℝ) else 0)) *
            P.wordMass (List.ofFn w) := by
      apply Finset.sum_congr rfl
      intro pre _
      apply Finset.sum_congr rfl
      intro middle _
      calc
        (∑ suffix : Fin (L - ((j : ℕ) + r)) → Fin b,
            (bernoulliWordLaw P (j : ℕ) pre *
              (bernoulliWordLaw P r middle *
                bernoulliWordLaw P (L - ((j : ℕ) + r)) suffix)) *
              (if middle = w then (1 : ℝ) else 0) *
              (if ((List.ofFn suffix).drop
                  ((k : ℕ) - ((j : ℕ) + r))).take r = List.ofFn w
               then (1 : ℝ) else 0)) =
            (bernoulliWordLaw P (j : ℕ) pre *
              bernoulliWordLaw P r middle *
                (if middle = w then (1 : ℝ) else 0)) *
              (∑ suffix : Fin (L - ((j : ℕ) + r)) → Fin b,
                bernoulliWordLaw P (L - ((j : ℕ) + r)) suffix *
                  (if ((List.ofFn suffix).drop
                      ((k : ℕ) - ((j : ℕ) + r))).take r = List.ofFn w
                   then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro suffix _
          ring
        _ = (bernoulliWordLaw P (j : ℕ) pre *
              bernoulliWordLaw P r middle *
                (if middle = w then (1 : ℝ) else 0)) *
              P.wordMass (List.ofFn w) := by
          rw [htailSum]
    _ = ∑ pre : Fin (j : ℕ) → Fin b,
        bernoulliWordLaw P (j : ℕ) pre *
          (P.wordMass (List.ofFn w) * P.wordMass (List.ofFn w)) := by
      apply Finset.sum_congr rfl
      intro pre _
      calc
        (∑ middle : Fin r → Fin b,
            (bernoulliWordLaw P (j : ℕ) pre *
              bernoulliWordLaw P r middle *
                (if middle = w then (1 : ℝ) else 0)) *
              P.wordMass (List.ofFn w)) =
            ∑ middle : Fin r → Fin b,
              if middle = w then
                bernoulliWordLaw P (j : ℕ) pre *
                  bernoulliWordLaw P r middle *
                    P.wordMass (List.ofFn w)
              else 0 := by
          apply Finset.sum_congr rfl
          intro middle _
          by_cases hm : middle = w <;> simp [hm]
        _ = bernoulliWordLaw P (j : ℕ) pre *
              bernoulliWordLaw P r w * P.wordMass (List.ofFn w) := by
          simp
        _ = bernoulliWordLaw P (j : ℕ) pre *
              (P.wordMass (List.ofFn w) * P.wordMass (List.ofFn w)) := by
          rw [bernoulliWordLaw_eq_wordMass P w]
          ring
    _ = P.wordMass (List.ofFn w) * P.wordMass (List.ofFn w) := by
      rw [← Finset.sum_mul, bernoulliWordLaw_sum, one_mul]
    _ = P.wordMass (List.ofFn w) ^ 2 := by
      ring

private theorem varianceInternalOccurrenceCount_cast_sum {b L r : ℕ}
    (u : Fin L → Fin b) (w : Fin r → Fin b) :
    (internalOccurrenceCount u w : ℝ) =
      ∑ j : Fin (L + 1 - r), occurrenceIndicator u j w := by
  classical
  unfold internalOccurrenceCount occurrenceIndicator
  calc
    (((Finset.univ : Finset (Fin (L + 1 - r))).filter fun
        (j : Fin (L + 1 - r)) =>
      ((List.ofFn u).drop j.val).take r = List.ofFn w).card : ℝ) =
        ∑ j ∈ ((Finset.univ : Finset (Fin (L + 1 - r))).filter fun
          (j : Fin (L + 1 - r)) =>
            ((List.ofFn u).drop j.val).take r = List.ofFn w),
          (1 : ℝ) := by
      simp
    _ = ∑ j : Fin (L + 1 - r),
        if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
        then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]

private theorem varianceInternalFrequency_centered {b L r : ℕ}
    (P : LetterDistribution b) (u : Fin L → Fin b)
    (w : Fin r → Fin b) :
    internalFrequency u w -
        ((L + 1 - r : ℕ) : ℝ) / (L : ℝ) *
          P.wordMass (List.ofFn w) =
      (∑ j : Fin (L + 1 - r),
          (occurrenceIndicator u j w - P.wordMass (List.ofFn w))) /
        (L : ℝ) := by
  rw [internalFrequency, varianceInternalOccurrenceCount_cast_sum]
  rw [Finset.sum_sub_distrib]
  have hconst :
      (∑ _j : Fin (L + 1 - r), P.wordMass (List.ofFn w)) =
        ((L + 1 - r : ℕ) : ℝ) * P.wordMass (List.ofFn w) := by
    simp
  rw [hconst]
  ring

private theorem finiteExpectation_sum_sq_div
    {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (z : I → Ω → ℝ) (d : ℝ) :
    finiteExpectation p (fun ω => ((∑ i, z i ω) / d) ^ 2) =
      (∑ i, ∑ j,
        finiteExpectation p (fun ω => z i ω * z j ω)) / d ^ 2 := by
  classical
  unfold finiteExpectation
  have hsquare (ω : Ω) :
      ((∑ i, z i ω) / d) ^ 2 =
        (∑ i, ∑ j, z i ω * z j ω) / d ^ 2 := by
    rw [div_pow]
    apply congrArg (fun x : ℝ => x / d ^ 2)
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  calc
    (∑ ω, p ω * ((∑ i, z i ω) / d) ^ 2) =
        ∑ ω, p ω * ((∑ i, ∑ j, z i ω * z j ω) / d ^ 2) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [hsquare]
    _ = (∑ ω, p ω * (∑ i, ∑ j, z i ω * z j ω)) / d ^ 2 := by
      simp only [div_eq_mul_inv, ← mul_assoc]
      rw [← Finset.sum_mul]
    _ = (∑ ω, ∑ i, ∑ j, p ω * (z i ω * z j ω)) / d ^ 2 := by
      apply congrArg (fun x : ℝ => x / d ^ 2)
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = (∑ i, ∑ j, ∑ ω, p ω * (z i ω * z j ω)) / d ^ 2 := by
      apply congrArg (fun x : ℝ => x / d ^ 2)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = (∑ i, ∑ j, ∑ ω, p ω * (z i ω * z j ω)) / d ^ 2 := rfl

private theorem varianceInternalFrequency_identity {b L r : ℕ}
    (P : LetterDistribution b) (hL : 0 < L) (hrL : r ≤ L)
    (w : Fin r → Fin b) :
    finiteVariance (bernoulliWordLaw P L)
        (fun u => internalFrequency u w) =
      (∑ j : Fin (L + 1 - r),
        ∑ k : Fin (L + 1 - r),
          finiteExpectation (bernoulliWordLaw P L)
            (fun u =>
              (occurrenceIndicator u j w - P.wordMass (List.ofFn w)) *
                (occurrenceIndicator u k w - P.wordMass (List.ofFn w)))) /
        (L : ℝ) ^ 2 := by
  unfold finiteVariance
  rw [finiteExpectation_internalFrequency P hL hrL w]
  calc
    finiteExpectation (bernoulliWordLaw P L)
        (fun u =>
          (internalFrequency u w -
            ((L + 1 - r : ℕ) : ℝ) / (L : ℝ) *
              P.wordMass (List.ofFn w)) ^ 2) =
      finiteExpectation (bernoulliWordLaw P L)
        (fun u =>
          ((∑ j : Fin (L + 1 - r),
              (occurrenceIndicator u j w - P.wordMass (List.ofFn w))) /
            (L : ℝ)) ^ 2) := by
      unfold finiteExpectation
      apply Finset.sum_congr rfl
      intro u _
      simp only
      rw [varianceInternalFrequency_centered]
    _ = (∑ j : Fin (L + 1 - r),
        ∑ k : Fin (L + 1 - r),
          finiteExpectation (bernoulliWordLaw P L)
            (fun u =>
              (occurrenceIndicator u j w - P.wordMass (List.ofFn w)) *
                (occurrenceIndicator u k w - P.wordMass (List.ofFn w)))) /
          (L : ℝ) ^ 2 := by
      exact finiteExpectation_sum_sq_div
        (bernoulliWordLaw P L)
        (fun j : Fin (L + 1 - r) =>
          fun u : Fin L → Fin b =>
            occurrenceIndicator u j w - P.wordMass (List.ofFn w))
        (L : ℝ)

private theorem varianceCenteredOccurrenceProduct_eq {b L r : ℕ}
    (P : LetterDistribution b) (hrL : r ≤ L)
    (w : Fin r → Fin b) (j k : Fin (L + 1 - r)) :
    finiteExpectation (bernoulliWordLaw P L)
        (fun u =>
          (occurrenceIndicator u j w - P.wordMass (List.ofFn w)) *
            (occurrenceIndicator u k w - P.wordMass (List.ofFn w))) =
      (∑ u : Fin L → Fin b,
        bernoulliWordLaw P L u * occurrenceIndicator u j w *
          occurrenceIndicator u k w) -
        P.wordMass (List.ofFn w) ^ 2 := by
  classical
  unfold finiteExpectation
  calc
    (∑ u : Fin L → Fin b,
        bernoulliWordLaw P L u *
          ((occurrenceIndicator u j w - P.wordMass (List.ofFn w)) *
            (occurrenceIndicator u k w - P.wordMass (List.ofFn w)))) =
      ∑ u : Fin L → Fin b,
        (bernoulliWordLaw P L u * occurrenceIndicator u j w *
            occurrenceIndicator u k w -
          P.wordMass (List.ofFn w) *
            (bernoulliWordLaw P L u * occurrenceIndicator u j w) -
          P.wordMass (List.ofFn w) *
            (bernoulliWordLaw P L u * occurrenceIndicator u k w) +
          P.wordMass (List.ofFn w) ^ 2 * bernoulliWordLaw P L u) := by
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = (∑ u : Fin L → Fin b,
          bernoulliWordLaw P L u * occurrenceIndicator u j w *
            occurrenceIndicator u k w) -
        P.wordMass (List.ofFn w) *
          (∑ u : Fin L → Fin b,
            bernoulliWordLaw P L u * occurrenceIndicator u j w) -
        P.wordMass (List.ofFn w) *
          (∑ u : Fin L → Fin b,
            bernoulliWordLaw P L u * occurrenceIndicator u k w) +
        P.wordMass (List.ofFn w) ^ 2 *
          (∑ u : Fin L → Fin b, bernoulliWordLaw P L u) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (∑ u : Fin L → Fin b,
          bernoulliWordLaw P L u * occurrenceIndicator u j w *
            occurrenceIndicator u k w) -
        P.wordMass (List.ofFn w) ^ 2 := by
      rw [varianceSumOccurrenceIndicator P hrL j w,
        varianceSumOccurrenceIndicator P hrL k w,
        bernoulliWordLaw_sum]
      ring

private theorem variancePairMoment_le_wordMass {b L r : ℕ}
    (P : LetterDistribution b) (hrL : r ≤ L)
    (w : Fin r → Fin b) (j k : Fin (L + 1 - r)) :
    (∑ u : Fin L → Fin b,
      bernoulliWordLaw P L u * occurrenceIndicator u j w *
        occurrenceIndicator u k w) ≤
      P.wordMass (List.ofFn w) := by
  classical
  calc
    (∑ u : Fin L → Fin b,
        bernoulliWordLaw P L u * occurrenceIndicator u j w *
          occurrenceIndicator u k w) ≤
      ∑ u : Fin L → Fin b,
        bernoulliWordLaw P L u * occurrenceIndicator u j w := by
      apply Finset.sum_le_sum
      intro u _
      have hp : 0 ≤ bernoulliWordLaw P L u :=
        bernoulliWordLaw_nonneg P L u
      by_cases hj :
          ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w
      · by_cases hk :
            ((List.ofFn u).drop (k : ℕ)).take r = List.ofFn w
        · simp [occurrenceIndicator, hj, hk]
        · simpa [occurrenceIndicator, hj, hk] using hp
      · simp [occurrenceIndicator, hj]
    _ = P.wordMass (List.ofFn w) :=
      varianceSumOccurrenceIndicator P hrL j w

private def startsOverlap {L r : ℕ}
    (j k : Fin (L + 1 - r)) : Prop :=
  (j : ℕ) < (k : ℕ) + r ∧ (k : ℕ) < (j : ℕ) + r

private instance decidableStartsOverlap {L r : ℕ}
    (j k : Fin (L + 1 - r)) : Decidable (startsOverlap j k) := by
  unfold startsOverlap
  infer_instance

private theorem variancePairMoment_eq_of_not_overlap {b L r : ℕ}
    (P : LetterDistribution b) (hrL : r ≤ L)
    (w : Fin r → Fin b) (j k : Fin (L + 1 - r))
    (hnot : ¬ startsOverlap j k) :
    (∑ u : Fin L → Fin b,
      bernoulliWordLaw P L u * occurrenceIndicator u j w *
        occurrenceIndicator u k w) =
      P.wordMass (List.ofFn w) ^ 2 := by
  by_cases hjk : (j : ℕ) + r ≤ (k : ℕ)
  · exact varianceSumBernoulliSeparatedWindows P hrL j k hjk w
  · have hkj : (k : ℕ) + r ≤ (j : ℕ) := by
      unfold startsOverlap at hnot
      omega
    calc
      (∑ u : Fin L → Fin b,
          bernoulliWordLaw P L u * occurrenceIndicator u j w *
            occurrenceIndicator u k w) =
        ∑ u : Fin L → Fin b,
          bernoulliWordLaw P L u * occurrenceIndicator u k w *
            occurrenceIndicator u j w := by
          apply Finset.sum_congr rfl
          intro u _
          ring
      _ = P.wordMass (List.ofFn w) ^ 2 :=
        varianceSumBernoulliSeparatedWindows P hrL k j hkj w

private theorem varianceCenteredOccurrenceProduct_le {b L r : ℕ}
    (P : LetterDistribution b) (hrL : r ≤ L)
    (w : Fin r → Fin b) (j k : Fin (L + 1 - r)) :
    finiteExpectation (bernoulliWordLaw P L)
        (fun u =>
          (occurrenceIndicator u j w - P.wordMass (List.ofFn w)) *
            (occurrenceIndicator u k w - P.wordMass (List.ofFn w))) ≤
      if startsOverlap j k then (1 : ℝ) / 4 else 0 := by
  by_cases hover : startsOverlap j k
  · rw [varianceCenteredOccurrenceProduct_eq P hrL w j k, ite_eq_left hover]
    have hpair := variancePairMoment_le_wordMass P hrL w j k
    have hquad :
        P.wordMass (List.ofFn w) - P.wordMass (List.ofFn w) ^ 2 ≤
          (1 : ℝ) / 4 := by
      nlinarith [sq_nonneg (P.wordMass (List.ofFn w) - (1 : ℝ) / 2)]
    linarith
  · rw [varianceCenteredOccurrenceProduct_eq P hrL w j k, ite_eq_right hover,
      variancePairMoment_eq_of_not_overlap P hrL w j k hover]
    simp

private theorem varianceOverlapCount_le {L r : ℕ}
    (j : Fin (L + 1 - r)) :
    ((Finset.univ : Finset (Fin (L + 1 - r))).filter
      (fun k => startsOverlap j k)).card ≤ 2 * r - 1 := by
  classical
  let encode :
      {k : Fin (L + 1 - r) // startsOverlap j k} → Fin (2 * r - 1) :=
    fun k =>
      if h : (k.val : ℕ) ≤ (j : ℕ) then
        ⟨(j : ℕ) - (k.val : ℕ), by
          have hover := k.property
          unfold startsOverlap at hover
          omega⟩
      else
        ⟨r + ((k.val : ℕ) - (j : ℕ) - 1), by
          have hover := k.property
          unfold startsOverlap at hover
          omega⟩
  have hencode : Function.Injective encode := by
    intro a b hab
    have haover := a.property
    have hbover := b.property
    unfold startsOverlap at haover hbover
    have habval :=
      congrArg (fun z : Fin (2 * r - 1) => (z : ℕ)) hab
    apply Subtype.ext
    apply Fin.ext
    by_cases ha : (a.val : ℕ) ≤ (j : ℕ)
    · by_cases hb : (b.val : ℕ) ≤ (j : ℕ)
      · simp only [encode, dite_eq_left ha, dite_eq_left hb, Fin.val_mk] at habval
        omega
      · simp only [encode, dite_eq_left ha, dite_eq_right hb, Fin.val_mk] at habval
        omega
    · by_cases hb : (b.val : ℕ) ≤ (j : ℕ)
      · simp only [encode, dite_eq_right ha, dite_eq_left hb, Fin.val_mk] at habval
        omega
      · simp only [encode, dite_eq_right ha, dite_eq_right hb, Fin.val_mk] at habval
        omega
  have hcard := Fintype.card_le_of_injective encode hencode
  have hsource :
      Fintype.card {k : Fin (L + 1 - r) // startsOverlap j k} =
        ((Finset.univ : Finset (Fin (L + 1 - r))).filter
          (fun k => startsOverlap j k)).card := by
    apply Fintype.card_of_subtype
    intro k
    simp
  rw [hsource] at hcard
  simpa using hcard

private theorem varianceOverlapQuarterSum_le {L r : ℕ}
    (j : Fin (L + 1 - r)) :
    (∑ k : Fin (L + 1 - r),
      if startsOverlap j k then (1 : ℝ) / 4 else 0) ≤
      ((2 * r - 1 : ℕ) : ℝ) / 4 := by
  classical
  have hcard := varianceOverlapCount_le (r := r) j
  have hcast :
      ((((Finset.univ : Finset (Fin (L + 1 - r))).filter
        (fun k => startsOverlap j k)).card : ℕ) : ℝ) ≤
        ((2 * r - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  calc
    (∑ k : Fin (L + 1 - r),
        if startsOverlap j k then (1 : ℝ) / 4 else 0) =
      ∑ k ∈ ((Finset.univ : Finset (Fin (L + 1 - r))).filter
        (fun k => startsOverlap j k)), (1 : ℝ) / 4 := by
      rw [Finset.sum_filter]
    _ = ((((Finset.univ : Finset (Fin (L + 1 - r))).filter
        (fun k => startsOverlap j k)).card : ℕ) : ℝ) / 4 := by
      simp [div_eq_mul_inv]
    _ ≤ ((2 * r - 1 : ℕ) : ℝ) / 4 := by
      have hquarter : 0 ≤ (4 : ℝ)⁻¹ :=
        inv_nonneg.mpr (by linarith)
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hcast hquarter

/-- The variance of a length-`r` internal word frequency is bounded by the
number of overlapping starts divided by the ambient block length. This is the
variance estimate in the finite typical-block argument of Kamae (1973),
Theorem 3, p. 139. -/
theorem overlapIndicator_variance {b L r : ℕ}
    (P : LetterDistribution b) (hL : 0 < L)
    (hr : 1 ≤ r) (hrL : r ≤ L) (w : Fin r → Fin b) :
    finiteVariance (bernoulliWordLaw P L)
        (fun u => internalFrequency u w) ≤
      ((2 * r - 1 : ℕ) : ℝ) / (4 * (L : ℝ)) := by
  classical
  rw [varianceInternalFrequency_identity P hL hrL w]
  have hterm :
      (∑ j : Fin (L + 1 - r),
        ∑ k : Fin (L + 1 - r),
          finiteExpectation (bernoulliWordLaw P L)
            (fun u =>
              (occurrenceIndicator u j w - P.wordMass (List.ofFn w)) *
                (occurrenceIndicator u k w - P.wordMass (List.ofFn w)))) ≤
        ∑ j : Fin (L + 1 - r),
          ∑ k : Fin (L + 1 - r),
            if startsOverlap j k then (1 : ℝ) / 4 else 0 := by
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    exact varianceCenteredOccurrenceProduct_le P hrL w j k
  have hoverlap :
      (∑ j : Fin (L + 1 - r),
        ∑ k : Fin (L + 1 - r),
          if startsOverlap j k then (1 : ℝ) / 4 else 0) ≤
        ((L + 1 - r : ℕ) : ℝ) *
          (((2 * r - 1 : ℕ) : ℝ) / 4) := by
    calc
      (∑ j : Fin (L + 1 - r),
          ∑ k : Fin (L + 1 - r),
            if startsOverlap j k then (1 : ℝ) / 4 else 0) ≤
        ∑ _j : Fin (L + 1 - r),
          (((2 * r - 1 : ℕ) : ℝ) / 4) := by
        apply Finset.sum_le_sum
        intro j _
        exact varianceOverlapQuarterSum_le j
      _ = ((L + 1 - r : ℕ) : ℝ) *
          (((2 * r - 1 : ℕ) : ℝ) / 4) := by
        simp
  have hfactor :
      0 ≤ (((2 * r - 1 : ℕ) : ℝ) / 4) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hstarts : L + 1 - r ≤ L := by
    omega
  have hstartsCast :
      ((L + 1 - r : ℕ) : ℝ) ≤ (L : ℝ) :=
    Nat.cast_le.mpr hstarts
  have hnum :
      (∑ j : Fin (L + 1 - r),
        ∑ k : Fin (L + 1 - r),
          finiteExpectation (bernoulliWordLaw P L)
            (fun u =>
              (occurrenceIndicator u j w - P.wordMass (List.ofFn w)) *
                (occurrenceIndicator u k w - P.wordMass (List.ofFn w)))) ≤
        (L : ℝ) * (((2 * r - 1 : ℕ) : ℝ) / 4) := by
    exact hterm.trans <| hoverlap.trans <|
      mul_le_mul_of_nonneg_right hstartsCast hfactor
  have hdenom : 0 ≤ (((L : ℝ) ^ 2)⁻¹) :=
    inv_nonneg.mpr (sq_nonneg (L : ℝ))
  have hLne : (L : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr hL)
  calc
    (∑ j : Fin (L + 1 - r),
        ∑ k : Fin (L + 1 - r),
          finiteExpectation (bernoulliWordLaw P L)
            (fun u =>
              (occurrenceIndicator u j w - P.wordMass (List.ofFn w)) *
                (occurrenceIndicator u k w - P.wordMass (List.ofFn w)))) /
          (L : ℝ) ^ 2 ≤
      ((L : ℝ) * (((2 * r - 1 : ℕ) : ℝ) / 4)) /
        (L : ℝ) ^ 2 := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hnum hdenom
    _ = ((2 * r - 1 : ℕ) : ℝ) / (4 * (L : ℝ)) := by
      field_simp [hLne]

end Agafonov.Kamae1973
