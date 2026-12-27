/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LightBounceMassFeedback.Evolution

/-! # Consensus attainment and driven attainment

Candidate model only. Claims only what Lean proves.
At positive gains with `a + b < 2` the disagreement
factor has absolute value below one, both estimates
attain consensus within every declared tolerance, and
exact finite-step arrival happens only from agreement
or at the critical gain sum. A common declared drive
added to both channels shifts consensus by exactly
the drive, leaves disagreement evolution unchanged,
and a unique drive attains any declared consensus
target in one step. No added numbers: tolerances,
targets, and drives are declared inputs.
-/

namespace LeanPool.LightBounceMassFeedback

public section

theorem absR_powR (r : Rat) (t : Nat) :
    absR (powR r t) = powR (absR r) t := by
  induction t with
  | zero => grind [powR, absR]
  | succ k ih =>
    rw [powR_succ, powR_succ, absR_mul, ih]

theorem factor_abs_lt_one {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hstab : a + b < 2) :
    absR (factor a b) < 1 := by
  unfold factor
  by_cases h : 0 ≤ 1 - a - b
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem coeff_abs_le_one {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) :
    absR (b / (a + b)) ≤ 1
    ∧ absR (a / (a + b)) ≤ 1 := by
  have h1 : 0 ≤ b / (a + b) :=
    div_nonneg_of_nonneg_of_pos (by grind) (by grind)
  have h2 : b / (a + b) ≤ 1 :=
    div_le_one_of_le_of_pos (by grind) (by grind)
  have h3 : 0 ≤ a / (a + b) :=
    div_nonneg_of_nonneg_of_pos (by grind) (by grind)
  have h4 : a / (a + b) ≤ 1 :=
    div_le_one_of_le_of_pos (by grind) (by grind)
  rw [absR_of_nonneg h1, absR_of_nonneg h3]
  exact ⟨h2, h4⟩

theorem fst_abs_error {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (t : Nat) :
    absR ((evolve a b p q t).1 - consensus a b p q)
      ≤ powR (absR (factor a b)) t * absR (p - q) := by
  have hab : a + b ≠ 0 := by grind
  rw [evolve_fst_sub_consensus hab t, absR_mul,
    absR_mul, absR_powR]
  have hc := (coeff_abs_le_one ha hb).1
  have hnn : 0 ≤ powR (absR (factor a b)) t
      * absR (p - q) :=
    Rat.mul_nonneg (powR_nonneg (absR_nonneg _) t)
      (absR_nonneg _)
  have h := Rat.mul_le_mul_of_nonneg_right hc hnn
  grind

theorem absR_neg (x : Rat) : absR (-x) = absR x := by
  by_cases h : 0 ≤ x
  · rw [absR_of_nonpos (by grind), absR_of_nonneg h]
    grind
  · rw [absR_of_nonneg (by grind),
      absR_of_nonpos (by grind)]

theorem snd_abs_error {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (t : Nat) :
    absR ((evolve a b p q t).2 - consensus a b p q)
      ≤ powR (absR (factor a b)) t * absR (p - q) := by
  have hab : a + b ≠ 0 := by grind
  have e : (evolve a b p q t).2 - consensus a b p q
      = - (a / (a + b)
        * (powR (factor a b) t * (p - q))) :=
    evolve_snd_sub_consensus hab t
  rw [e]
  have habs : absR (- (a / (a + b)
        * (powR (factor a b) t * (p - q))))
      = absR (a / (a + b))
        * (powR (absR (factor a b)) t
          * absR (p - q)) := by
    rw [absR_neg]
    rw [absR_mul, absR_mul, absR_powR]
  rw [habs]
  have hc := (coeff_abs_le_one ha hb).2
  have hnn : 0 ≤ powR (absR (factor a b)) t
      * absR (p - q) :=
    Rat.mul_nonneg (powR_nonneg (absR_nonneg _) t)
      (absR_nonneg _)
  have h := Rat.mul_le_mul_of_nonneg_right hc hnn
  grind

theorem consensus_tolerance {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (hstab : a + b < 2)
    {eps : Rat} (heps : 0 < eps) :
    ∃ t : Nat,
      absR ((evolve a b p q t).1
        - consensus a b p q) < eps
      ∧ absR ((evolve a b p q t).2
        - consensus a b p q) < eps := by
  have hr := factor_abs_lt_one ha hb hstab
  have hD : (0 : Rat) < absR (p - q) + 1 := by
    have := absR_nonneg (p - q); grind
  obtain ⟨t, ht⟩ := powR_tendsto_zero
    (absR_nonneg _) hr
    (div_pos_of_pos_of_pos heps hD)
  refine ⟨t, ?_, ?_⟩
  · have hle := fst_abs_error (p := p) (q := q) ha hb t
    have hpow : 0 ≤ powR (absR (factor a b)) t :=
      powR_nonneg (absR_nonneg _) t
    have hmul : powR (absR (factor a b)) t
          * absR (p - q)
        ≤ powR (absR (factor a b)) t
          * (absR (p - q) + 1) := by
      have h := Rat.mul_le_mul_of_nonneg_left
        (show absR (p - q) ≤ absR (p - q) + 1 by grind)
        hpow
      grind
    have hlt : powR (absR (factor a b)) t
          * (absR (p - q) + 1) < eps := by
      have h := (Rat.mul_lt_mul_right hD).mpr ht
      have e : eps / (absR (p - q) + 1)
          * (absR (p - q) + 1) = eps := by grind
      grind
    grind
  · have hle := snd_abs_error (p := p) (q := q) ha hb t
    have hpow : 0 ≤ powR (absR (factor a b)) t :=
      powR_nonneg (absR_nonneg _) t
    have hmul : powR (absR (factor a b)) t
          * absR (p - q)
        ≤ powR (absR (factor a b)) t
          * (absR (p - q) + 1) := by
      have h := Rat.mul_le_mul_of_nonneg_left
        (show absR (p - q) ≤ absR (p - q) + 1 by grind)
        hpow
      grind
    have hlt : powR (absR (factor a b)) t
          * (absR (p - q) + 1) < eps := by
      have h := (Rat.mul_lt_mul_right hD).mpr ht
      have e : eps / (absR (p - q) + 1)
          * (absR (p - q) + 1) = eps := by grind
      grind
    grind

theorem finite_arrival_iff {a b p q : Rat}
    (ha : 0 < a) (hb : 0 < b) (t : Nat) :
    ((evolve a b p q t).1 = consensus a b p q
      ∧ (evolve a b p q t).2 = consensus a b p q)
    ↔ (p = q ∨ (factor a b = 0 ∧ 0 < t)) := by
  have hab : a + b ≠ 0 := by grind
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    have hdiff : powR (factor a b) t * (p - q) = 0 := by
      have hd := evolve_diff a b p q t
      rw [h1, h2] at hd
      grind
    cases Rat.mul_eq_zero.mp hdiff with
    | inl hp =>
      by_cases ht : t = 0
      · rw [ht] at hp; grind [powR]
      · exact Or.inr
          ⟨(powR_eq_zero_iff (by omega)).mp hp,
            by omega⟩
    | inr hp => exact Or.inl (by grind)
  · intro h
    cases h with
    | inl hpq =>
      rw [hpq]
      rw [evolve_of_agree]
      simp only []
      exact ⟨(consensus_of_agree hab).symm,
        (consensus_of_agree hab).symm⟩
    | inr hcrit =>
      obtain ⟨hf, ht⟩ := hcrit
      have hpow : powR (factor a b) t = 0 := by
        rw [hf]
        cases t with
        | zero => omega
        | succ k => grind [powR]
      rw [evolve_fst_closed hab t,
        evolve_snd_closed hab t, hpow]
      constructor <;> grind

/-! ## Driven feedback -/

/-- Mass estimate after one driven feedback step,
common declared drive `d` added to both channels. -/
@[expose] def stepPd (d b p q : Rat) : Rat :=
  stepP b p q + d

/-- Optical estimate after one driven feedback step. -/
@[expose] def stepQd (d a p q : Rat) : Rat :=
  stepQ a p q + d

theorem driven_diff (d a b p q : Rat) :
    stepPd d b p q - stepQd d a p q
      = factor a b * (p - q) := by
  unfold stepPd stepQd
  rw [show stepP b p q + d - (stepQ a p q + d)
      = stepP b p q - stepQ a p q by grind]
  exact step_diff a b p q

theorem driven_consensus {a b p q : Rat}
    (hab : a + b ≠ 0) (d : Rat) :
    consensus a b (stepPd d b p q) (stepQd d a p q)
      = consensus a b p q + d := by
  unfold consensus stepPd stepQd stepP stepQ
  grind

theorem driven_unique {a b p q target : Rat}
    (hab : a + b ≠ 0) :
    ∃ d : Rat,
      consensus a b (stepPd d b p q)
          (stepQd d a p q) = target
      ∧ ∀ d' : Rat,
          consensus a b (stepPd d' b p q)
              (stepQd d' a p q) = target
          → d' = d := by
  refine ⟨target - consensus a b p q, ?_, ?_⟩
  · rw [driven_consensus hab]; grind
  · intro d' hd'
    rw [driven_consensus hab] at hd'
    grind

theorem driven_agree_attains (a b x target : Rat) :
    stepPd (target - x) b x x = target
    ∧ stepQd (target - x) a x x = target := by
  unfold stepPd stepQd
  rw [stepP_of_agree, stepQ_of_agree]
  constructor <;> grind

/-! ## Main: consensus attainment -/

theorem consensus_attainment
    {a b p q : Rat} (ha : 0 < a) (hb : 0 < b)
    (hstab : a + b < 2) :
    (∀ eps : Rat, 0 < eps → ∃ t : Nat,
      absR ((evolve a b p q t).1
        - consensus a b p q) < eps
      ∧ absR ((evolve a b p q t).2
        - consensus a b p q) < eps)
    ∧ (∀ t : Nat,
      ((evolve a b p q t).1 = consensus a b p q
        ∧ (evolve a b p q t).2 = consensus a b p q)
      ↔ (p = q ∨ (factor a b = 0 ∧ 0 < t)))
    ∧ absR (factor a b) < 1
    ∧ (p ≤ consensus a b p q ∨ q ≤ consensus a b p q) := by
  refine ⟨?_, ?_, factor_abs_lt_one ha hb hstab, ?_⟩
  · intro eps heps
    exact consensus_tolerance ha hb hstab heps
  · intro t
    exact finite_arrival_iff ha hb t
  cases (Rat.le_total (a := p) (b := q)) with
  | inl hle =>
    exact Or.inl (consensus_between ha hb hle).1
  | inr hle =>
    have h := consensus_between hb ha hle
    unfold consensus at h ⊢
    refine Or.inr ?_
    have e : (b * q + a * p) / (b + a)
        = (a * p + b * q) / (a + b) := by grind
    grind

/-! ## Main: driven attainment -/

theorem driven_attainment
    {a b p q target : Rat} (hab : a + b ≠ 0) :
    (∀ d : Rat,
      consensus a b (stepPd d b p q)
          (stepQd d a p q)
        = consensus a b p q + d
      ∧ stepPd d b p q - stepQd d a p q
        = factor a b * (p - q))
    ∧ (∃ d : Rat,
        consensus a b (stepPd d b p q)
            (stepQd d a p q) = target
        ∧ ∀ d' : Rat,
            consensus a b (stepPd d' b p q)
                (stepQd d' a p q) = target
            → d' = d)
    ∧ stepPd (target - p) b p p = target
    ∧ stepQd (target - p) a p p = target := by
  exact ⟨fun d => ⟨driven_consensus hab d,
      driven_diff d a b p q⟩,
    driven_unique hab,
    (driven_agree_attains a b p target).1,
    (driven_agree_attains a b p target).2⟩

end

end LeanPool.LightBounceMassFeedback
