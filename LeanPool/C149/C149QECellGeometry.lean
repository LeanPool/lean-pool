/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QESignCellLifting
public import LeanPool.C149.C149PolynomialSignTable

/-! Endpoint and interval geometry for the ordered cells in polynomial sign tables. -/

@[expose] public section

open Set Polynomial

namespace C149.QEIntervalGeometry

open C149.PolynomialSignTable

variable {k : ℕ} {r s : Fin k → ℝ} {p q : ℝ[X]}

theorem cell_first_iff (hr : StrictMono r) (hk : 0 < k) (t : ℝ) :
    Cell r ⟨0, by omega⟩ t ↔ t < r ⟨0, hk⟩ := by
  constructor
  · intro h
    exact h.2 ⟨0, hk⟩ (by simp)
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      change i.val < 0 at hi
      omega
    · intro i hi
      exact h.trans_le (hr.monotone (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _))

theorem cell_last_iff (hr : StrictMono r) (hk : 0 < k) (t : ℝ) :
    Cell r ⟨k, by omega⟩ t ↔ r ⟨k - 1, by omega⟩ < t := by
  constructor
  · intro h
    exact h.1 ⟨k - 1, by omega⟩ (by simp; omega)
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      exact (hr.monotone (show i ≤ (⟨k - 1, by omega⟩ : Fin k) by
        change i.val ≤ k - 1; omega)).trans_lt h
    · intro i hi
      change k ≤ i.val at hi
      omega

theorem cell_middle_iff (hr : StrictMono r) (j : Fin (k + 1))
    (hj0 : 0 < j.val) (hjk : j.val < k) (t : ℝ) :
    Cell r j t ↔ t ∈ Ioo (r ⟨j.val - 1, by omega⟩) (r ⟨j.val, hjk⟩) := by
  constructor
  · intro h
    exact ⟨h.1 ⟨j.val - 1, by omega⟩ (by change j.val - 1 < j.val; omega),
      h.2 ⟨j.val, hjk⟩ (by simp)⟩
  · rintro ⟨hl, hu⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      exact (hr.monotone (show i ≤ (⟨j.val - 1, by omega⟩ : Fin k) by
        change i.val ≤ j.val - 1; omega)).trans_lt hl
    · intro i hi
      exact hu.trans_le (hr.monotone (show (⟨j.val, hjk⟩ : Fin k) ≤ i from hi))

theorem cell_zero {r : Fin 0 → ℝ} (j : Fin 1) (t : ℝ) : Cell r j t := by
  constructor <;> intro i hi <;> exact Fin.elim0 i

theorem exists_cell_sign_iff_of_positive_derivatives
    (hr : StrictMono r) (hs : StrictMono s) (j : Fin (k + 1))
    (hp : ∀ t, Cell r j t → 0 < p.derivative.eval t)
    (hq : ∀ t, Cell s j t → 0 < q.derivative.eval t)
    (hpoints : ∀ i, SignType.sign (p.eval (r i)) = SignType.sign (q.eval (s i)))
    (sgn : SignType) :
    (∃ t, Cell r j t ∧ SignType.sign (p.eval t) = sgn) ↔
      ∃ u, Cell s j u ∧ SignType.sign (q.eval u) = sgn := by
  by_cases hk0 : k = 0
  · subst k
    have hpr := exists_sign_of_derivative_pos p (fun t => hp t (cell_zero j t)) sgn
    have hqr := exists_sign_of_derivative_pos q (fun t => hq t (cell_zero j t)) sgn
    exact ⟨fun _ => hqr.imp (fun t ht => ⟨cell_zero j t, ht⟩),
      fun _ => hpr.imp (fun t ht => ⟨cell_zero j t, ht⟩)⟩
  have hk : 0 < k := by omega
  by_cases hj0 : j.val = 0
  · have hj : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj0
    subst j
    have hp' : ∀ t ∈ Iio (r ⟨0, hk⟩), 0 < p.derivative.eval t :=
      fun t ht => hp t ((cell_first_iff hr hk t).2 ht)
    have hq' : ∀ t ∈ Iio (s ⟨0, hk⟩), 0 < q.derivative.eval t :=
      fun t ht => hq t ((cell_first_iff hs hk t).2 ht)
    simpa only [cell_first_iff hr hk, cell_first_iff hs hk, mem_Iio] using
      exists_Iio_sign_iff_of_matching_positive_data p q hp' hq' (hpoints ⟨0, hk⟩) sgn
  by_cases hjk : j.val = k
  · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
    subst j
    have hp' : ∀ t ∈ Ioi (r ⟨k - 1, by omega⟩), 0 < p.derivative.eval t :=
      fun t ht => hp t ((cell_last_iff hr hk t).2 ht)
    have hq' : ∀ t ∈ Ioi (s ⟨k - 1, by omega⟩), 0 < q.derivative.eval t :=
      fun t ht => hq t ((cell_last_iff hs hk t).2 ht)
    simpa only [cell_last_iff hr hk, cell_last_iff hs hk, mem_Ioi] using
      exists_Ioi_sign_iff_of_matching_positive_data p q hp' hq'
        (hpoints ⟨k - 1, by omega⟩) sgn
  have hj0' : 0 < j.val := by omega
  have hjk' : j.val < k := by omega
  have hp' : ∀ t ∈ Ioo (r ⟨j.val - 1, by omega⟩) (r ⟨j.val, hjk'⟩),
      0 < p.derivative.eval t := fun t ht => hp t ((cell_middle_iff hr j hj0' hjk' t).2 ht)
  have hq' : ∀ t ∈ Ioo (s ⟨j.val - 1, by omega⟩) (s ⟨j.val, hjk'⟩),
      0 < q.derivative.eval t := fun t ht => hq t ((cell_middle_iff hs j hj0' hjk' t).2 ht)
  have hrl : r ⟨j.val - 1, by omega⟩ < r ⟨j.val, hjk'⟩ := hr (by
    change j.val - 1 < j.val; omega)
  have hsl : s ⟨j.val - 1, by omega⟩ < s ⟨j.val, hjk'⟩ := hs (by
    change j.val - 1 < j.val; omega)
  simpa only [cell_middle_iff hr j hj0' hjk', cell_middle_iff hs j hj0' hjk'] using
    exists_Ioo_sign_iff_of_matching_positive_data p q hrl hsl hp' hq'
      (hpoints ⟨j.val - 1, by omega⟩) (hpoints ⟨j.val, hjk'⟩) sgn

theorem exists_cell_sign_iff_of_negative_derivatives
    (hr : StrictMono r) (hs : StrictMono s) (j : Fin (k + 1))
    (hp : ∀ t, Cell r j t → p.derivative.eval t < 0)
    (hq : ∀ t, Cell s j t → q.derivative.eval t < 0)
    (hpoints : ∀ i, SignType.sign (p.eval (r i)) = SignType.sign (q.eval (s i)))
    (sgn : SignType) :
    (∃ t, Cell r j t ∧ SignType.sign (p.eval t) = sgn) ↔
      ∃ u, Cell s j u ∧ SignType.sign (q.eval u) = sgn := by
  have hp' : ∀ t, Cell r j t → 0 < (-p).derivative.eval t := by
    intro t ht
    simpa using hp t ht
  have hq' : ∀ t, Cell s j t → 0 < (-q).derivative.eval t := by
    intro t ht
    simpa using hq t ht
  have hpoints' : ∀ i,
      SignType.sign ((-p).eval (r i)) = SignType.sign ((-q).eval (s i)) := by
    intro i
    simpa only [eval_neg, Left.sign_neg] using congrArg Neg.neg (hpoints i)
  have h := exists_cell_sign_iff_of_positive_derivatives hr hs j hp' hq' hpoints' (-sgn)
  simpa only [eval_neg, Left.sign_neg, neg_inj] using h

theorem exists_cell_sign_iff_of_matching_derivative_signs
    (hr : StrictMono r) (hs : StrictMono s) (j : Fin (k + 1))
    (hrootfree : ∀ t, Cell r j t → p.derivative.eval t ≠ 0)
    (hderiv : ∀ t u, Cell r j t → Cell s j u →
      SignType.sign (p.derivative.eval t) = SignType.sign (q.derivative.eval u))
    (hpoints : ∀ i, SignType.sign (p.eval (r i)) = SignType.sign (q.eval (s i)))
    (sgn : SignType) :
    (∃ t, Cell r j t ∧ SignType.sign (p.eval t) = sgn) ↔
      ∃ u, Cell s j u ∧ SignType.sign (q.eval u) = sgn := by
  obtain ⟨t, ht⟩ := cell_nonempty hr j
  obtain ⟨u, hu⟩ := cell_nonempty hs j
  rcases lt_or_gt_of_ne (hrootfree t ht) with hneg | hpos
  · have hq : ∀ u, Cell s j u → q.derivative.eval u < 0 := by
      intro u hu
      rw [← sign_eq_neg_one_iff, ← hderiv t u ht hu]
      exact sign_neg hneg
    have hp : ∀ t, Cell r j t → p.derivative.eval t < 0 := by
      intro t ht
      rw [← sign_eq_neg_one_iff, hderiv t u ht hu]
      exact sign_neg (hq u hu)
    exact exists_cell_sign_iff_of_negative_derivatives hr hs j hp hq hpoints sgn
  · have hq : ∀ u, Cell s j u → 0 < q.derivative.eval u := by
      intro u hu
      rw [← sign_eq_one_iff, ← hderiv t u ht hu]
      exact sign_pos hpos
    have hp : ∀ t, Cell r j t → 0 < p.derivative.eval t := by
      intro t ht
      rw [← sign_eq_one_iff, hderiv t u ht hu]
      exact sign_pos (hq u hu)
    exact exists_cell_sign_iff_of_positive_derivatives hr hs j hp hq hpoints sgn

theorem strictMonoOn_eval_cell_of_derivative_pos (j : Fin (k + 1))
    (hp : ∀ t, Cell r j t → 0 < p.derivative.eval t) :
    StrictMonoOn p.eval {t | Cell r j t} := by
  apply strictMonoOn_eval_of_derivative_pos p (cell_ordConnected r j).convex
  exact fun t ht => hp t (interior_subset (s := {t | Cell r j t}) ht)

theorem strictAntiOn_eval_cell_of_derivative_neg (j : Fin (k + 1))
    (hp : ∀ t, Cell r j t → p.derivative.eval t < 0) :
    StrictAntiOn p.eval {t | Cell r j t} := by
  apply strictAntiOn_eval_of_derivative_neg p (cell_ordConnected r j).convex
  exact fun t ht => hp t (interior_subset (s := {t | Cell r j t}) ht)

theorem cell_sign_eq_of_no_zero (j : Fin (k + 1))
    (hrealize : ∀ sgn : SignType,
      (∃ t, Cell r j t ∧ SignType.sign (p.eval t) = sgn) ↔
        ∃ u, Cell s j u ∧ SignType.sign (q.eval u) = sgn)
    (hnz : ∀ t, Cell r j t → p.eval t ≠ 0)
    {t u : ℝ} (ht : Cell r j t) (hu : Cell s j u) :
    SignType.sign (p.eval t) = SignType.sign (q.eval u) := by
  have hqnz : ∀ u, Cell s j u → q.eval u ≠ 0 := by
    intro u hu hqu
    obtain ⟨v, hv, hpv⟩ := (hrealize 0).2 ⟨u, hu, by simp [hqu]⟩
    exact hnz v hv (sign_eq_zero_iff.mp hpv)
  obtain ⟨v, hv, hpv⟩ := (hrealize (SignType.sign (p.eval t))).1 ⟨t, ht, rfl⟩
  exact hpv.symm.trans (sign_eq_of_rootFree (cell_ordConnected s j).isPreconnected
    q.continuous.continuousOn hqnz hv hu)

end C149.QEIntervalGeometry
