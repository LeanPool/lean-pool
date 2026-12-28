/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedMeanField.Energy

/-!
# Rate regimes: contraction, reflection, expansion

Candidate only. Claims only what is proved below.

The rate `t` has exact regimes from the deviation scale `1 - t`.
For a nonuniform initial profile the second moment strictly decreases
at each update for `0 < t < 2` until the profile is uniform. At `t = 1`
the profile reaches the uniform mean in one step. At `t = 2` the
profile reflects through its mean and repeats after two steps, with
invariant second moment and coupling. At `t = 0` every profile is fixed.
Outside `[0, 2]` a nonuniform initial profile has geometrically growing
second moment, bounded below by its positive initial moment. At any
nonzero rate the fixed points are exactly the uniform profiles.
For `0 < t ≤ 1` an exact Bernoulli bound gives a finite iterate whose
second moment is below any positive rational tolerance.
-/

namespace LeanPool.PreparedMeanField

public section

open LeanPool.PreparedStability

theorem one_lt_inv_of_pos_lt_one {r : Rat} (h0 : 0 < r)
    (h1 : r < 1) : 1 < 1 / r := by
  by_cases h : 1 < 1 / r
  · exact h
  · have hmul := Rat.mul_le_mul_of_nonneg_right
      (by grind : 1 / r ≤ 1) (by grind : (0 : Rat) ≤ r)
    have heq : 1 / r * r = 1 := by grind
    grind

theorem exists_nat_gt' (a : Rat) : ∃ n : Nat, a < (n : Rat) := by
  refine ⟨a.ceil.natAbs + 1, ?_⟩
  have h1 : a ≤ (a.ceil : Rat) := Rat.le_ceil
  have h2 : a.ceil ≤ (a.ceil.natAbs : Int) := Int.le_natAbs
  have h3 : (a.ceil : Rat) ≤ (a.ceil.natAbs : Rat) := by
    exact_mod_cast h2
  have h4 : ((a.ceil.natAbs + 1 : Nat) : Rat)
      = (a.ceil.natAbs : Rat) + 1 := by grind
  grind

/-- Bernoulli bound for the geometric power. -/
theorem geomPow_bernoulli {r : Rat} (hr : 1 ≤ r) :
    ∀ n : Nat, 1 + (n : Rat) * (r - 1) ≤ geomPow r n
  | 0 => by
      rw [geomPow_zero]
      show 1 + ((0 : Nat) : Rat) * (r - 1) ≤ 1
      grind
  | n + 1 => by
      have ih := geomPow_bernoulli hr n
      rw [geomPow_succ]
      have hmul := Rat.mul_le_mul_of_nonneg_left ih
        (by grind : (0 : Rat) ≤ r)
      have hnn : 0 ≤ (n : Rat) * ((r - 1) * (r - 1)) := by
        apply Rat.mul_nonneg _ (sq_nonneg' _)
        grind
      have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
        grind
      rw [hc]
      grind

theorem geomPow_mul_inv {r : Rat} (hr : r ≠ 0) :
    ∀ n : Nat, geomPow r n * geomPow (1 / r) n = 1
  | 0 => by rw [geomPow_zero, geomPow_zero]; grind
  | n + 1 => by
      have ih := geomPow_mul_inv hr n
      rw [geomPow_succ, geomPow_succ]
      grind

theorem map_eq_self_apply {f : Rat → Rat} :
    ∀ {xs : List Rat}, xs.map f = xs → ∀ x ∈ xs, f x = x
  | [], _, x, hx => by cases hx
  | a :: xs, h, x, hx => by
      simp only [List.map_cons] at h
      have hhead : f a = a := by
        have := congrArg List.head? h
        simp at this
        exact this
      have htail : xs.map f = xs := by
        have := congrArg List.tail h
        simp at this
        exact this
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hhead
      · exact map_eq_self_apply htail x hx'

/-- Second moment of the iterate, exact scale form. -/
theorem moment_two_iter (t : Rat) (xs : List Rat) (n : Nat) :
    mfMoment 2 (mfMean xs) (mfIter t n xs)
      = geomPow (1 - t) n * geomPow (1 - t) n
        * mfMoment 2 (mfMean xs) xs := by
  have h := (moment_scaling t xs n 2).1
  grind

/-- Main 13: fixed points. A profile is fixed by the
step exactly when the rate is zero or the profile is
uniform at its mean. No nonuniform prepared profile is
stationary under the declared dynamics at nonzero rate. -/
theorem fixed_point_iff (t : Rat) (xs : List Rat) :
    mfStep t xs = xs
      ↔ t = 0 ∨ ∀ x ∈ xs, x = mfMean xs := by
  constructor
  · intro h
    by_cases ht : t = 0
    · exact Or.inl ht
    · right
      intro x hx
      have hfx : x + t * (mfMean xs - x) = x := by
        have := map_eq_self_apply (f :=
          fun x => x + t * (mfMean xs - x)) h x hx
        exact this
      by_cases hm : x = mfMean xs
      · exact hm
      · have hne : mfMean xs - x ≠ 0 := by grind
        have : t * (mfMean xs - x) ≠ 0 := by
          intro hzero
          by_cases hpos : 0 < t * (mfMean xs - x)
          · grind
          · by_cases hneg : t * (mfMean xs - x) < 0
            · grind
            · grind
        grind
  · intro h
    rcases h with rfl | huniform
    · exact (iterate_closed_form 0 xs 0).2.2
    · rw [mfStep_eq_map_deviation]
      have hmap : xs.map
            (fun x => mfMean xs + (1 - t) * (x - mfMean xs))
          = xs.map (fun x => x) := by
        apply List.map_congr_left
        intro x hx
        have := huniform x hx
        grind
      rw [hmap]
      exact List.map_id xs

/-- Main 14: For `0 < t ≤ 1`, the second moment falls below every positive
rational tolerance after finitely many steps, with the exact scale formula retained. -/
theorem contraction_tolerance {t : Rat} (h0 : 0 < t)
    (h1 : t ≤ 1) (xs : List Rat) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat,
      mfMoment 2 (mfMean xs) (mfIter t n xs) < eps
        ∧ mfMoment 2 (mfMean xs) (mfIter t n xs)
          = geomPow (1 - t) n * geomPow (1 - t) n
            * mfMoment 2 (mfMean xs) xs := by
  by_cases hm2 : mfMoment 2 (mfMean xs) xs = 0
  · refine ⟨0, ?_, moment_two_iter t xs 0⟩
    rw [moment_two_iter, hm2]
    grind
  · by_cases ht1 : t = 1
    · refine ⟨1, ?_, moment_two_iter t xs 1⟩
      rw [moment_two_iter, ht1]
      simp [geomPow]
      grind
    · have hr0 : (0 : Rat) < 1 - t := by grind
      have hm2pos : 0 < mfMoment 2 (mfMean xs) xs := by
        have := mfMoment_two_nonneg (mfMean xs) xs
        grind
      obtain ⟨c, hc⟩ : ∃ c : Rat, c = 1 / (1 - t) - 1 :=
        ⟨1 / (1 - t) - 1, rfl⟩
      have hcpos : 0 < c := by
        rw [hc]
        have hinv : 1 < 1 / (1 - t) :=
          one_lt_inv_of_pos_lt_one hr0 (by grind)
        grind
      obtain ⟨n, hn⟩ := exists_nat_gt'
        (mfMoment 2 (mfMean xs) xs / (eps * c))
      refine ⟨n, ?_, moment_two_iter t xs n⟩
      rw [moment_two_iter]
      have hbern : 1 + (n : Rat) * c
          ≤ geomPow (1 / (1 - t)) n := by
        have h := geomPow_bernoulli
          (r := 1 / (1 - t)) (by
            have hinv : 1 < 1 / (1 - t) :=
              one_lt_inv_of_pos_lt_one hr0 (by grind)
            grind) n
        rw [← hc] at h
        exact h
      have hinv := geomPow_mul_inv (r := 1 - t)
        (by grind) n
      have hg0 : 0 ≤ geomPow (1 - t) n :=
        geomPow_nonneg (by grind) n
      have hG1 : (1 : Rat) ≤ geomPow (1 / (1 - t)) n := by
        have hnn : 0 ≤ (n : Rat) * c :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
      have hkey : (geomPow (1 - t) n * geomPow (1 - t) n
            * mfMoment 2 (mfMean xs) xs)
          * (1 + (n : Rat) * c)
        ≤ mfMoment 2 (mfMean xs) xs := by
        have hsq : (1 + (n : Rat) * c)
            ≤ geomPow (1 / (1 - t)) n
              * geomPow (1 / (1 - t)) n := by
          have hG0 : (0 : Rat) ≤ geomPow (1 / (1 - t)) n := by
            grind
          have hmul := Rat.mul_le_mul_of_nonneg_left hG1 hG0
          grind
        have hnn : 0 ≤ geomPow (1 - t) n * geomPow (1 - t) n
            * mfMoment 2 (mfMean xs) xs := by
          apply Rat.mul_nonneg _ (by grind)
          exact sq_nonneg' _
        have hmul := Rat.mul_le_mul_of_nonneg_left hsq hnn
        have heq : (geomPow (1 - t) n * geomPow (1 - t) n
              * mfMoment 2 (mfMean xs) xs)
            * (geomPow (1 / (1 - t)) n
              * geomPow (1 / (1 - t)) n)
          = mfMoment 2 (mfMean xs) xs := by
          have hring : (geomPow (1 - t) n * geomPow (1 - t) n
                * mfMoment 2 (mfMean xs) xs)
              * (geomPow (1 / (1 - t)) n
                * geomPow (1 / (1 - t)) n)
            = (geomPow (1 - t) n * geomPow (1 / (1 - t)) n)
              * (geomPow (1 - t) n * geomPow (1 / (1 - t)) n)
              * mfMoment 2 (mfMean xs) xs := by
            grind
          rw [hring, hinv]
          grind
        grind
      have hbig : mfMoment 2 (mfMean xs) xs
          < eps * (1 + (n : Rat) * c) := by
        have hmul := Rat.mul_lt_mul_of_pos_right hn
          (show (0 : Rat) < eps * c by
            exact Rat.mul_pos heps hcpos)
        have hne : eps * c ≠ 0 := by
          have hpos := Rat.mul_pos heps hcpos
          grind
        have hdiv : mfMoment 2 (mfMean xs) xs / (eps * c)
            * (eps * c) = mfMoment 2 (mfMean xs) xs := by
          grind
        grind
      by_cases hcontra : eps
          ≤ geomPow (1 - t) n * geomPow (1 - t) n
            * mfMoment 2 (mfMean xs) xs
      · have hnnc : 0 ≤ (n : Rat) * c :=
          Rat.mul_nonneg (by grind) (by grind)
        have hmul := Rat.mul_le_mul_of_nonneg_right hcontra
          (by grind : (0 : Rat) ≤ 1 + (n : Rat) * c)
        grind
      · grind

/-- Main 15: finite arrival at unit rate. One step lands
exactly on the uniform mean profile: local energy is the
uniform energy, coupling and second moment vanish, and
every later iterate stays there. -/
theorem finite_arrival_t_one (S0 kappa : Rat) (xs : List Rat)
    (n : Nat) (hn : 1 ≤ n) :
    mfIter 1 n xs = xs.map (fun _ => mfMean xs)
      ∧ stabLocal S0 (mfIter 1 n xs)
        = (xs.length : Rat) * compF S0 (mfMean xs)
      ∧ stabCoupling kappa (mfIter 1 n xs) = 0
      ∧ mfMoment 2 (mfMean xs) (mfIter 1 n xs) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hprofile : mfIter 1 (k + 1) xs
      = xs.map (fun _ => mfMean xs) := by
    rw [mfIter_closed_form]
    have hg : geomPow (1 - 1 : Rat) (k + 1) = 0 := by
      rw [geomPow_succ]
      grind
    rw [hg]
    apply List.map_congr_left
    intro x _
    grind
  refine ⟨hprofile, ?_, ?_, ?_⟩
  · have h := (energy_moment_law S0 1 xs (k + 1)).1
    have hg : geomPow (1 - 1 : Rat) (k + 1) = 0 := by
      rw [geomPow_succ]
      grind
    rw [hg] at h
    grind
  · have h := (coupling_scaling kappa 1 xs (k + 1)).1
    have hg : geomPow (1 - 1 : Rat) (k + 1) = 0 := by
      rw [geomPow_succ]
      grind
    rw [hg] at h
    grind
  · rw [moment_two_iter]
    have hg : geomPow (1 - 1 : Rat) (k + 1) = 0 := by
      rw [geomPow_succ]
      grind
    rw [hg]
    grind

theorem geomPow_neg_one_period :
    ∀ n : Nat, geomPow (-1 : Rat) (n + 2) = geomPow (-1) n
  | 0 => by
      show geomPow (-1 : Rat) 2 = geomPow (-1) 0
      have hstep : geomPow (-1 : Rat) 2
          = -1 * geomPow (-1) 1 :=
        geomPow_succ (-1) 1
      have hstep1 : geomPow (-1 : Rat) 1
          = -1 * geomPow (-1) 0 :=
        geomPow_succ (-1) 0
      rw [hstep, hstep1, geomPow_zero]
      grind
  | n + 1 => by
      have ih := geomPow_neg_one_period n
      show geomPow (-1 : Rat) (n + 1 + 2)
          = geomPow (-1) (n + 1)
      have e1 : n + 1 + 2 = (n + 2) + 1 := by omega
      rw [e1]
      have hstep : geomPow (-1 : Rat) ((n + 2) + 1)
          = -1 * geomPow (-1) (n + 2) :=
        geomPow_succ (-1) (n + 2)
      rw [hstep, ih, geomPow_succ]

/-- Main 16: reflection at rate two. The profile
reflects through its mean, period two, with second
moment and coupling invariant. Energy is not claimed
invariant: odd moments change sign. -/
theorem reflection_t_two (kappa : Rat) (xs : List Rat)
    (n : Nat) :
    mfIter 2 (n + 2) xs = mfIter 2 n xs
      ∧ mfMoment 2 (mfMean xs) (mfIter 2 n xs)
        = mfMoment 2 (mfMean xs) xs
      ∧ stabCoupling kappa (mfIter 2 n xs)
        = stabCoupling kappa xs
      ∧ mfStep 2 xs = xs.map (fun x => 2 * mfMean xs - x) := by
  have hsq : geomPow (1 - 2 : Rat) n
      * geomPow (1 - 2 : Rat) n = 1 := by
    have h1 : geomPow (1 - 2 : Rat) n = geomPow (-1) n := by
      grind
    rw [h1]
    induction n with
    | zero => rw [geomPow_zero]; grind
    | succ n ih =>
        have hstep : geomPow (-1 : Rat) (n + 1)
            = -1 * geomPow (-1) n :=
          geomPow_succ (-1) n
        rw [hstep]
        grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mfIter_closed_form, mfIter_closed_form]
    have h1 : geomPow (1 - 2 : Rat) (n + 2)
        = geomPow (1 - 2 : Rat) n := by
      have e1 : geomPow (1 - 2 : Rat) (n + 2)
          = geomPow (-1) (n + 2) := by grind
      have e2 : geomPow (1 - 2 : Rat) n
          = geomPow (-1) n := by grind
      rw [e1, e2, geomPow_neg_one_period]
    rw [h1]
  · rw [moment_two_iter, hsq]; grind
  · have h := (coupling_scaling kappa 2 xs n).1
    rw [hsq] at h
    grind
  · rw [mfStep_eq_map_deviation]
    apply List.map_congr_left
    intro x _
    grind

/-- Main 17: Outside the closed rate interval, the second moment of a
nonuniform profile grows strictly at each step and stays at least its
positive initial value. -/
theorem expansion_obstruction {t : Rat}
    (ht : t < 0 ∨ 2 < t) (xs : List Rat)
    (hm2 : 0 < mfMoment 2 (mfMean xs) xs) (n : Nat) :
    mfMoment 2 (mfMean xs) xs
        ≤ mfMoment 2 (mfMean xs) (mfIter t n xs)
      ∧ mfMoment 2 (mfMean xs) (mfIter t n xs)
        < mfMoment 2 (mfMean xs) (mfIter t (n + 1) xs)
      ∧ 0 < mfMoment 2 (mfMean xs) (mfIter t n xs) := by
  have hscale : 1 < (1 - t) * (1 - t) := by
    rcases ht with h | h
    · have h1 : (1 : Rat) < 1 - t := by grind
      have hmul := Rat.mul_lt_mul_of_pos_right h1
        (show (0 : Rat) < 1 - t by grind)
      grind
    · have h1 : (1 : Rat) < t - 1 := by grind
      have hmul := Rat.mul_lt_mul_of_pos_right h1
        (show (0 : Rat) < t - 1 by grind)
      grind
  have hpow : (1 : Rat)
      ≤ geomPow (1 - t) n * geomPow (1 - t) n := by
    induction n with
    | zero => rw [geomPow_zero]; grind
    | succ n ih =>
        have hstep : geomPow (1 - t) (n + 1)
            = (1 - t) * geomPow (1 - t) n :=
          geomPow_succ (1 - t) n
        rw [hstep]
        have hnn : (0 : Rat)
            ≤ geomPow (1 - t) n * geomPow (1 - t) n :=
          sq_nonneg' _
        have hmul := Rat.mul_le_mul_of_nonneg_right
          (by grind : (1 : Rat) ≤ (1 - t) * (1 - t)) hnn
        grind
  have hstep : mfMoment 2 (mfMean xs) (mfIter t (n + 1) xs)
      = (1 - t) * (1 - t)
        * mfMoment 2 (mfMean xs) (mfIter t n xs) := by
    rw [moment_two_iter, moment_two_iter, geomPow_succ]
    grind
  have hpos : 0 < mfMoment 2 (mfMean xs) (mfIter t n xs) := by
    rw [moment_two_iter]
    have hmul := Rat.mul_le_mul_of_nonneg_right hpow
      (by grind : (0 : Rat) ≤ mfMoment 2 (mfMean xs) xs)
    grind
  refine ⟨?_, ?_, hpos⟩
  · rw [moment_two_iter]
    have hmul := Rat.mul_le_mul_of_nonneg_right hpow
      (by grind : (0 : Rat) ≤ mfMoment 2 (mfMean xs) xs)
    grind
  · rw [hstep]
    have hmul := Rat.mul_lt_mul_of_pos_right hscale hpos
    grind

/-- Main 18: admissible rate regimes, exact trichotomy
of the squared deviation scale, with the one-step second
moment verdict in each regime. -/
theorem admissible_regimes (t : Rat) (xs : List Rat)
    (hm2 : 0 < mfMoment 2 (mfMean xs) xs) :
    ((1 - t) * (1 - t) < 1 ↔ 0 < t ∧ t < 2)
      ∧ ((1 - t) * (1 - t) = 1 ↔ t = 0 ∨ t = 2)
      ∧ (1 < (1 - t) * (1 - t) ↔ t < 0 ∨ 2 < t)
      ∧ (0 < t → t < 2 →
          mfMoment 2 (mfMean xs) (mfStep t xs)
            < mfMoment 2 (mfMean xs) xs)
      ∧ (t = 0 ∨ t = 2 →
          mfMoment 2 (mfMean xs) (mfStep t xs)
            = mfMoment 2 (mfMean xs) xs)
      ∧ (t < 0 ∨ 2 < t →
          mfMoment 2 (mfMean xs) xs
            < mfMoment 2 (mfMean xs) (mfStep t xs)) := by
  have hstep : mfMoment 2 (mfMean xs) (mfStep t xs)
      = (1 - t) * (1 - t) * mfMoment 2 (mfMean xs) xs := by
    have h := moment_two_iter t xs 1
    rw [mfIter_succ, mfIter_zero] at h
    have hg : geomPow (1 - t) 1 = 1 - t := geomPow_one _
    rw [hg] at h
    exact h
  have hfact : (1 - t) * (1 - t) - 1 = t * (t - 2) := by
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases h0 : 0 < t
      · refine ⟨h0, ?_⟩
        by_cases h2 : t < 2
        · exact h2
        · have hnn : 0 ≤ t * (t - 2) :=
            Rat.mul_nonneg (by grind) (by grind)
          grind
      · have hnn : 0 ≤ t * (t - 2) := by
          have h1 : 0 ≤ -t := by grind
          have h2 : 0 ≤ 2 - t := by grind
          have := Rat.mul_nonneg h1 h2
          grind
        grind
    · intro h
      have hneg : t * (t - 2) < 0 := by
        have h1 : 0 < t * (2 - t) :=
          Rat.mul_pos h.1 (by grind)
        grind
      grind
  · constructor
    · intro h
      by_cases h0 : t = 0
      · exact Or.inl h0
      · right
        by_cases h2 : t = 2
        · exact h2
        · have hne : t * (t - 2) ≠ 0 := by
            intro hzero
            by_cases hpos : 0 < t * (t - 2)
            · grind
            · by_cases hneg : t * (t - 2) < 0
              · grind
              · grind
          grind
    · intro h
      rcases h with rfl | rfl <;> grind
  · constructor
    · intro h
      by_cases h0 : t < 0
      · exact Or.inl h0
      · right
        by_cases h2 : 2 < t
        · exact h2
        · have hnn : t * (t - 2) ≤ 0 := by
            have h1 : 0 ≤ t * (2 - t) :=
              Rat.mul_nonneg (by grind) (by grind)
            grind
          grind
    · intro h
      rcases h with h | h
      · have hpos : 0 < t * (t - 2) := by
          have h1 : 0 < (-t) * (2 - t) :=
            Rat.mul_pos (by grind) (by grind)
          grind
        grind
      · have hpos : 0 < t * (t - 2) :=
          Rat.mul_pos (by grind) (by grind)
        grind
  · intro h0 h2
    rw [hstep]
    have hscale : (1 - t) * (1 - t) < 1 := by
      have hneg : t * (t - 2) < 0 := by
        have h1 : 0 < t * (2 - t) :=
          Rat.mul_pos h0 (by grind)
        grind
      grind
    have hmul := Rat.mul_lt_mul_of_pos_right hscale hm2
    grind
  · intro h
    rw [hstep]
    rcases h with rfl | rfl <;> grind
  · intro h
    rw [hstep]
    have hscale : 1 < (1 - t) * (1 - t) := by
      rcases h with h | h
      · have hpos : 0 < t * (t - 2) := by
          have h1 : 0 < (-t) * (2 - t) :=
            Rat.mul_pos (by grind) (by grind)
          grind
        grind
      · have hpos : 0 < t * (t - 2) :=
          Rat.mul_pos (by grind) (by grind)
        grind
    have hmul := Rat.mul_lt_mul_of_pos_right hscale hm2
    grind

end
end LeanPool.PreparedMeanField
