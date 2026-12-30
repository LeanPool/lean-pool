/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Recovering a period and its first occurrence

Recover a hidden positive divisor of a factorial via a Boolean divisibility test. The scan
works without factoring the factorial, primality tests, or recursion on the candidate period.
-/

@[expose] public section

namespace PeriodPeel

/-- Largest accepted positive integer up to the supplied limit, or zero. -/
def lastHit (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if test (n + 1) then n + 1 else lastHit test n

theorem lastHit_eq {test : ℕ → Bool} {n d : ℕ}
    (pos : 0 < d) (le : d ≤ n) (hit : test d = true)
    (bound : ∀ i, 0 < i → test i = true → i ≤ d) :
    lastHit test n = d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lastHit]
    split
    · rename_i h
      exact Nat.le_antisymm (bound _ (Nat.succ_pos _) h) le
    · rename_i h
      apply ih
      have : d ≠ n + 1 := fun e => h (e ▸ hit)
      omega

/-- Test whether the candidate can lose this divisor of the current
    factorial factor. The oracle is used only after both exact divisions
    have been checked. -/
def acceptable (test : ℕ → Bool) (k p f : ℕ) : Bool :=
  if f ∣ k then if f ∣ p then test (p / f) else false else false

theorem acceptable_iff {test : ℕ → Bool} {P : ℕ} (pos : 0 < P)
    (ok : ∀ e, 0 < e → (test e = true ↔ P ∣ e))
    (k q f : ℕ) (hq : 0 < q) :
    acceptable test k (P * q) f = true ↔ f ∣ Nat.gcd q k := by
  by_cases fk : f ∣ k
  · by_cases fp : f ∣ P * q
    · have pp := Nat.mul_pos pos hq
      have ep : 0 < P * q / f :=
        Nat.div_pos (Nat.le_of_dvd pp fp) (Nat.pos_of_dvd_of_pos fp pp)
      rw [acceptable, ite_eq_left fk, ite_eq_left fp, ok _ ep, Nat.dvd_div_iff_mul_dvd fp,
        Nat.mul_comm f P, Nat.mul_dvd_mul_iff_left pos]
      exact ⟨fun u => Nat.dvd_gcd u fk, fun u => Nat.dvd_trans u (Nat.gcd_dvd_left _ _)⟩
    · rw [acceptable, ite_eq_left fk, ite_eq_right fp]
      refine iff_of_false (by decide) ?_
      intro fg
      exact fp (Nat.dvd_trans (Nat.dvd_trans fg (Nat.gcd_dvd_left q k)) (Nat.dvd_mul_left q P))
  · rw [acceptable, ite_eq_right fk]
    exact iff_of_false (by decide) (fun fg => fk (Nat.dvd_trans fg (Nat.gcd_dvd_right _ _)))

theorem lastHit_gcd {test : ℕ → Bool} {P : ℕ} (pos : 0 < P)
    (ok : ∀ e, 0 < e → (test e = true ↔ P ∣ e))
    (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    lastHit (acceptable test k (P * q)) k = Nat.gcd q k := by
  have gp := Nat.gcd_pos_of_pos_right q hk
  refine lastHit_eq gp (Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)) ?_ ?_
  · exact (acceptable_iff pos ok _ _ _ hq).mpr (Nat.dvd_refl _)
  · intro i _ h
    exact Nat.le_of_dvd gp ((acceptable_iff pos ok _ _ _ hq).mp h)

/-- Remove the portion of the residual cofactor accounted for by k. -/
theorem remove_factor {q k m : ℕ} (hk : 0 < k) (h : q ∣ k * m) :
    q / Nat.gcd q k ∣ m := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_right _ hk)]
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (Nat.dvd_mul_right q m) h

/-- One descending pass through the factors of the factorial. -/
def strip (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, p => p
  | k + 1, p => strip test k (p / lastHit (acceptable test (k + 1) p) (k + 1))

theorem strip_eq {test : ℕ → Bool} {P : ℕ} (pos : 0 < P)
    (ok : ∀ e, 0 < e → (test e = true ↔ P ∣ e))
    (k q : ℕ) (hq : q ∣ k.factorial) : strip test k (P * q) = P := by
  induction k generalizing q with
  | zero =>
    rw [strip, Nat.eq_one_of_dvd_one hq, Nat.mul_one]
  | succ k ih =>
    have qp := Nat.pos_of_dvd_of_pos hq (Nat.factorial_pos _)
    rw [strip, lastHit_gcd pos ok _ _ (Nat.succ_pos _) qp,
      Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]
    apply ih
    rw [Nat.factorial_succ] at hq
    exact remove_factor (Nat.succ_pos _) hq

/-- The input to the oracle is a proposed period. -/
def period (M : ℕ) (test : ℕ → Bool) : ℕ :=
  strip test M M.factorial

theorem period_eq {test : ℕ → Bool} {P M : ℕ} (pos : 0 < P)
    (dvd : P ∣ M.factorial)
    (ok : ∀ e, 0 < e → (test e = true ↔ P ∣ e)) :
    period M test = P := by
  obtain ⟨q, hq⟩ := dvd
  rw [period, hq]
  exact strip_eq pos ok M q (hq.symm ▸ Nat.dvd_mul_left q P)

/-- Search downwards for the first true value of a threshold predicate.
    Its value at the upper bound is known, including when the bound is zero. -/
def onset (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if test t then onset test t else t + 1

theorem onset_eq {test : ℕ → Bool} {s T : ℕ}
    (bound : s ≤ T) (ok : ∀ i, test i = true ↔ s ≤ i) :
    onset test T = s := by
  induction T with
  | zero => rw [onset]; omega
  | succ t ih =>
    rw [onset]
    split
    · rename_i h
      exact ih ((ok _).mp h)
    · rename_i h
      rw [ok] at h
      omega

/-- Compare layers at absolute indices. The result is (onset, period). -/
def solve (M T : ℕ) (eqb : ℕ → ℕ → Bool) : ℕ × ℕ :=
  let p := period M (fun e => eqb T (T + e))
  (onset (fun i => eqb i (i + p)) T, p)

theorem solve_eq {eqb : ℕ → ℕ → Bool} {s P M T : ℕ}
    (bound : s ≤ T) (pos : 0 < P) (dvd : P ∣ M.factorial)
    (ok : ∀ i e, 0 < e → (eqb i (i + e) = true ↔ s ≤ i ∧ P ∣ e)) :
    solve M T eqb = (s, P) := by
  have hp : period M (fun e => eqb T (T + e)) = P := by
    apply period_eq pos dvd
    intro e he
    exact (ok T e he).trans (and_iff_right bound)
  rw [solve]
  rw [hp]
  dsimp only
  have hs : onset (fun i => eqb i (i + P)) T = s := by
    apply onset_eq bound
    intro i
    exact (ok i P pos).trans (and_iff_left (Nat.dvd_refl _))
  rw [hs]

end PeriodPeel
