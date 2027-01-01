/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Windows
public import LeanPool.FactorComparisons.Observations

/-!
# Alignment and individual offsets

Offsets on each track and two-track alignment as observations.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound FactorBound.PowerTests
variable {p Q : ℕ}

/-- A positive representative of the additive inverse for positive p. -/
def opp (p a : ℕ) := p - a%p

theorem flip (hp : 0 < p) (a : ℕ) : a + opp p a ≡ 0 [MOD p] := by
  have z : a ≡ a % p [MOD p] := (Nat.mod_mod _ _).symm
  apply (z.add_right _).trans
  rw [opp, Nat.add_sub_of_le (Nat.mod_lt a hp).le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

theorem flip_twice (hp : 0 < p) (a : ℕ) : opp p (opp p a) ≡ a [MOD p] := by
  apply Nat.ModEq.add_left_cancel' (opp p a)
  rw [Nat.add_comm (opp p a) a]
  exact (flip hp _).trans (flip hp _).symm

theorem shift_eq (hp : 0 < p) (a Q t c : ℕ) :
    t ≡ Q * opp p a + c [MOD p] ↔ Q * a + t ≡ c [MOD p] := by
  have e : Q*a+(Q*opp p a+c) ≡ c [MOD p] := by
    rw [← Nat.add_assoc, ← Nat.mul_add]
    simpa only [Nat.mul_zero, Nat.zero_add] using ((flip hp a).mul_left Q).add_right c
  exact ⟨fun h => (h.add_left _).trans e, fun h =>
    Nat.ModEq.add_left_cancel' _ (h.trans e.symm)⟩

/-- Agreement of the two single-track offset tests. -/
def offset (p Q a b : ℕ) := ∀ t < 2*Q-2, p ∣ Q*a+t ↔ p ∣ Q*b+t

theorem offset_iff (hp : 0 < p) (Q a b : ℕ) :
    compatible p (fun _ => 0) (vz p) Q (opp p a) (opp p b) ↔ offset p Q a b := by
  rw [compatible, (zFrame hp Q).kernel hp]
  have e (a t : ℕ) : sees p Q 0 (2*Q-2) 0 (opp p a) t ↔ t < 2*Q-2 ∧ p ∣ Q*a+t := by
    rw [sees, and_iff_right (Nat.zero_le _), shift_eq hp, Nat.modEq_zero_iff_dvd]
  simp_rw [e]
  exact ⟨fun z t l => by simpa only [l, true_and] using z t,
    fun z t => and_congr_right (z t)⟩

/-- A representative of the second start minus the first. -/
def delta (p a b : ℕ) := opp p a + b

theorem diag_iff (hp : 0 < p) {x y t : ℕ} (d : t + y = Q + x) (a b : ℕ) :
    t ≡ Q * delta p a b + Q [MOD p] ↔ Q * a + x ≡ Q * b + y [MOD p] := by
  rw [delta, Nat.mul_add, Nat.add_assoc, shift_eq hp]
  have eq1 : Q*a+t+y = Q*a+x+Q := by omega
  have eq2 : Q*b+Q+y = Q*b+y+Q := by omega
  constructor
  · intro e
    have w := e.add_right y
    rw [eq1, eq2] at w
    exact Nat.ModEq.add_right_cancel' _ w
  · intro e
    have w := e.add_right Q
    rw [← eq1, ← eq2] at w
    exact Nat.ModEq.add_right_cancel' _ w

/-- Agreement of the two alignment patterns. -/
def diagonal (p Q a b c d : ℕ) :=
  ∀ x < Q, ∀ y < Q, Q*a+x ≡ Q*b+y [MOD p] ↔ Q*c+x ≡ Q*d+y [MOD p]

theorem diagonal_iff (hp : 0 < p) (hq : 0 < Q) (a b c d : ℕ) :
    compatible p (az p) (va p) Q (delta p a b) (delta p c d) ↔
    diagonal p Q a b c d := by
  rw [compatible, (aFrame p hq).kernel hp]
  constructor
  · intro e x lx y ly
    have q : Q+x-y+y = Q+x := by omega
    have z := e (Q+x-y)
    rw [sees, sees, diag_iff hp q, diag_iff hp q] at z
    exact ⟨fun h => (z.mp ⟨by omega, by omega, h⟩).2.2,
      fun h => (z.mpr ⟨by omega, by omega, h⟩).2.2⟩
  intro e t
  unfold sees
  refine and_congr_right fun l => and_congr_right fun u => ?_
  have q : t+(Q-t) = Q+(t-Q) := by omega
  rw [diag_iff hp q, diag_iff hp q]
  exact e _ (by omega) _ (by omega)

end MarkerWindows
