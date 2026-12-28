/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Recover

/-!
# Recovering both histories at length zero

Recover both tracks from a zero-length residual on all padded words.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound FactorBound.PowerTests
variable {p k a b c d R : ℕ}

theorem recover_all (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R)
    (h : ∀ r : ℕ, paired p (k ^ r) a b c d) (r : ℕ) : offset p (k ^ r) a c := by
  have kp : 0 < k := by omega
  have pp : 0 < p := by omega
  by_cases l : p ≤ k^r
  · exact fun _ _ => (((h r).large hp l).add_right _).dvd_iff (dvd_refl _)
  cases r with
  | zero => simp [offset]
  | succ r =>
    have w : 1 < k^(r+1) := by
      rw [pow_succ']
      exact Nat.lt_of_lt_of_le hk (Nat.le_mul_of_pos_right _ (Nat.pow_pos kp))
    by_cases e : 1 < g p (k^(r+1))
    · exact (h _).medium w (by omega) e
    have z := gp pp (k^(r+1))
    have u : p.Coprime (k^(r+1)) := show g p (k^(r+1)) = 1 by omega
    have v : p.Coprime k := u.of_dvd_right (by rw [pow_succ']; exact dvd_mul_right _ _)
    have E : a ≡ c [MOD p] :=
      Nat.ModEq.cancel_left_of_coprime (v.pow_right R) ((h R).large hp big)
    exact fun _ _ => ((E.mul_left _).add_right _).dvd_iff (dvd_refl _)

/-- Read the two specified starts and their common length as a query. -/
def query (a b n : ℕ) : Query := ⟨fun t => if t then b else a, n⟩

/-- Residual at a zero-length query. -/
def zres (k p a b : ℕ) := residual k p (query a b 0)

/-- The single-track history used to distinguish zero-length queries. -/
def zh (p k : ℕ) := history p k (fun _ => 0) (vz p) 1

theorem zsplit (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R) (a b c d : ℕ) :
    zres k p a b = zres k p c d ↔
    zh p k (opp p a) (opp p c) ∧ zh p k (opp p b) (opp p d) := by
  have pp : 0 < p := by omega
  rw [zres, zres, residual_iff hk]
  have e (Q a b c d : ℕ) :
      agree p Q (query a b 0) (query c d 0) ↔ paired p Q a b c d := by
    simp [agree, ans, query, paired, matchAt, mark, Nat.add_assoc, decide_eq_decide]
  simp_rw [e, zh, history, Nat.one_mul, offset_iff pp]
  exact ⟨fun h => ⟨recover_all hp hk big h,
      recover_all hp hk big (fun i => (h i).swap)⟩, fun h i => (h.1 i).pair (h.2 i)⟩

end MarkerWindows
