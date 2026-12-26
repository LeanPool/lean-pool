/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Realization

/-!
# Starting the alignment history at width one

Keep the empty answer and start the remaining observations one digit later.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound FactorBound.PowerTests
variable {k p Q n t : ℕ}

theorem almost (hp : 0 < p) (a b x y z : ℕ) (e : p ≤ Q * n + z + 1) :
    ans p Q (query a b n) x y z ↔ Q * a + x ≡ Q * b + y [MOD p] := by
  by_cases l : p ≤ Q*n+z
  · exact long_iff hp _ _ _ _ _ l
  change (∀ i < Q*n+z, mark p (Q*a+x+i) = mark p (Q*b+y+i)) ↔ _
  rw [equality]
  refine ⟨?_, Or.inl⟩
  rintro (w|⟨u, v⟩)
  · exact w
  by_cases f : 0 < Q*n+z
  · rw [avoids_iff hp f] at u v
    change (Q*a+x)%p = (Q*b+y)%p
    omega
  have : p = 1 := by omega
  simp [this, Nat.ModEq, Nat.mod_one]

/-- Answer at the empty suffix. -/
def starts (p a b n : ℕ) : Prop := ans p 1 (query a b n) 0 0 0

/-- Alignment history starting with one appended column. -/
def tailH (p k : ℕ) := history p k (az p) (va p) k

/-- Start and length parameters satisfying the late cutoff. -/
abbrev Late (p k : ℕ) := ℕ × ℕ × {n : ℕ // p ≤ k*n+1}

/-- Residual on the set of late queries. -/
def later (p k : ℕ) (u : Late p k) := residual k p (query u.1 u.2.1 u.2.2.val)

theorem late_split (hp : 3 ≤ p) (hk : 2 ≤ k) (a b c d : ℕ)
    (u : p ≤ k * n + 1) (v : p ≤ k * t + 1) :
    residual k p (query a b n) = residual k p (query c d t) ↔
    (starts p a b n ↔ starts p c d t) ∧ tailH p k (delta p a b) (delta p c d) := by
  have pos : 0 < p := by omega
  rw [residual_iff hk]
  have e (r : ℕ) : agree p (k^(r+1)) (query a b n) (query c d t) ↔
      compatible p (az p) (va p) (k*k^r) (delta p a b) (delta p c d) := by
    have kp : 0 < k := by omega
    have wh : 0 < k^r := Nat.pow_pos kp
    have ke : k ≤ k*k^r := Nat.le_mul_of_pos_right _ wh
    have he (x y z : ℕ) := almost pos (n:=n) (Q:=k*k^r) a b x y z
      (by have := Nat.mul_le_mul_right n ke; omega)
    have hf (x y z : ℕ) := almost pos (n:=t) (Q:=k*k^r) c d x y z
      (by have := Nat.mul_le_mul_right t ke; omega)
    rw [pow_succ', diagonal_iff pos (Nat.mul_pos kp wh)]
    simp_rw [agree, he, hf]
    exact ⟨fun h x lx y ly => h x lx y ly 0 (by omega),
      fun h x lx y ly _ _ => h x lx y ly⟩
  constructor
  · intro h
    refine ⟨?_, fun r => (e r).mp (h _)⟩
    simpa [agree, starts, Nat.lt_one_iff] using h 0
  rintro ⟨w, f⟩ (_|r)
  · simpa [agree, starts, Nat.lt_one_iff] using w
  exact (e r).mpr (f r)

theorem starts_iff (p a b n : ℕ) :
    starts p a b n ↔ a % p = b % p ∨ (avoids p a n ∧ avoids p b n) := by
  simpa [starts, ans, query] using equality p a b n

theorem tailZero (hp : 0 < p) (hk : 2 ≤ k) (cop : p.Coprime k)
    (big : p ≤ k ^ t) (a b : ℕ) (h : tailH p k (delta p a b) 0) :
    a % p = b % p := by
  have large : p ≤ k*k^t := by
    exact big.trans (Nat.le_mul_of_pos_left _ (by omega))
  have u := (diagonal_iff hp (Q:=k*k^t) (by omega) a b 0 0)
  have r : delta p 0 0 ≡ 0 [MOD p] := by simp [delta, opp]
  have e := h t
  have d : coord p (k*k^t) (az p (k*k^t)) (delta p 0 0) =
      coord p (k*k^t) (az p (k*k^t)) 0 :=
    (coord_eq hp _ _ _ _).mpr (r.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  unfold compatible at u e
  rw [d] at u
  have res := (u.mp e 0 (by omega) 0 (by omega)).mpr (Nat.ModEq.refl _)
  rw [Nat.add_zero, Nat.add_zero, ← pow_succ'] at res
  exact Nat.ModEq.cancel_left_of_coprime (cop.pow_right _) res

end MarkerWindows
