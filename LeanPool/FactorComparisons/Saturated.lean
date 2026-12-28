/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.ZeroSplit

/-!
# Equality at lengths covering a full period

Every long query reduces to its diagonal. Zero-length residuals are exclusive.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound FactorBound.PowerTests
variable {p k Q n n' R : ℕ}

theorem long_iff (hp : 0 < p) (a b x y z : ℕ) (l : p ≤ Q * n + z) :
    ans p Q (query a b n) x y z ↔ Q * a + x ≡ Q * b + y [MOD p] := by
  change (∀ i < Q*n+z, mark p (Q*a+x+i) = mark p (Q*b+y+i)) ↔ _
  rw [equality]
  refine or_iff_left fun h => ?_
  let t := first p (Q*a+x)
  have lt : t < p := Nat.mod_lt _ hp
  exact h.1 t (lt.trans_le l) (by rw [first_hit hp, Nat.mod_eq_of_lt lt])

/-- Alignment history over all widths. -/
def ah (p k : ℕ) := history p k (az p) (va p) 1

theorem asplit (hp : 0 < p) (hk : 2 ≤ k) (hn : p ≤ n) (hn' : p ≤ n') (a b c d : ℕ) :
    residual k p (query a b n) = residual k p (query c d n') ↔
    ah p k (delta p a b) (delta p c d) := by
  rw [residual_iff hk, ah, history]
  apply forall_congr'
  intro r
  have pos : 0 < k^r := Nat.pow_pos (by omega)
  rw [Nat.one_mul, diagonal_iff hp pos]
  have e (x y z : ℕ) := long_iff hp (n:=n) (Q:=k^r) a b x y z
    (le_trans (hn.trans (Nat.le_mul_of_pos_left n pos)) (Nat.le_add_right _ _))
  have f (x y z : ℕ) := long_iff hp (n:=n') (Q:=k^r) c d x y z
    (le_trans (hn'.trans (Nat.le_mul_of_pos_left n' pos)) (Nat.le_add_right _ _))
  simp_rw [agree, e, f]
  exact ⟨fun h x lx y ly => h x lx y ly 0 pos, fun h x lx y ly _ _ => h x lx y ly⟩

theorem separate (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R)
    (hn : 0 < n) (a b c d : ℕ) :
    zres k p a b ≠ residual k p (query c d n) := by
  rw [zres, ne_eq, residual_iff hk]
  intro e
  have hr : 0 < k^R := by omega
  have l : p ≤ k^R*n+0 := by simpa using big.trans (Nat.le_mul_of_pos_right _ hn)
  have E (x : ℕ) (lx : x < k^R) : k^R*c+x ≡ k^R*d+0 [MOD p] :=
    (long_iff (by omega) c d x 0 0 l).mp
      ((e R x lx 0 hr 0 hr).mp (by simp [ans, query]))
  have g := Nat.ModEq.add_left_cancel' _ ((E 0 hr).trans (E 1 (by omega)).symm)
  have := g.eq_of_lt_of_lt (by omega) (by omega)
  omega

end MarkerWindows
