/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Residual

/-!
# Separating the zero and positive length cases

Separate zero and positive lengths, then discard widths at least s.
-/

@[expose] public section

namespace MarkerExact
open FactorBound FactorBound.PowerTests
variable {p Q k s : ℕ}

lemma wide_mod (d : p ∣ Q) (a x : ℕ) :
    (Q * a + x) % p = x % p := by
  rw [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left d a), Nat.zero_add]

lemma wide_hit (hp : 0 < p) (hQ : 0 < Q) (d : p ∣ Q) {q : Query} (hq : 0 < q.len) (x y z : ℕ) :
    ans p Q q x y z ↔ x % p = y % p := by
  have le := Nat.le_of_dvd hQ d
  have len := Nat.mul_le_mul_left Q hq
  rw [Nat.mul_one] at len
  rw [ans, equality, wide_mod d, wide_mod d, avoids_iff hp (by omega), wide_mod d]
  omega

lemma wide (hp : 0 < p) (hQ : 0 < Q) (d : p ∣ Q)
    (q r : Query) (h : q.len = 0 ↔ r.len = 0) : agree p Q q r := by
  intro x _ y _ z _
  by_cases zq : q.len = 0
  · have zr := h.mp zq
    simp only [ans, equality, zq, zr, Nat.mul_zero, Nat.zero_add, wide_mod d]
    by_cases hz : z = 0
    · simp [hz, avoids]
    simp only [avoids_iff hp (Nat.pos_of_ne_zero hz), wide_mod d]
  · rw [wide_hit hp hQ d (by omega : 0 < q.len), wide_hit hp hQ d (by omega : 0 < r.len)]

lemma different (hp : 1 < p) (q : Query) :
    ans p p q 1 0 0 ↔ q.len = 0 := by
  by_cases h : q.len = 0
  · simp [ans, h]
  rw [wide_hit (by omega : 0 < p) (by omega) (dvd_refl _) (by omega : 0 < q.len),
    Nat.mod_eq_of_lt hp, Nat.zero_mod]
  omega

theorem split (hk : 2 ≤ k) (hs : 1 ≤ s) (q r : Query) :
    residual k s q = residual k s r ↔
    (q.len = 0 ↔ r.len = 0) ∧ ∀ l, 1 ≤ l → l ≤ s → agree (k ^ s) (k ^ (s - l)) q r := by
  have hp : 1 < k^s := one_lt_pow₀ (by omega) (by omega)
  rw [residual_iff hk]
  constructor
  · intro e
    refine ⟨?_, fun l _ _ => e _⟩
    rw [← different hp q, ← different hp r]
    exact e s 1 hp 0 (by omega) 0 (by omega)
  · rintro ⟨hl, e⟩ j
    rcases lt_or_ge j s with h|h
    · have m := e (s-j) (by omega) (by omega)
      rwa [show s-(s-j) = j by omega] at m
    · exact wide (by omega) (Nat.pow_pos (by omega)) (pow_dvd_pow _ h) q r hl

/-- Evaluate a query at the modulus for level l. -/
def atLevel (k l : ℕ) (q : Query) :=
  state (k^l) (q.pos false) (q.pos true) q.len

theorem positive_iff (hk : 2 ≤ k) (hs : 1 ≤ s)
    {q r : Query} (hq : 0 < q.len) (hr : 0 < r.len) :
    residual k s q = residual k s r ↔
    ∀ l, 1 ≤ l → l ≤ s →
    tableEq (atLevel k l q) (atLevel k l r) (min (k ^ (s - l)) 4) := by
  rw [split hk hs, and_iff_right (by omega)]
  refine forall_congr' fun l => imp_congr_right fun _ => imp_congr_right fun hl => ?_
  rw [← table_clip]
  have p : k^s = k^(s-l)*k^l := by rw [← pow_add, Nat.sub_add_cancel hl]
  unfold agree tableEq
  refine forall_congr' fun x => imp_congr_right fun hx =>
    forall_congr' fun y => imp_congr_right fun hy =>
    forall_congr' fun z => imp_congr_right fun hz => ?_
  have pos : 0 < k^l := Nat.pow_pos (by omega)
  unfold ans atLevel
  rw [p, positive_table pos hx hy hz hq, positive_table pos hx hy hz hr]

end MarkerExact
