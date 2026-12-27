/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Threshold

/-!
# Comparing suffixes below and above the period

For small suffix widths the test reduces to a divisibility record. Once the suffix scale is
divisible by the marker period, it suffices to remember whether the length is zero.
-/

@[expose] public section

namespace FactorBound.PowerTests

/-- Factor equality after applying the three offsets at scale Q. -/
def showsAt (p : ℕ) (q : Query) (Q x y z : ℕ) : Prop :=
  ∀ i < Q*q.len+z,
    mark p (Q*q.pos false+x+i) = mark p (Q*q.pos true+y+i)

variable {k s p Q x y z : ℕ} {q r : Query}

lemma small_scale (hk : 2 ≤ k) (e : describe k s q = describe k s r)
    {l : ℕ} (lo : 0 < l) (hi : l ≤ s) (hx : x < Q) (hy : y < Q) (hz : z < Q) :
    showsAt (Q * k ^ l) q Q x y z ↔ showsAt (Q * k ^ l) r Q x y z := by
  have hq : 0 < Q := by omega
  have hl : 0 < k^l := Nat.pow_pos (by omega)
  obtain ⟨_, ha, hc, _⟩ := fields e
  have same : room k q l ↔ room k r l := by
    rw [← cut_eq hk q lo hi, ← cut_eq hk r lo hi, hc]
  unfold showsAt
  rw [equality, equality, coincide hq hl hx hy, coincide hq hl hx hy,
    ←align_eq k q lo hi, ←align_eq k r lo hi, ha]
  by_cases ok : room k q l
  · rw [transfer hk e lo hi hx hz ok (same.mp ok) false,
        transfer hk e lo hi hy hz ok (same.mp ok) true]
  · have no (u : Query) (hu : ¬room k u l) :
        ¬(avoids (Q*k^l) (Q*u.pos false+x) (Q*u.len+z) ∧
          avoids (Q*k^l) (Q*u.pos true+y) (Q*u.len+z)) := by
      rintro ⟨f, t⟩
      exact hu ⟨feasible hq hl hx f, feasible hq hl hy t⟩
    rw [or_iff_left (no q ok), or_iff_left (no r (fun a => ok (same.mpr a)))]

lemma large_scale (hp : 0 < p) (hq : 0 < Q) (d : p ∣ Q) (q : Query) (x y z : ℕ) :
    showsAt p q Q x y z ↔
      x % p = y % p ∨ (q.len = 0 ∧ avoids p x z ∧ avoids p y z) := by
  have md (a u : ℕ) : (Q*a+u)%p = u%p := by
    exact (((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d a)).add_right u).trans
      (by rw [zero_add]))
  unfold showsAt
  rw [equality, md, md]
  by_cases h : q.len = 0
  · have same (a u : ℕ) : avoids p (Q*a+u) z ↔ avoids p u z := by
      unfold avoids
      simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_assoc, md]
    simp only [h, Nat.mul_zero, Nat.zero_add, same, true_and]
  · have full : p ≤ Q*q.len+z := by
      have b := Nat.le_of_dvd hq d
      have step := Nat.mul_le_mul_left Q (show 1 ≤ q.len by omega)
      rw [Nat.mul_one] at step
      omega
    have no (a : ℕ) : ¬avoids p a (Q*q.len+z) := by
      intro w
      have := (avoids_iff hp (by omega : 0 < Q*q.len+z)).mp w
      omega
    simp only [no, h, false_and, or_false]

lemma scale (hk : 2 ≤ k) (e : describe k s q = describe k s r)
    (d : ℕ) (hx : x < k ^ d) (hy : y < k ^ d) (hz : z < k ^ d) :
    showsAt (k ^ s) q (k ^ d) x y z ↔ showsAt (k ^ s) r (k ^ d) x y z := by
  rcases lt_or_ge d s with h|h
  · have part : k^s = k^d * k^(s-d) := by rw [← pow_add, Nat.add_sub_of_le h.le]
    rw [part]
    exact small_scale hk e (by omega) (by omega) hx hy hz
  · have hp : 0 < k^s := Nat.pow_pos (by omega)
    have pos : 0 < k^d := Nat.pow_pos (by omega)
    have div := Nat.pow_dvd_pow k h
    rw [large_scale hp pos div, large_scale hp pos div, (fields e).1]

end FactorBound.PowerTests
