/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Gap

/-!
# Moving one start to the next marker

A third witness outside the exceptional even-period binary first layer.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound
variable {p Q k R r n t a b : ℕ}

theorem Gap.third (h : Gap p Q n t) (ok : 2 < Q ∨ g p Q < Q) :
    ∃ a, changes p Q n a a := by
  have w := h.q
  have := h.eq
  have := h.low
  have := h.hi
  have dv : g p Q ∣ t :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right p Q) n)).mp
      (by rw [h.eq]; exact Nat.gcd_dvd_left _ _)
  have b := Nat.le_of_dvd (by omega : 0 < t) dv
  have z := gp h.pp Q
  by_cases d : g p Q < Q
  · obtain ⟨i, e⟩ := Nat.dvd_sub dv (dvd_refl (g p Q))
    obtain ⟨u, hu⟩ := realize h.pp Q 0 (i % modn p Q) (Nat.mod_lt _ (mp h.pp _))
    have q : Q*u ≡ t-g p Q [MOD p] := by
      rw [e]
      have m := (signal h.pp Q 0 u i).mpr hu.symm
      simpa using m.symm
    exact ⟨u, h.edge (x:=g p Q-1) (y:=g p Q) (by omega) (by omega)
      (q.add_right _) (q.add_right _) (by omega) (by omega) (by omega) (by omega)⟩
  have ge : 2 < Q := by omega
  have lt : g p Q ≤ Q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  obtain ⟨i, he⟩ := dv
  have le : i ≤ 1 := by
    by_contra e
    have := Nat.mul_le_mul_left (g p Q) (show 2 ≤ i by omega)
    omega
  have eq : i = 1 := by
    by_contra e
    rw [show i = 0 by omega, Nat.mul_zero] at he
    omega
  rw [eq, Nat.mul_one] at he
  have q (j : ℕ) : Q*0+j ≡ j [MOD p] := by simp [Nat.ModEq]
  exact ⟨0, h.edge (by omega) (by omega) (q 1) (q (Q-1))
    (by omega) (by omega) (by omega) (by omega)⟩

theorem Gap.larger (h : Gap p Q n t) (hk : 2 ≤ k) : p ≤ Q * k * n + 1 := by
  have e := Nat.mul_le_mul_right n (Nat.mul_le_mul_left Q hk)
  rw [Nat.mul_comm Q 2, Nat.mul_assoc] at e
  have := h.eq
  have := h.hi
  have := Nat.le_mul_of_pos_right Q h.pos
  omega

theorem changes.new (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R)
    (hn : 0 < n) (v : changes p (k ^ (r + 1)) n a b) :
    residual k p (query a b n) ∉ levels p k r := by
  rintro (⟨⟨c, d⟩, e⟩|⟨⟨c, d, m, l⟩, e⟩)
  · exact separate hp hk big hn c d a b e
  obtain ⟨x, hx, y, hy, z, hz, u, w⟩ := v
  have h := (residual_iff hk _ _).mp e (r+1) x hx y hy
  have e1 (j : ℕ) := almost (by omega : 0 < p) (Q:=k^(r+1)) (n:=m) c d x y j (by omega)
  exact w ((h (z+1) hz).mp ((e1 _).mpr ((e1 _).mp ((h z (by omega)).mpr u))))

theorem changes.included (hk : 2 ≤ k) (h : Gap p (k ^ (r + 1)) n t) (a b : ℕ) :
    residual k p (query a b n) ∈ levels p k (r + 1) :=
  Or.inr ⟨(a, b, ⟨n, by rw [pow_succ _ (r+1)]; exact h.larger hk⟩), rfl⟩

end MarkerWindows
