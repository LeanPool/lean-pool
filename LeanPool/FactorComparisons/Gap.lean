/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.BaseCount

/-!
# Queries separated by the last length digit

Last visible length digits in the intermediate layers.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound FactorBound.PowerTests
variable {p Q n t a b x y z : ℕ}

/-- A positive prefix length with remainder between two and Q plus one. -/
structure Gap (p Q n t : ℕ) : Prop where
  /-- At least two offsets are available. -/
  q : 2 ≤ Q
  /-- The prefix length is positive. -/
  pos : 0 < n
  /-- The scaled length plus the gap equals the period. -/
  eq : Q*n + t = p
  /-- The remainder is at least two. -/
  low : 2 ≤ t
  /-- The remainder is at most the scale plus one. -/
  hi : t ≤ Q+1

theorem make_gap (l : 2 ≤ Q) (u : Q + 2 ≤ p) : ∃ n t, Gap p Q n t := by
  let n := (p-2)/Q
  have ge : 1 ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < Q)).mpr (by omega)
  have v : Q*n ≤ p-2 := Nat.mul_div_le _ _
  have h : p-2 < Q*(n+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  exact ⟨n, p-Q*n, l, ge, by omega, by omega, by omega⟩

/-- Some pair of offsets distinguishes two consecutive appended lengths. -/
def changes (p Q n a b : ℕ) := ∃ x < Q, ∃ y < Q, ∃ z, z+1 < Q ∧
  ans p Q (query a b n) x y z ∧ ¬ans p Q (query a b n) x y (z+1)

theorem mirror (p Q a b n x y z : ℕ) :
    ans p Q (query a b n) x y z ↔ ans p Q (query b a n) y x z :=
  ⟨fun e i u => (e i u).symm, fun e i u => (e i u).symm⟩

theorem changes.mirror' (h : changes p Q n a b) : changes p Q n b a := by
  obtain ⟨x, l, y, r, z, q, w, v⟩ := h
  exact ⟨y, r, x, l, z, q, (mirror _ _ _ _ _ _ _ _).mp w, fun e =>
    v ((mirror _ _ _ _ _ _ _ _).mpr e)⟩

theorem Gap.len (h : Gap p Q n t) : 2 ≤ Q * n := h.q.trans (Nat.le_mul_of_pos_right _ h.pos)
theorem Gap.pp (h : Gap p Q n t) : 0 < p := by
  rw [← h.eq]
  have := h.len
  omega

theorem Gap.read (h : Gap p Q n t) {u v : ℕ}
    (e : Q * a + x ≡ u [MOD p]) (f : Q * b + y ≡ v [MOD p]) (u0 : u < p) (v0 : v < p) (z : ℕ) :
    ans p Q (query a b n) x y z ↔
    u = v ∨ (u ≠ 0 ∧ u + z ≤ t) ∧ (v ≠ 0 ∧ v + z ≤ t) := by
  change (∀ i < Q*n+z, mark p (Q*a+x+i) = mark p (Q*b+y+i)) ↔ _
  have pn := h.len
  have pos : 0 < Q*n+z := by omega
  have q : (Q*a+x)%p = u := Eq.trans e (Nat.mod_eq_of_lt u0)
  have w : (Q*b+y)%p = v := Eq.trans f (Nat.mod_eq_of_lt v0)
  rw [equality, avoids_iff h.pp pos, avoids_iff h.pp pos, q, w]
  have := h.eq
  omega

theorem Gap.edge (h : Gap p Q n t) {u v : ℕ}
    (l : x < Q) (r : y < Q) (e : Q * a + x ≡ u [MOD p]) (f : Q * b + y ≡ v [MOD p])
    (u0 : 0 < u) (uv : u < v) (vt : v ≤ t) (room : t - v + 1 < Q) :
    changes p Q n a b := by
  have := h.eq
  have := h.len
  have rd := h.read e f (by omega) (by omega)
  exact ⟨x, l, y, r, t-v, room, (rd _).mpr (by omega), fun w => by have := (rd _).mp w; omega⟩

theorem Gap.reflect (h : Gap p Q n t) :
    Q * opp p n ≡ t [MOD p] := by
  apply Nat.ModEq.add_left_cancel' (Q*n)
  rw [h.eq, ← Nat.mul_add]
  have e := (flip h.pp n).mul_left Q
  rw [Nat.mul_zero] at e
  exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm

theorem Gap.basePair (h : Gap p Q n t) :
    changes p Q n 0 (opp p n) ∧
    ans p Q (query 0 (opp p n) n) 1 0 0 ∧
    ¬ans p Q (query 0 (opp p n) n) 0 0 0 ∧
    ¬ans p Q (query (opp p n) 0 n) 1 0 0 := by
  have := h.q
  have := h.eq
  have := h.len
  have := h.low
  have e (x : ℕ) : Q*0+x ≡ x [MOD p] := by simp [Nat.ModEq]
  have f : Q*opp p n+0 ≡ t [MOD p] := by simpa using h.reflect
  refine ⟨h.edge (by omega) (by omega) (e 1) f (by omega) (by omega)
    (by omega) (by omega), ?_, ?_, ?_⟩
  · rw [h.read (e 1) f (by omega) (by omega)]
    omega
  · rw [h.read (e 0) f (by omega) (by omega)]
    omega
  rw [h.read (h.reflect.add_right 1) (e 0) (by omega) (by omega)]
  omega

end MarkerWindows
