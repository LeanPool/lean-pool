/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Std

/-!
# Preserving digit tests across radices

Transfer the digit tests in a marker graph edge. There are only two track digits to choose, so
each open gap needs at most two positions.
-/

@[expose] public section

namespace MarkerExact

/-- Tests for a track digit d, length digit e and incoming carry i.
The target digits are u and f in base R. -/
structure DigitAtoms (k e d R f u : Nat) : Prop where
  /-- The digit is zero on both sides or neither. -/
  zero : d = 0 ↔ u = 0
  /-- The final digit is preserved. -/
  last : d + 1 = k ↔ u + 1 = R
  /-- The sum reaches the radix exactly on both sides or neither. -/
  at_base : ∀ i ≤ 1, d + e + i = k ↔ u + f + i = R
  /-- Equality to one less than the radix is preserved. -/
  before_base : ∀ i ≤ 1, d + e + i = k - 1 ↔ u + f + i = R - 1
  /-- The two sums agree on the carry flag. -/
  carry : ∀ i ≤ 1, k ≤ d + e + i ↔ R ≤ u + f + i
  /-- A zero sum is preserved. -/
  at_zero : ∀ i ≤ 1, d + e + i = 0 ↔ u + f + i = 0
  /-- Equality to twice the radix minus one is preserved. -/
  at_top : ∀ i ≤ 1, d + e + i + 1 = 2*k ↔ u + f + i + 1 = 2*R

/-- Outside the two open gaps the signed distance to the base is preserved.
Inside a gap only its side and the endpoint tests matter. -/
private structure Place (k e d R f u : Nat) : Prop where
  zero : d = 0 ↔ u = 0
  last : d + 1 = k ↔ u + 1 = R
  distance :
    (d + e + 2 < k ∧ u + f + 2 < R) ∨
    (k < d + e ∧ R < u + f) ∨
    d + e + R = u + f + k

variable {k R a b d e f u : Nat}

private theorem Place.tests (p : Place k e d R f u)
    (hd : d < k) (hu : u < R) (he : e < k) (hf : f < R)
    (hj : min (k-e) 5 = min (R-f) 5) (hlen : min e 4 = min f 4) :
    DigitAtoms k e d R f u := by
  refine ⟨p.zero, p.last, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    clear hj hlen
    have := p.distance
    omega
  · intro i hi
    clear hj hlen
    have := p.distance
    omega
  · intro i hi
    clear hj hlen
    have := p.distance
    omega
  · intro i hi
    clear hj
    have := p.zero
    omega
  · intro i hi
    clear hlen
    have := p.last
    omega

private theorem place_one (hk : 2 ≤ k) (hR : 2 ≤ R)
    (hd : d < k) (he : e < k) (hf : f < R)
    (hj : min (k-e) 5 = min (R-f) 5) (hlen : min e 4 = min f 4) :
    ∃ u < R, Place k e d R f u := by
  by_cases first : d = 0
  · clear hlen
    refine ⟨0, by omega, ?_⟩
    constructor <;> omega
  by_cases last : d + 1 = k
  · clear hj
    refine ⟨R-1, by omega, ?_⟩
    constructor <;> omega
  by_cases left : d + e + 2 < k
  · clear hlen
    have room : 4 ≤ R-f := by omega
    clear hj
    exact ⟨1, by omega, ⟨by omega, by omega, .inl ⟨left, by omega⟩⟩⟩
  by_cases right : k < d + e
  · clear hj
    have room : 3 ≤ f := by omega
    clear hlen
    exact ⟨R-2, by omega, ⟨by omega, by omega, .inr (.inl ⟨right, by omega⟩)⟩⟩
  -- The remaining digits have distance 0, 1 or 2 from k-e.
  let v := R-f-(k-(d+e))
  have pos : 0 < v := by
    clear hlen
    unfold v
    omega
  have dist : d + e + R = v + f + k := by
    clear hlen hj
    unfold v at *
    omega
  have below : v + 1 < R := by
    clear hj
    omega
  clear hj hlen
  exact ⟨v, by omega, ⟨by omega, by omega, .inr (.inr dist)⟩⟩

private theorem other (u v w : Nat) (different : v ≠ w) :
    ∃ t, u ≠ t ∧ (t = v ∨ t = w) := by
  by_cases h : u = v
  · exact ⟨w, h.symm ▸ different, .inr rfl⟩
  · exact ⟨v, h, .inl rfl⟩

/-- A collision of distinct source digits can occur only in a gap with
at least two interior positions, also present in the target. -/
private theorem place_second (ha : a < k) (hb : b < k) (he : e < k) (hf : f < R)
    (hj : min (k-e) 5 = min (R-f) 5) (hlen : min e 4 = min f 4)
    (hne : a ≠ b) (pa : Place k e a R f u) (pb : Place k e b R f u) :
    ∃ v < R, u ≠ v ∧ Place k e b R f v := by
  have interior : 0 < a ∧ 0 < b ∧ a + 1 < k ∧ b + 1 < k := by
    clear hj hlen
    have zero := pa.zero.trans pb.zero.symm
    have last := pa.last.trans pb.last.symm
    omega
  have side : (a + e + 2 < k ∧ b + e + 2 < k) ∨
      (k < a + e ∧ k < b + e) := by
    clear hj hlen
    have := pa.distance
    have := pb.distance
    omega
  rcases side with left | right
  · clear hlen
    have room : 5 ≤ R-f := by omega
    clear hj
    obtain ⟨v, ne, choices⟩ := other u 1 2 (by decide)
    exact ⟨v, by omega, ne, ⟨by omega, by omega, .inl ⟨left.2, by omega⟩⟩⟩
  · clear hj
    have room : 4 ≤ f := by omega
    clear hlen
    obtain ⟨v, ne, choices⟩ := other u (R-2) (R-3) (by omega)
    exact ⟨v, by omega, ne, ⟨by omega, by omega, .inr (.inl ⟨right.2, by omega⟩)⟩⟩

/-- Realize both track digits at a prescribed length digit in a second
base with the same two clipped parameters. -/
theorem digits_transfer (hk : 2 ≤ k) (hR : 2 ≤ R)
    (ha : a < k) (hb : b < k) (he : e < k) (hf : f < R)
    (hj : min (k-e) 5 = min (R-f) 5) (hlen : min e 4 = min f 4) :
    ∃ u v : Nat, u < R ∧ v < R ∧ (a = b ↔ u = v) ∧
      DigitAtoms k e a R f u ∧ DigitAtoms k e b R f v := by
  obtain ⟨u, hu, pa⟩ := place_one hk hR ha he hf hj hlen
  have ta := pa.tests ha hu he hf hj hlen
  by_cases eq : a = b
  · subst b
    exact ⟨u, u, hu, hu, by simp, ta, ta⟩
  obtain ⟨v, hv, pb⟩ := place_one hk hR hb he hf hj hlen
  by_cases same : u = v
  · subst v
    obtain ⟨v, hv, ne, pv⟩ := place_second ha hb he hf hj hlen eq pa pb
    exact ⟨u, v, hu, hv, by omega, ta, pv.tests hb hv he hf hj hlen⟩
  exact ⟨u, v, hu, hv, by omega, ta, pb.tests hb hv he hf hj hlen⟩

/-- Every clipped pair is realizable in each base of size at least nine. -/
theorem exists_length_digit (hk : 9 ≤ k) (hR : 9 ≤ R) (he : e < k) :
    ∃ f < R, min (k-e) 5 = min (R-f) 5 ∧ min e 4 = min f 4 := by
  by_cases low : e < 4
  · exact ⟨e, by omega, by omega⟩
  by_cases high : k-e < 5
  · exact ⟨R-(k-e), by omega, by omega⟩
  exact ⟨4, by omega, by omega⟩

/-- Transfer one edge's three digits, including the zero test for the length
digit which controls the next length flag. The same result applies in reverse. -/
theorem digits_transfer_large (hk : 9 ≤ k) (hR : 9 ≤ R)
    (ha : a < k) (hb : b < k) (he : e < k) :
    ∃ u v f : Nat, u < R ∧ v < R ∧ f < R ∧ (e = 0 ↔ f = 0) ∧
      (a = b ↔ u = v) ∧ DigitAtoms k e a R f u ∧ DigitAtoms k e b R f v := by
  obtain ⟨f, hf, hj, hlen⟩ := exists_length_digit hk hR he
  obtain ⟨u, v, hu, hv, eq, left, right⟩ :=
    digits_transfer (by omega) (by omega) ha hb he hf hj hlen
  exact ⟨u, v, f, hu, hv, hf, by omega, eq, left, right⟩

end MarkerExact
