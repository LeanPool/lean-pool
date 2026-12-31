/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortFamily

/-!
# Support and parity of integer junctions of order four

The port labels are 0 and 3 in Lean. They correspond to 1 and 4 on
the printed page. The two interior indices are 1 and 2. We count
matrix positions, including every occurrence of a repeated value.
-/

@[expose] public section
namespace PortSupport
open PortPermanent PortFamily

variable {A : Matrix 4 4} {c : Int}

/-- Reverse the roles of the two ports in the scalar channel equations.
The remaining diagonal equation is obtained from the first minor. -/
theorem reverse_channels (p : Port A left right c) :
    Channels (A 1 1) (A 1 2) (A 2 1) (A 2 2) (A 3 1) (A 3 2) (A 0 1) (A 0 2)
      (A 1 3) (A 2 3) (A 1 0) (A 2 0) c := by
  have ch := channels p
  refine ⟨ch.detFree, ?_, ch.inward, ch.outward, ch.nz⟩
  have q := p.first
  simp only [single, minor, retained_left] at q
  rw [three A 1 2 3 1 2 3 (by decide)] at q
  have t := congrArg (fun v => A 3 3 * v) ch.detFree
  simp only [p3, p2, link, Int.zero_mul, Int.mul_add, Int.add_mul, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm] at q t ⊢
  omega

/-- The indicator that an integer entry is nonzero. -/
def mark (v : Int) : Nat := if v = 0 then 0 else 1

theorem mark_one {v : Int} (h : v ≠ 0) : mark v = 1 := by
  simp [mark, h]

theorem mark_zero (v : Int) : mark v = 0 ↔ v = 0 := by
  by_cases h : v = 0 <;> simp [mark, h]

/-- A nonzero vector annihilated by a row of two nonzero scalars
must have two nonzero coordinates. -/
theorem cancellation {s t l m : Int} (hs : s ≠ 0) (ht : t ≠ 0)
    (used : l ≠ 0 ∨ m ≠ 0) (h : s * l + t * m = 0) : l ≠ 0 ∧ m ≠ 0 := by
  constructor
  · intro hl
    rw [hl, Int.mul_zero, Int.zero_add] at h
    have hm := (zero_product h).resolve_left ht
    exact used.elim (fun ne => ne hl) (fun ne => ne hm)
  · intro hm
    rw [hm, Int.mul_zero, Int.add_zero] at h
    have hl := (zero_product h).resolve_left hs
    exact used.elim (fun ne => ne hl) (fun ne => ne hm)

variable {a b d e x y z w l m n o : Int}

theorem interior_nonzero (p : Channels a b d e x y z w l m n o c) :
    a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 := by
  obtain ⟨ae, bd⟩ := p.products
  exact ⟨fun h => ae (by rw [h, Int.zero_mul]),
    fun h => bd (by rw [h, Int.zero_mul]),
    fun h => bd (by rw [h, Int.mul_zero]),
    fun h => ae (by rw [h, Int.mul_zero])⟩

theorem used_vectors (p : Channels a b d e x y z w l m n o c) :
    (x ≠ 0 ∨ y ≠ 0) ∧ (l ≠ 0 ∨ m ≠ 0) := by
  constructor
  · by_cases hx : x = 0
    · right
      intro hy
      have h := p.outward
      simp only [link, hx, hy, Int.zero_mul, Int.add_zero] at h
      exact p.nz h.symm
    · exact .inl hx
  · by_cases hl : l = 0
    · right
      intro hm
      have h := p.inward
      simp only [link, hl, hm, Int.mul_zero, Int.add_zero] at h
      exact p.nz h.symm
    · exact .inl hl

/-- If a port has just one nonzero outgoing entry to the interior,
its two incoming entries from the interior are both nonzero. -/
theorem one_out (p : Channels a b d e x y z w l m n o c)
    (one : x = 0 ∨ y = 0) : l ≠ 0 ∧ m ≠ 0 := by
  obtain ⟨ha, hb, hd, he⟩ := interior_nonzero p
  obtain ⟨outgoing, incoming⟩ := used_vectors p
  have h := p.diag
  rcases one with hx | hy
  · have nonzero : y ≠ 0 := outgoing.resolve_left (fun ne => ne hx)
    rw [link, hx, Int.zero_mul, Int.zero_add] at h
    exact cancellation hd ha incoming ((zero_product h).resolve_left nonzero)
  · have nonzero : x ≠ 0 := outgoing.resolve_right (fun ne => ne hy)
    rw [link, hy, Int.zero_mul, Int.add_zero] at h
    exact cancellation he hb incoming ((zero_product h).resolve_left nonzero)

theorem port_cost (p : Channels a b d e x y z w l m n o c) :
    3 ≤ mark x + mark y + mark l + mark m := by
  obtain ⟨outgoing, incoming⟩ := used_vectors p
  by_cases hx : x = 0
  · obtain ⟨hl, hm⟩ := one_out p (.inl hx)
    have hy : y ≠ 0 := outgoing.resolve_left (fun ne => ne hx)
    rw [mark_one hy, mark_one hl, mark_one hm]
    omega
  · by_cases hy : y = 0
    · obtain ⟨hl, hm⟩ := one_out p (.inr hy)
      rw [mark_one hx, mark_one hl, mark_one hm]
      omega
    · rw [mark_one hx, mark_one hy]
      rcases incoming with hl | hm
      · rw [mark_one hl]
        omega
      · rw [mark_one hm]
        omega

/-- The number of nonzero entries in the interior block on indices 1 and 2. -/
def coreSize (M : Matrix 4 4) : Nat :=
  mark (M 1 1) + mark (M 1 2) + mark (M 2 1) + mark (M 2 2)

/-- The sum of nonzero indicators from index i to indices 1 and 2 and back. -/
def incident (M : Matrix 4 4) (i : Fin 4) : Nat :=
  mark (M i 1) + mark (M i 2) + mark (M 1 i) + mark (M 2 i)

/-- The number of nonzero entries in the port block on indices 0 and 3. -/
def directSize (M : Matrix 4 4) : Nat :=
  mark (M 0 0) + mark (M 0 3) + mark (M 3 0) + mark (M 3 3)

/-- The four blocks partition the row-major list of all sixteen positions. -/
theorem split_count (M : Matrix 4 4) :
    nonzeroCount M = coreSize M + incident M 0 + incident M 3 + directSize M := by
  have step (v : Int) (xs : List Int) :
      ((v :: xs).filter fun u => decide (u ≠ 0)).length =
        mark v + (xs.filter fun u => decide (u ≠ 0)).length := by
    by_cases hv : v = 0 <;> simp [mark, hv] <;> omega
  have all : entries M =
      [M 0 0, M 0 1, M 0 2, M 0 3, M 1 0, M 1 1, M 1 2, M 1 3,
       M 2 0, M 2 1, M 2 2, M 2 3, M 3 0, M 3 1, M 3 2, M 3 3] := by
    unfold entries
    rw [full_labels] <;> rfl
  rw [nonzeroCount, countWhere, all]
  have nil : (([] : List Int).filter fun u => decide (u ≠ 0)).length = 0 := rfl
  simp only [step, nil, coreSize, incident, directSize]
  omega

theorem cost_bounds (p : Port A left right c) :
    coreSize A = 4 ∧ 3 ≤ incident A 0 ∧ 3 ≤ incident A 3 := by
  have ch := channels p
  obtain ⟨ha,hb,hd,he⟩ := interior_nonzero ch
  refine ⟨?_, port_cost ch, port_cost (reverse_channels p)⟩
  unfold coreSize
  rw [mark_one ha, mark_one hb, mark_one hd, mark_one he]

/-- The support bound charges even the two sides of a port separately
from all direct port-to-port entries. -/
theorem support_plus (p : Port A left right c) : 10 + directSize A ≤ nonzeroCount A := by
  obtain ⟨h, lft, rgt⟩ := cost_bounds p
  rw [split_count]
  omega

theorem support_lower (p : Port A left right c) : 10 ≤ nonzeroCount A := by
  have h := support_plus p
  omega

theorem support_eq (p : Port A left right c) :
    nonzeroCount A = 10 ↔
      directSize A = 0 ∧ incident A 0 = 3 ∧ incident A 3 = 3 := by
  obtain ⟨h, lft, rgt⟩ := cost_bounds p
  rw [split_count]
  omega

theorem direct_zero (M : Matrix 4 4) :
    directSize M = 0 ↔ M 0 0 = 0 ∧ M 0 3 = 0 ∧ M 3 0 = 0 ∧ M 3 3 = 0 := by
  unfold directSize
  rw [← mark_zero (M 0 0), ← mark_zero (M 0 3),
      ← mark_zero (M 3 0), ← mark_zero (M 3 3)]
  omega

/-- Two-by-two determinant multiplicativity in scalar coordinates.
The right factor has columns (l,m) and (n,o). -/
theorem det_product (x y z w l m n o : Int) :
    (x*l + y*m) * (z*n + w*o) - (x*n + y*o) * (z*l + w*m) =
      (x*w - y*z) * (l*o - n*m) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

/-- The signed square of the common transfer is a product of three
two-by-two determinants. Only one vanishing diagonal is needed. -/
theorem signed_square (p : Channels a b d e x y z w l m n o c) :
    0 - c*c = (x*w - y*z) * ((e*a - b*d) * (l*o - n*m)) := by
  have h := det_product x y z w (e*l + b*m) (d*l + a*m) (e*n + b*o) (d*n + a*o)
  change link a b d e x y l m * link a b d e z w n o -
      link a b d e x y n o * link a b d e z w l m = _ at h
  rw [p.diag, p.outward, p.inward, Int.zero_mul, det_product e b d a l m n o] at h
  exact h

/-- An explicit integral quotient. The relation ae + bd = 0 turns the
middle determinant into 2ae. -/
theorem twice_product (p : Channels a b d e x y z w l m n o c) :
    c * c = 2 * (-((x*w - y*z) * ((a*e) * (l*o - n*m)))) := by
  have h := signed_square p
  have cancel := p.detFree
  have eq : e*a - b*d = 2 * (a*e) := by
    rw [Int.mul_comm e a]
    omega
  rw [eq, Int.mul_assoc 2 (a*e) (l*o - n*m),
      Int.mul_left_comm (x*w - y*z) 2] at h
  omega

theorem even_of_square {c t : Int} (square : c * c = 2 * t) : (2 : Int) ∣ c := by
  have forms : c = 2 * (c / 2) ∨ c = 2 * (c / 2) + 1 := by omega
  rcases forms with even | odd
  · exact ⟨c / 2, even⟩
  · have h := congrArg (fun v => v * c) odd
    change c * c = (2 * (c / 2) + 1) * c at h
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc] at h
    omega

theorem transfer_even (p : Port A left right c) : (2 : Int) ∣ c :=
  even_of_square (twice_product (channels p))

theorem possible (c : Int) :
    (∃ M : Matrix 4 4, Port M left right c) ↔ c ≠ 0 ∧ (2 : Int) ∣ c := by
  constructor
  · rintro ⟨M, p⟩
    exact ⟨p.nonzero, transfer_even p⟩
  · rintro ⟨ne, k, rfl⟩
    exact ⟨family k, family_port k (by omega)⟩

theorem possible_sparse (c : Int) :
    (∃ M : Matrix 4 4, Port M left right c ∧ nonzeroCount M = 10) ↔
      c ≠ 0 ∧ (2 : Int) ∣ c := by
  constructor
  · rintro ⟨M, p, _⟩
    exact (possible c).mp ⟨M, p⟩
  · rintro ⟨ne, k, rfl⟩
    have nz : k ≠ 0 := by omega
    exact ⟨family k, family_port k nz, nonzero_count k nz⟩

/-- A single witness at any feasible transfer simultaneously minimizes
the number of nonzero entries and the number of entries of magnitude > 1. -/
theorem joint_minimum (k : Int) (hk : k ≠ 0) :
    Port (family k) left right (2*k) ∧ nonzeroCount (family k) = 10 ∧
    largeCount (family k) = (if 1 < k.natAbs then 2 else 0) ∧
    ∀ M : Matrix 4 4, Port M left right (2*k) →
      nonzeroCount (family k) ≤ nonzeroCount M ∧ largeCount (family k) ≤ largeCount M := by
  obtain ⟨p, size, mag, minimal⟩ := minimum_even k hk
  refine ⟨p, size, mag, ?_⟩
  intro M q
  exact ⟨by rw [size]; exact support_lower q, minimal M q⟩

theorem small_transfer (p : Port A left right c) (few : largeCount A ≤ 1) :
    c = -2 ∨ c = 2 := by
  obtain ⟨k, hk⟩ := transfer_even p
  have bound := transfer_bound p few
  have ne := p.nonzero
  omega

end PortSupport
end
