/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring

/-! # Kernel-checked polynomial identities over fields of characteristic two -/

@[expose] public section

namespace Sept.Check
/-- The four nonnegative exponents encoding a monomial. -/
abbrev M := ℕ × ℕ × ℕ × ℕ
/-- A characteristic-two polynomial represented by a list of monomials. -/
abbrev P := List M
/-- Encode the exponent tuple in radix 32 for parity-bitset checking. -/
def idx (m : M) := m.1 + 32 * (m.2.1 + 32 * (m.2.2.1 + 32 * m.2.2.2))
/-- The bounded-digit condition ensuring that the monomial index can be decoded uniquely. -/
def small (m : M) : Bool := m.1 < 32 && m.2.1 < 32 && m.2.2.1 < 32
/-- Accumulate the parity bitset, with a tail-recursive traversal of monomials. -/
def maskFrom : ℕ → P → ℕ
  | n, [] => n
  | n, m :: p => maskFrom (n ^^^ 2 ^ idx m) p

/-- The parity bitset of a list of monomials. -/
def mask (p : P) : ℕ := maskFrom 0 p

theorem maskFrom_eq (p : P) (n : ℕ) : maskFrom n p = n ^^^ maskFrom 0 p := by
  induction p generalizing n with
  | nil => simp [maskFrom]
  | cons m p ih =>
    rw [maskFrom, maskFrom, Nat.zero_xor, ih (n ^^^ 2 ^ idx m), ih (2 ^ idx m), Nat.xor_assoc]

theorem mask_cons (m : M) (p : P) : mask (m :: p) = 2 ^ idx m ^^^ mask p := by
  change maskFrom 0 (m :: p) = 2 ^ idx m ^^^ maskFrom 0 p
  rw [maskFrom, Nat.zero_xor, maskFrom_eq]

/-- Add the exponent tuples of two monomials. -/
def plus (m n : M) : M :=
  (m.1 + n.1, m.2.1 + n.2.1, m.2.2.1 + n.2.2.1, m.2.2.2 + n.2.2.2)
/-- Multiply every monomial of a polynomial by the given monomial. -/
def shifted (m : M) (p : P) := p.map (plus m)
/-- The list of monomials representing the product of two polynomials. -/
def convolution : P → P → P
  | [], _ => []
  | m :: p, q => shifted m q ++ convolution p q

/-- The concatenation of all products in a polynomial-identity certificate. -/
def total : List (P × P) → P
  | [] => []
  | (p, q) :: t => convolution p q ++ total t

variable {E : Type} [Field E] [CharP E 2]
/-- Evaluate one monomial at the four field elements. -/
def mono (r s l u : E) (m : M) := r ^ m.1 * s ^ m.2.1 * l ^ m.2.2.1 * u ^ m.2.2.2
/-- Evaluate a characteristic-two polynomial as a sum of its monomial values. -/
def ev (r s l u : E) : P → E
  | [] => 0
  | m :: p => mono r s l u m + ev r s l u p

variable (r s l u : E)
omit [CharP E 2] in
theorem ev_append (p q : P) : ev r s l u (p ++ q) = ev r s l u p + ev r s l u q := by
  induction p with
  | nil => simp [ev]
  | cons m p ih => simp [ev, ih, add_assoc]

omit [CharP E 2] in
theorem ev_shift (m : M) (p : P) :
    ev r s l u (shifted m p) = mono r s l u m * ev r s l u p := by
  unfold shifted
  induction p with
  | nil => simp [ev]
  | cons n p ih =>
    rw [List.map_cons, ev, ih, ev, mul_add]
    simp only [mono, plus, pow_add]
    ring

omit [CharP E 2] in
theorem ev_mul (p q : P) :
    ev r s l u (convolution p q) = ev r s l u p * ev r s l u q := by
  induction p with
  | nil => simp [ev, convolution]
  | cons m p ih => rw [convolution, ev_append, ev_shift, ih, ev, add_mul]

/-- Decode a radix-32 monomial index back to its exponent tuple. -/
def decode (n : ℕ) : M := (n%32, n / 32%32, n / 1024%32, n / 32768)
theorem dec (m : M) (h : small m) : decode (idx m) = m := by
  rcases m with ⟨a, b, c, d⟩
  simp [small, decode, idx] at *
  omega

theorem xorbit (m n i : ℕ) (x : E) :
    (if (m ^^^ n).testBit i then x else 0) =
      (if m.testBit i then x else 0) + (if n.testBit i then x else 0) := by
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> simp; grind

theorem ev_mask (p : P) (h : p.all small) (t : Finset ℕ) (ht : ∀ m ∈ p, idx m ∈ t) :
    ev r s l u p = ∑ i ∈ t, if (mask p).testBit i then mono r s l u (decode i) else 0 := by
  induction p with
  | nil => simp [ev, mask, maskFrom]
  | cons m p ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [ev, mask_cons]
    simp_rw [xorbit]
    rw [Finset.sum_add_distrib, ih h2 (fun n hn ↦ ht n (List.mem_cons_of_mem _ hn))]
    congr 1
    simp [Nat.testBit_two_pow, Finset.sum_ite_eq, ht m (by simp), dec m h1]

theorem ev_zero (p : P) (h : p.all small) (hm : mask p = 0) : ev r s l u p = 0 := by
  rw [ev_mask r s l u p h (p.map idx).toFinset
    (by intro m h; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, h, rfl⟩)), hm]
  simp

theorem check (p : P) (t : List (P × P))
    (h : ∀ q ∈ t, ev r s l u q.2 = 0)
    (test : (p ++ total t).all small && (mask (p ++ total t) == 0)) :
    ev r s l u p = 0 := by
  have H : ev r s l u (total t) = 0 := by
    clear test
    induction t with
    | nil => rfl
    | cons hd t ih =>
      rcases hd with ⟨s₁, s₂⟩
      rw [total, ev_append, ev_mul, h (s₁, s₂) (by simp), mul_zero, zero_add]
      exact ih (fun q hq ↦ h q (by simp [hq]))
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  simpa only [ev_append, H, add_zero] using ev_zero r s l u _ test.1 test.2

end Sept.Check
