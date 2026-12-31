/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

public section

/-!
# Integral endpoint tests for rational data in the moving-modulus recurrence

This file uses only Std. The weights are natural numbers. The two unknown endpoint values
and the shift are integers. All finite checks are proved in Lean without assuming any
output from Python.

* `terminalAtOrigin` covers all bounded initial pairs for `(Q,s) = (24,24)` and `(5,20)`.
  We combine rowwise congruence checks. Each closed decision covers at most 25 pairs.
* `normalizedImpossible` checks just three normalized initial pairs for every integer
  shift. This argument is independent of the full table. For this result alone one can
  close the namespace after `end Normalized` and omit the section `Full`.
* CarryDescent handles denominator descent. CarryBridge connects the argument to the
  original sequence.
-/

namespace CarryEnd

/-- Consecutive Fibonacci numbers `(F_n, F_{n+1})`, starting with `F_0 = 0` and `F_1 = 1`. -/
@[expose] def fibPair : Nat → Nat × Nat :=
  Nat.rec (motive := fun _n => Nat × Nat) (0,1)
    (fun _n p => (p.2, p.1 + p.2))

/-- The least nonnegative residue in closed form, used with both x and y below Q. -/
@[expose] def residue (Q x y : Nat) : Nat → Nat
  | 0 => x
  | n + 1 =>
    let p := fibPair n
    (p.1 * x + p.2 * y) % Q

/-- The carry into position j + 2 in the recurrence of residues modulo Q. -/
@[expose] def carry (Q x y j : Nat) : Nat :=
  (residue Q x y j + residue Q x y (j + 1)) / Q

/--
Sum the first `count` weighted carries. We use `count = s` and d equal to 0 or 1.
For `0 ≤ j < s`, the Fibonacci index `s - 1 - j + d` equals `s + 1 - (j + 2) + d`.
-/
@[expose] def weighted (Q s x y d : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    weighted Q s x y d j +
      (j + 2) * carry Q x y j * (fibPair (s - 1 - j + d)).1

/--
The weight vector w. Computing its coordinates separately lets the first congruence
rule out a pair without evaluating the second coordinate.
-/
@[expose] def weight (Q s x y : Nat) : Nat × Nat :=
  ((s / Q) * x + weighted Q s x y 0 s,
   (s / Q) * y + weighted Q s x y 1 s)

/-!
The endpoint equation is `A (u,v)ᵀ = w + k (A/Q) (x,y)ᵀ`, where `A = P^s - I`.
The integer k shifts the origin. The integers u and v give the two endpoint values.
The slope data enter through x and y.
-/

/-- The two shifted endpoint equations for `Q = 24` and `s = 24`. -/
@[expose] def boundary24 (x y : Nat) (k u v : Int) : Prop :=
  28656 * u + 46368 * v =
      Int.ofNat (weight 24 24 x y).1 + k * (1194 * Int.ofNat x + 1932 * Int.ofNat y) ∧
  46368 * u + 75024 * v =
      Int.ofNat (weight 24 24 x y).2 + k * (1932 * Int.ofNat x + 3126 * Int.ofNat y)

/-- The two shifted endpoint equations for `Q = 5` and `s = 20`. -/
@[expose] def boundary5 (x y : Nat) (k u v : Int) : Prop :=
  4180 * u + 6765 * v =
      Int.ofNat (weight 5 20 x y).1 + k * (836 * Int.ofNat x + 1353 * Int.ofNat y) ∧
  6765 * u + 10945 * v =
      Int.ofNat (weight 5 20 x y).2 + k * (1353 * Int.ofNat x + 2189 * Int.ofNat y)

section Normalized

theorem weight67 : weight 24 24 6 7 = (104460, 169020) := by decide
theorem weight181 : weight 24 24 18 1 = (118788, 192204) := by decide
theorem weight01 : weight 5 20 0 1 = (8303, 13434) := by decide

/-- Both normalized pairs with denominator 24 give this obstruction modulo 9. -/
theorem obstruction9 (k : Int) :
    (6 + 6 * k) % 9 ≠ 0 ∨ (3 * k) % 9 ≠ 0 := by
  omega

/--
Subtract the first equation from twice the second. The left side and the shift term
are divisible by 9, while the constant term has remainder 3.
-/
theorem reject67 (k u v : Int) (h : boundary24 6 7 k u v) : False := by
  unfold boundary24 at h
  rw [weight67] at h
  change 28656 * u + 46368 * v = 104460 + k * 20688 ∧
         46368 * u + 75024 * v = 169020 + k * 33474 at h
  have e : 64080 * u + 103680 * v = 233580 + 46260 * k := by omega
  clear h
  omega

theorem reject181 (k u v : Int) (h : boundary24 18 1 k u v) : False := by
  unfold boundary24 at h
  rw [weight181] at h
  change 28656 * u + 46368 * v = 118788 + k * 23424 ∧
         46368 * u + 75024 * v = 192204 + k * 37902 at h
  have e : 64080 * u + 103680 * v = 265620 + 52380 * k := by omega
  clear h
  omega

/-- Modulo 11 the first weight has remainder 9 and the shift term vanishes. -/
theorem reject01 (k u v : Int) (h : boundary5 0 1 k u v) : False := by
  unfold boundary5 at h
  rw [weight01] at h
  change 4180 * u + 6765 * v = 8303 + k * 1353 ∧
         6765 * u + 10945 * v = 13434 + k * 2189 at h
  omega

/--
This rules out every nonzero terminal case once a separate argument reduces each
such case to one of these three normalized initial pairs.
-/
theorem normalizedImpossible (k u v : Int) :
    ¬ (boundary24 6 7 k u v ∨ boundary24 18 1 k u v ∨ boundary5 0 1 k u v) := by
  intro h
  rcases h with h | h | h
  · exact reject67 k u v h
  · exact reject181 k u v h
  · exact reject01 k u v h

end Normalized

section Full

/-- Test only the necessary congruences, starting with the first coordinate. -/
private def good (Q s R x y : Nat) : Bool :=
  decide ((weight Q s x y).1 % R = 0 →
          (weight Q s x y).2 % R = 0 → x = 0 ∧ y = 0)

private def allLT (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allLT p n && p n

private theorem extendLT {p : Nat → Bool} {n : Nat}
    (h : allLT p n = true) (a : p n = true) : allLT p (n + 1) = true := by
  simp [allLT, h, a]

private theorem below {p : Nat → Bool} (n : Nat) :
    allLT p n = true → ∀ i : Nat, i < n → p i = true := by
  induction n with
  | zero =>
    intro _ i hi
    omega
  | succ n ih =>
    intro h i hi
    simp [allLT] at h
    by_cases e : i = n
    · subst i
      exact h.2
    · exact ih h.1 i (by omega)

private def row24 (x : Nat) : Bool := allLT (good 24 24 24 x) 24
private def row5 (x : Nat) : Bool := allLT (good 5 20 55 x) 5

/- Reduce one row at a time so that no single kernel check covers all 576 pairs.
   The suffix NN in rows24_NN counts the rows already checked, with 0 ≤ x < NN. -/
private theorem rows24_00 : allLT row24 0 = true := rfl
private theorem rows24_01 : allLT row24 1 = true :=
  extendLT rows24_00 (by decide)
private theorem rows24_02 : allLT row24 2 = true :=
  extendLT rows24_01 (by decide)
private theorem rows24_03 : allLT row24 3 = true :=
  extendLT rows24_02 (by decide)
private theorem rows24_04 : allLT row24 4 = true :=
  extendLT rows24_03 (by decide)
private theorem rows24_05 : allLT row24 5 = true :=
  extendLT rows24_04 (by decide)
private theorem rows24_06 : allLT row24 6 = true :=
  extendLT rows24_05 (by decide)
private theorem rows24_07 : allLT row24 7 = true :=
  extendLT rows24_06 (by decide)
private theorem rows24_08 : allLT row24 8 = true :=
  extendLT rows24_07 (by decide)
private theorem rows24_09 : allLT row24 9 = true :=
  extendLT rows24_08 (by decide)
private theorem rows24_10 : allLT row24 10 = true :=
  extendLT rows24_09 (by decide)
private theorem rows24_11 : allLT row24 11 = true :=
  extendLT rows24_10 (by decide)
private theorem rows24_12 : allLT row24 12 = true :=
  extendLT rows24_11 (by decide)
private theorem rows24_13 : allLT row24 13 = true :=
  extendLT rows24_12 (by decide)
private theorem rows24_14 : allLT row24 14 = true :=
  extendLT rows24_13 (by decide)
private theorem rows24_15 : allLT row24 15 = true :=
  extendLT rows24_14 (by decide)
private theorem rows24_16 : allLT row24 16 = true :=
  extendLT rows24_15 (by decide)
private theorem rows24_17 : allLT row24 17 = true :=
  extendLT rows24_16 (by decide)
private theorem rows24_18 : allLT row24 18 = true :=
  extendLT rows24_17 (by decide)
private theorem rows24_19 : allLT row24 19 = true :=
  extendLT rows24_18 (by decide)
private theorem rows24_20 : allLT row24 20 = true :=
  extendLT rows24_19 (by decide)
private theorem rows24_21 : allLT row24 21 = true :=
  extendLT rows24_20 (by decide)
private theorem rows24_22 : allLT row24 22 = true :=
  extendLT rows24_21 (by decide)
private theorem rows24_23 : allLT row24 23 = true :=
  extendLT rows24_22 (by decide)
private theorem rows24_24 : allLT row24 24 = true :=
  extendLT rows24_23 (by decide)

private theorem rows5 : allLT row5 5 = true := by decide

theorem modular24 (x y : Nat) (hx : x < 24) (hy : y < 24) :
    (weight 24 24 x y).1 % 24 = 0 →
    (weight 24 24 x y).2 % 24 = 0 → x = 0 ∧ y = 0 := by
  have hrow : row24 x = true := below 24 rows24_24 x hx
  have h : good 24 24 24 x y = true :=
    below (p := good 24 24 24 x) 24 hrow y hy
  unfold good at h
  exact of_decide_eq_true h

theorem modular5 (x y : Nat) (hx : x < 5) (hy : y < 5) :
    (weight 5 20 x y).1 % 55 = 0 →
    (weight 5 20 x y).2 % 55 = 0 → x = 0 ∧ y = 0 := by
  have hrow : row5 x = true := below 5 rows5 x hx
  have h : good 5 20 55 x y = true :=
    below (p := good 5 20 55 x) 5 hrow y hy
  unfold good at h
  exact of_decide_eq_true h

/- Separate natural remainders from the integer endpoint equations so that omega
   need not expand the weights. -/
private theorem multiple24 (z : Nat) (m : Int) (h : Int.ofNat z = 24 * m) :
    z % 24 = 0 := by
  change (z : Int) = 24 * m at h
  omega

private theorem multiple55 (z : Nat) (m : Int) (h : Int.ofNat z = 55 * m) :
    z % 55 = 0 := by
  change (z : Int) = 55 * m at h
  omega

private theorem residues24 (a b : Nat) (u v : Int)
    (ha : 28656 * u + 46368 * v = Int.ofNat a)
    (hb : 46368 * u + 75024 * v = Int.ofNat b) :
    a % 24 = 0 ∧ b % 24 = 0 := by
  constructor
  · exact multiple24 a (1194 * u + 1932 * v) (by omega)
  · exact multiple24 b (1932 * u + 3126 * v) (by omega)

private theorem residues5 (a b : Nat) (u v : Int)
    (ha : 4180 * u + 6765 * v = Int.ofNat a)
    (hb : 6765 * u + 10945 * v = Int.ofNat b) :
    a % 55 = 0 ∧ b % 55 = 0 := by
  constructor
  · exact multiple55 a (76 * u + 123 * v) (by omega)
  · exact multiple55 b (123 * u + 199 * v) (by omega)

theorem terminal24 (x y : Nat) (u v : Int) (hx : x < 24) (hy : y < 24)
    (h : boundary24 x y 0 u v) : x = 0 ∧ y = 0 := by
  unfold boundary24 at h
  simp only [Int.zero_mul, Int.add_zero] at h
  have r := residues24 _ _ u v h.1 h.2
  exact modular24 x y hx hy r.1 r.2

theorem terminal5 (x y : Nat) (u v : Int) (hx : x < 5) (hy : y < 5)
    (h : boundary5 x y 0 u v) : x = 0 ∧ y = 0 := by
  unfold boundary5 at h
  simp only [Int.zero_mul, Int.add_zero] at h
  have r := residues5 _ _ u v h.1 h.2
  exact modular5 x y hx hy r.1 r.2

/-- At shift zero the complete endpoint test requires no prior orbit normalization. -/
theorem terminalAtOrigin (x y : Nat) (u v : Int)
    (h : (x < 24 ∧ y < 24 ∧ boundary24 x y 0 u v) ∨
         (x < 5 ∧ y < 5 ∧ boundary5 x y 0 u v)) :
    x = 0 ∧ y = 0 := by
  rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
  · exact terminal24 x y u v hx hy h
  · exact terminal5 x y u v hx hy h

end Full

end CarryEnd
