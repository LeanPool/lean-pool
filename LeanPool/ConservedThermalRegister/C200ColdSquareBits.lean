/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdProjectBits

/-! # Restoring Gaussian exponential scale on genuine fixed-width bit tapes
Every iteration calls the native schoolbook multiplier and, for the upper endpoint,
a fixed-width addition. Division by the power-of-two grid denominator is just dropping
g low bits. There is no intermediate large-integer square in this program. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- Gate-charged current endpoint. -/
structure EndpointWord where
  /-- The little-endian bit word emitted by the endpoint circuit. -/
  bits : List Bool
  /-- The cost charged by the endpoint circuit. -/
  pay : ℕ
/-- If a word represents m then dropping the g least significant bits represents m/2^g. -/
theorem drop_quot (a : List Bool) (g : ℕ) : value (a.drop g) = value a / 2 ^ g :=
  by
  have eq := split_value a g; have low := value_fits (a.take g)
  have len : (a.take g).length ≤ g := by simp
  have st := low.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) len)
  conv_rhs => rw [eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt st, zero_add]
/-- Implement one directed square; upper trajectory adds a g-bit all-ones correction.
The fixed-width mask drops only redundant high zeroes on valid grid inputs. -/
def squarer (g : ℕ) (up : Bool) (s : EndpointWord) : EndpointWord :=
  let p := times s.bits s.bits
  if up then
    let t := plus p.1 (List.replicate g true) false
    ⟨(t.1.drop g).take (g + 1), s.pay + p.2 + t.2 + 5 * (g + 2)⟩
  else ⟨(p.1.drop g).take (g + 1), s.pay + p.2 + 3 * (g + 2)⟩
private theorem ones (g : ℕ) : value (List.replicate g true) + 1 = 2 ^ g := by
  induction g with
  | zero => simp [value]
  | succ g ih => simp only [List.replicate_succ, value, Bool.toNat_true, pow_succ]; omega
/-- One generous polynomial in g bounds either branch, including bit movements, not just
field operations. -/
def squarePay (g : ℕ) : ℕ :=
  (g + 1) * (18 * (g + 1) + 1) + 18 * (g + 1) + 5 * (g + 2)
private theorem upper_no_clip {a S : ℕ} (p : 0 < S) (h : a ≤ S) : (a * a + S - 1) / S ≤ S :=
  by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul p, Nat.succ_mul]
  have := Nat.mul_le_mul h h; omega
/-- Correctness, fixed-space invariant and polynomial gate bound for a single step. -/
theorem squarer_ok {g : ℕ} {z : EndpointWord} (w : z.bits.length ≤ g + 1)
    (h : value z.bits ≤ 2 ^ g) (up : Bool) :
    let out := squarer g up z
    value out.bits = (if up then squareUp (2 ^ g) else squareLow (2 ^ g)) (value z.bits) ∧
      out.bits.length ≤ g + 1 ∧ out.pay ≤ z.pay + squarePay g :=
  by
  let S := 2 ^ g; let p := times z.bits z.bits
  obtain ⟨pv, pl⟩ := times_value_width z.bits z.bits
  change value p.1 = value z.bits * value z.bits at pv
  change p.1.length ≤ z.bits.length + 2 * z.bits.length at pl
  have pg : p.2 ≤ (g + 1) * (18 * (g + 1) + 1) := by
    refine (times_gates ..).trans (Nat.mul_le_mul w ?_); omega
  have sp : 0 < S := by unfold S; positivity
  have big : S < 2 ^ (g + 1) := by
    dsimp [S]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  cases up
  · change value ((p.1.drop g).take (g + 1)) = _ ∧ _ ∧ _
    have b : (value z.bits * value z.bits) / S ≤ S :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul h h)
    rw [mask_value, drop_quot, pv, Nat.mod_eq_of_lt (b.trans_lt big)]
    refine ⟨rfl, ?_, ?_⟩
    · simp [squarer]
    · change z.pay + p.2 + 3 * (g + 2) ≤ _
      unfold squarePay
      omega
  · let v := plus p.1 (List.replicate g true) false
    obtain ⟨vv, _, vg⟩ := plus_spec p.1 (List.replicate g true) false
    change value v.1 = value p.1 + value (List.replicate g true) + 0 at vv
    have o := ones g
    have eq : value v.1 = value z.bits * value z.bits + S - 1 := by
      rw [vv, pv]; dsimp [S]
      omega
    have b := upper_no_clip sp h
    change value ((v.1.drop g).take (g + 1)) = _ ∧ _ ∧ _
    rw [mask_value, drop_quot, eq, Nat.mod_eq_of_lt (b.trans_lt big)]
    refine ⟨(min_eq_right b).symm, by simp [squarer], ?_⟩
    change z.pay + p.2 + v.2 + 5 * (g + 2) ≤ z.pay + squarePay g
    have vg' : v.2 ≤ 18 * (g + 1) := by
      rw [show v.2 = _ from vg, List.length_replicate]
      omega
    dsimp [squarePay]; omega
/-- Literal iteration of bounded tape squares. -/
def restoreTape (g : ℕ) (up : Bool) (k : ℕ) (z : EndpointWord) : EndpointWord :=
  (squarer g up)^[k] z
/-- Iterated exponent restoration costs O(k(g+1)^2) gates, rather than allowing the
width to double k times or assuming a scalar exponentiation instruction. -/
theorem restoreTape_ok {g : ℕ} {z : EndpointWord} (w : z.bits.length ≤ g + 1)
    (h : value z.bits ≤ 2 ^ g) (up : Bool) (k : ℕ) :
    let out := restoreTape g up k z
    value out.bits = (if up then squareUp (2 ^ g) else squareLow (2 ^ g))^[k] (value z.bits) ∧
      out.bits.length ≤ g + 1 ∧ value out.bits ≤ 2 ^ g ∧ out.pay ≤ z.pay + k * squarePay g :=
  by
  induction k with
  | zero => exact ⟨rfl, w, h, by simp [restoreTape]⟩
  | succ k ih =>
    obtain ⟨ihv, ihl, ihb, ihc⟩ := ih
    let prev := restoreTape g up k z
    obtain ⟨v, l, c⟩ := squarer_ok ihl ihb up
    change
      value (squarer g up prev).bits =
        (if up then squareUp (2 ^ g) else squareLow (2 ^ g)) (value prev.bits) at v
    have last : value (squarer g up prev).bits ≤ 2 ^ g :=
      by
      rw [v]; cases up
      · exact Nat.div_le_of_le_mul (Nat.mul_le_mul ihb ihb)
      · exact min_le_left ..
    have step : restoreTape g up (k + 1) z = squarer g up prev :=
      Function.iterate_succ_apply' ..
    rw [step]; dsimp only
    refine ⟨?_, l, last, ?_⟩
    · rw [Function.iterate_succ_apply', v, show value prev.bits = _ from ihv]
    · exact c.trans (by rw [Nat.succ_mul]; omega)
end C200.Coding.InnerBits
