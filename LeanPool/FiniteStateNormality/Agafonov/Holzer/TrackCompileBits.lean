/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.TrackCompileCore
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Bitwise

/-!
# Compiling numeric track machines: bit rows and sweep arithmetic

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  Registers of a
numeric track machine are written as lists of bit rows, least significant
row first; this module proves the carry, borrow, zero-test and copy identities
for a sweep over the rows.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

variable {F Λ : Type} [DecidableEq F]

/-- Holzer, Theorem 6: rows in least-significant-first order.
Recursion by width keeps the arithmetic independent of tape addresses. -/
def trackRows (v : ℕ) (reg : F → ℕ) : List (F → Bool) :=
  match v with
  | 0 => []
  | v + 1 => (fun t => (reg t).testBit 0) ::
      trackRows v (fun t => reg t / 2)

/-- Decode the bit column belonging to a given register track. -/
def trackRowValue (t : F) : List (F → Bool) → ℕ
  | [] => 0
  | b :: bs => (b t).toNat + 2 * trackRowValue t bs

omit [DecidableEq F] in
theorem trackRows_length (v : ℕ) (reg : F → ℕ) :
    (trackRows v reg).length = v := by
  induction v generalizing reg with
  | zero => rfl
  | succ v ih => simp [trackRows, ih]

omit [DecidableEq F] in
theorem trackRowValue_bound (t : F) (bs : List (F → Bool)) :
    trackRowValue t bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [trackRowValue]
  | cons b bs ih =>
      have hb := Bool.toNat_le (b t)
      simp only [trackRowValue, List.length_cons, Nat.pow_succ]
      omega

omit [DecidableEq F] in
theorem trackRows_value (v : ℕ) (reg : F → ℕ)
    (hr : ∀ t, reg t < 2 ^ v) (t : F) :
    trackRowValue t (trackRows v reg) = reg t := by
  induction v generalizing reg with
  | zero =>
      have h := hr t
      change reg t < 1 at h
      change 0 = reg t
      omega
  | succ v ih =>
      have hh (u : F) : reg u / 2 < 2 ^ v := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).mpr
        exact hr u
      change ((reg t).testBit 0).toNat +
        2 * trackRowValue t (trackRows v (fun u => reg u / 2)) = reg t
      rw [ih _ hh]
      simp only [Nat.toNat_testBit, Nat.pow_zero, Nat.div_one]
      exact Nat.mod_add_div _ _

omit [DecidableEq F] in
theorem trackRows_roundtrip (bs : List (F → Bool)) :
    trackRows bs.length (fun t => trackRowValue t bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have hlow (t : F) : (trackRowValue t (b :: bs)).testBit 0 = b t := by
        rw [Nat.testBit_zero]
        change decide (((b t).toNat + 2 * trackRowValue t bs) % 2 = 1) = b t
        cases h : b t <;> simp only [Bool.toNat_false, Bool.toNat_true]
        · apply decide_eq_false
          omega
        · apply decide_eq_true
          omega
      have hhigh (t : F) :
          trackRowValue t (b :: bs) / 2 = trackRowValue t bs := by
        change ((b t).toNat + 2 * trackRowValue t bs) / 2 = trackRowValue t bs
        have hb := Bool.toNat_le (b t)
        omega
      change (fun t => (trackRowValue t (b :: bs)).testBit 0) ::
        trackRows bs.length (fun t => trackRowValue t (b :: bs) / 2) = b :: bs
      rw [show (fun t => (trackRowValue t (b :: bs)).testBit 0) = b from funext hlow,
        show (fun t => trackRowValue t (b :: bs) / 2) =
          (fun t => trackRowValue t bs) from funext hhigh, ih]

omit [DecidableEq F] in
theorem trackRowValue_append (t : F) (bs cs : List (F → Bool)) :
    trackRowValue t (bs ++ cs) =
      trackRowValue t bs + 2 ^ bs.length * trackRowValue t cs := by
  induction bs with
  | nil => simp [trackRowValue]
  | cons b bs ih =>
      simp only [List.cons_append, trackRowValue, ih, List.length_cons, Nat.pow_succ]
      ring

/-- The abstract fold performed by one forward row sweep. -/
def trackScanRows (op : TrackOp F Λ) :
    Bool → List (F → Bool) → Bool × List (F → Bool)
  | a, [] => (a, [])
  | a, b :: bs =>
      let r := trackRowStep op a b
      let z := trackScanRows op r.1 bs
      (z.1, r.2 :: z.2)

theorem trackScanRows_length (op : TrackOp F Λ) (a : Bool) (bs : List (F → Bool)) :
    (trackScanRows op a bs).2.length = bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      change (trackScanRows op (trackRowStep op a b).1 bs).2.length + 1 =
        bs.length + 1
      rw [ih]

theorem trackScanRows_preserve (op : TrackOp F Λ) (t : F)
    (h : ∀ a b, (trackRowStep op a b).2 t = b t)
    (a : Bool) (bs : List (F → Bool)) :
    trackRowValue t (trackScanRows op a bs).2 = trackRowValue t bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      change ((trackRowStep op a b).2 t).toNat +
        2 * trackRowValue t (trackScanRows op (trackRowStep op a b).1 bs).2 =
          (b t).toNat + 2 * trackRowValue t bs
      rw [h, ih]

theorem trackScanRows_identity (op : TrackOp F Λ)
    (h : ∀ a b, (trackRowStep op a b).2 = b)
    (a : Bool) (bs : List (F → Bool)) :
    (trackScanRows op a bs).2 = bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      change (trackRowStep op a b).2 ::
        (trackScanRows op (trackRowStep op a b).1 bs).2 = b :: bs
      rw [h, ih]

private theorem track_bit_inc (b a : Bool) :
    (b ^^ a).toNat + 2 * (b && a).toNat = b.toNat + a.toNat := by
  cases b <;> cases a <;> decide

private theorem track_bit_dec (b a : Bool) :
    (b ^^ a).toNat + a.toNat = b.toNat + 2 * (!b && a).toNat := by
  cases b <;> cases a <;> decide

/-- The carry equation includes the incoming bit, so it is stable
under induction over the unprocessed suffix. -/
theorem trackScan_inc_balance (t : F) (next : Bool → Λ) (a : Bool)
    (bs : List (F → Bool)) :
    trackRowValue t (trackScanRows (.inc t next) a bs).2 +
      2 ^ bs.length * (trackScanRows (.inc t next) a bs).1.toNat =
      trackRowValue t bs + a.toNat := by
  induction bs generalizing a with
  | nil => simp [trackRowValue, trackScanRows]
  | cons b bs ih =>
      let z := trackScanRows (.inc t next) (b t && a) bs
      have hz : trackRowValue t z.2 + 2 ^ bs.length * z.1.toNat =
          trackRowValue t bs + (b t && a).toNat := ih (b t && a)
      change ((Function.update b t (b t ^^ a) t).toNat +
        2 * trackRowValue t z.2) + 2 ^ (bs.length + 1) * z.1.toNat =
          (b t).toNat + 2 * trackRowValue t bs + a.toNat
      rw [Function.update_self]
      have hm : (2 : ℕ) ^ (bs.length + 1) * z.1.toNat =
          2 * (2 ^ bs.length * z.1.toNat) := by
        rw [Nat.pow_succ]
        ring
      rw [hm]
      have hb := track_bit_inc (b t) a
      omega

/-- Natural-number version of the borrow equation (no truncated
subtraction in the invariant). -/
theorem trackScan_dec_balance (t : F) (next : Bool → Λ) (a : Bool)
    (bs : List (F → Bool)) :
    trackRowValue t (trackScanRows (.dec t next) a bs).2 + a.toNat =
      trackRowValue t bs +
        2 ^ bs.length * (trackScanRows (.dec t next) a bs).1.toNat := by
  induction bs generalizing a with
  | nil => simp [trackRowValue, trackScanRows]
  | cons b bs ih =>
      let z := trackScanRows (.dec t next) (!b t && a) bs
      have hz : trackRowValue t z.2 + (!b t && a).toNat =
          trackRowValue t bs + 2 ^ bs.length * z.1.toNat := ih (!b t && a)
      change (Function.update b t (b t ^^ a) t).toNat +
        2 * trackRowValue t z.2 + a.toNat =
          (b t).toNat + 2 * trackRowValue t bs + 2 ^ (bs.length + 1) * z.1.toNat
      rw [Function.update_self]
      have hm : (2 : ℕ) ^ (bs.length + 1) * z.1.toNat =
          2 * (2 ^ bs.length * z.1.toNat) := by
        rw [Nat.pow_succ]
        ring
      rw [hm]
      have hb := track_bit_dec (b t) a
      omega

theorem trackScan_inc_result (t : F) (next : Bool → Λ)
    (bs : List (F → Bool)) :
    (trackScanRows (.inc t next) true bs).1 =
      decide (trackRowValue t bs + 1 = 2 ^ bs.length) ∧
    trackRowValue t (trackScanRows (.inc t next) true bs).2 =
      (trackRowValue t bs + 1) % 2 ^ bs.length := by
  let z := trackScanRows (.inc t next) true bs
  let x := trackRowValue t bs
  let y := trackRowValue t z.2
  let M : ℕ := 2 ^ bs.length
  change z.1 = decide (x + 1 = M) ∧ y = (x + 1) % M
  have hx : x < M := trackRowValue_bound t bs
  have hy : y < M := by
    have h := trackRowValue_bound t z.2
    change y < 2 ^ z.2.length at h
    rw [show z.2.length = bs.length from trackScanRows_length _ _ _] at h
    exact h
  have he : y + M * z.1.toNat = x + 1 := trackScan_inc_balance t next true bs
  cases hz : z.1 with
  | false =>
      simp only [hz, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at he
      have hlt : x + 1 < M := by omega
      refine ⟨?_, ?_⟩
      · exact (decide_eq_false (Nat.ne_of_lt hlt)).symm
      · rw [Nat.mod_eq_of_lt hlt]
        exact he
  | true =>
      simp only [hz, Bool.toNat_true, Nat.mul_one] at he
      have hEq : x + 1 = M := by omega
      refine ⟨?_, ?_⟩
      · exact (decide_eq_true hEq).symm
      · rw [hEq, Nat.mod_self]
        omega

theorem trackScan_dec_result (t : F) (next : Bool → Λ)
    (bs : List (F → Bool)) :
    (trackScanRows (.dec t next) true bs).1 =
      decide (trackRowValue t bs = 0) ∧
    trackRowValue t (trackScanRows (.dec t next) true bs).2 =
      (trackRowValue t bs + (2 ^ bs.length - 1)) % 2 ^ bs.length := by
  let z := trackScanRows (.dec t next) true bs
  let x := trackRowValue t bs
  let y := trackRowValue t z.2
  let M : ℕ := 2 ^ bs.length
  change z.1 = decide (x = 0) ∧ y = (x + (M - 1)) % M
  have hx : x < M := trackRowValue_bound t bs
  have hy : y < M := by
    have h := trackRowValue_bound t z.2
    change y < 2 ^ z.2.length at h
    rw [show z.2.length = bs.length from trackScanRows_length _ _ _] at h
    exact h
  have hM : 0 < M := Nat.two_pow_pos _
  have he : y + 1 = x + M * z.1.toNat := trackScan_dec_balance t next true bs
  cases hz : z.1 with
  | false =>
      simp only [hz, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at he
      have hn : x ≠ 0 := by omega
      refine ⟨?_, ?_⟩
      · exact (decide_eq_false hn).symm
      · have hEq : x + (M - 1) = y + M := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  | true =>
      simp only [hz, Bool.toNat_true, Nat.mul_one] at he
      have hEq : x = 0 := by omega
      have hyEq : y = M - 1 := by omega
      refine ⟨?_, ?_⟩
      · exact (decide_eq_true hEq).symm
      · rw [hEq, Nat.zero_add, ← hyEq, Nat.mod_eq_of_lt hy]

theorem trackScan_zero_result (t : F) (next : Bool → Λ)
    (a : Bool) (bs : List (F → Bool)) :
    (trackScanRows (.isZero t next) a bs).1 =
      (a && decide (trackRowValue t bs = 0)) := by
  induction bs generalizing a with
  | nil => simp [trackRowValue, trackScanRows]
  | cons b bs ih =>
      change (trackScanRows (.isZero t next) (a && !b t) bs).1 =
        (a && decide ((b t).toNat + 2 * trackRowValue t bs = 0))
      rw [ih]
      cases h : b t <;> cases a <;> simp

theorem trackScan_copy_result (s t : F) (next : Λ) (a : Bool)
    (bs : List (F → Bool)) :
    trackRowValue t (trackScanRows (.copy s t next) a bs).2 =
      trackRowValue s bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      change (Function.update b t (b s) t).toNat +
        2 * trackRowValue t (trackScanRows (.copy s t next) a bs).2 =
          (b s).toNat + 2 * trackRowValue s bs
      rw [Function.update_self, ih]

omit [DecidableEq F] in
/-- The arithmetic results are converted to a row-list equality
using uniqueness of the fixed-width binary representation. -/
theorem trackRows_eq_of_values (bs cs : List (F → Bool))
    (hl : bs.length = cs.length)
    (hv : ∀ t, trackRowValue t bs = trackRowValue t cs) :
    bs = cs := by
  have he : (fun t => trackRowValue t bs) = (fun t => trackRowValue t cs) :=
    funext hv
  calc
    bs = trackRows bs.length (fun t => trackRowValue t bs) :=
      (trackRows_roundtrip bs).symm
    _ = trackRows cs.length (fun t => trackRowValue t cs) := by rw [hl, he]
    _ = cs := trackRows_roundtrip cs

omit [DecidableEq F] in
theorem trackRows_testBit (v : ℕ) (reg : F → ℕ) (j : ℕ)
    (hj : j < v) :
    ∃ b, (trackRows v reg)[j]? = some b ∧ ∀ t, b t = (reg t).testBit j := by
  induction v generalizing reg j with
  | zero => omega
  | succ v ih =>
      cases j with
      | zero => exact ⟨_, rfl, fun _ => rfl⟩
      | succ j =>
          obtain ⟨b, hb, ht⟩ := ih (fun t => reg t / 2) j (by omega)
          refine ⟨b, hb, fun t => ?_⟩
          rw [Nat.testBit_succ]
          exact ht t


end Agafonov.Holzer.Logspace
