/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200MeteredBuild

/-! # Cost of the actual inner traversals in original-depth coordinates -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k R m : ℕ} {X : Type*} [Fintype X]

/-- One scalar aggregate of the recorded integer-operation counters. -/
def Counts.total (c : Counts) : ℕ :=
  c.mac + c.cap + c.rank + c.carry + c.rival + c.greedy + c.expurgate

/-- Uniform center-lookup bound, including a possibly empty code. -/
theorem bookOps_le (N j : ℕ) : bookOps N j ≤ (N + 1) * j ^ 2 := by
  cases j with
  | zero => simp [bookOps]
  | succ j =>
    rw [book_ops_exact, pow_two, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ (Nat.le_succ j)

/-- A genuine polynomial expression in native depth d for fixed model and
coding constants. Xmax bounds the tabulated finite one-site digit alphabet;
it is not the population of raw micro-histories. -/
def nativeBudget (M d k R num Xmax : ℕ) : ℕ :=
  let N := (2 * (d + 1)) ^ M
  let S := (2 * (d + 1)) ^ (M * (k + 1))
  N * (R * (S * Xmax)) + num * N + S * (N ^ 2 + N) + S * ((k + 1) * (2 * d ^ 2 + 1) ^ 2) +
        N * S ^ 3 +
      (N + 1) * (2 * N) ^ 2 +
    (N + (2 * N) ^ 2)

/-- Original logarithmic geometry and quadratic physical carry radius directly
bound all seven counters of the concrete constructor, with no per-block oracle. -/
theorem native_counts_depth (M d num den Xmax w : ℕ) (hw : w ≤ geom M d)
    (hx : Fintype.card X ≤ Xmax) (a : Fin R → X → ℕ) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (g₁ g₂ : G (geom M d)) :
    let out := measuredBuild (geom M d) k (2 ^ w) a e blank read num den (d ^ 2) g₁ g₂
    out.2.total ≤ nativeBudget M d k R num Xmax :=
  by
  intro out
  let L := geom M d
  let N := (2 * (d + 1)) ^ M
  let S := (2 * (d + 1)) ^ (M * (k + 1))
  have nbound : 2 ^ L ≤ N := by simpa [N, L, nativeAlphabet] using full_state_bound M d 0
  have lbound : L ≤ N := (Nat.lt_two_pow_self.le).trans nbound
  have sbound : (nativeAlphabet L k).size ≤ S := full_state_bound M d k
  have wbound : 2 ^ w ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans nbound
  obtain ⟨mac, cap, rank, carry, rival, greedy, expurgate⟩ :=
    measuredBuild_counts (m := 2 ^ w) a e blank read num den (d ^ 2) g₁ g₂
  change out.2.mac = _ at mac
  change out.2.cap ≤ _ at cap
  change out.2.rank ≤ _ at rank
  change out.2.carry = _ at carry
  change out.2.rival ≤ _ at rival
  change out.2.greedy = _ at greedy
  change out.2.expurgate = _ at expurgate
  have b1 : out.2.mac ≤ N * (R * (S * Xmax)) := mac.le.trans (by gcongr)
  have b2 : out.2.cap ≤ num * N := cap.trans (by gcongr)
  have b3 : out.2.rank ≤ S * (N ^ 2 + N) := rank.trans (by gcongr)
  have b4 : out.2.carry ≤ S * ((k + 1) * (2 * d ^ 2 + 1) ^ 2) := carry.le.trans (by gcongr)
  have b5 : out.2.rival ≤ N * S ^ 3 := rival.trans (by gcongr)
  have b6 : out.2.greedy ≤ (N + 1) * (2 * N) ^ 2 :=
    greedy.le.trans ((bookOps_le ..).trans (by gcongr))
  have b7 : out.2.expurgate ≤ N + (2 * N) ^ 2 := expurgate.le.trans (by gcongr)
  change
    out.2.mac + out.2.cap + out.2.rank + out.2.carry + out.2.rival + out.2.greedy +
        out.2.expurgate ≤
      _
  exact
    Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4) b5) b6)
      b7

end C200.Coding.InnerScan
