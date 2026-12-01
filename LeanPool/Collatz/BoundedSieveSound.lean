/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.BoundedSieve
public import LeanPool.Collatz.PackedOrbitSound

/-!
# Soundness of the bounded descent sieve
-/

public section

namespace Collatz

private theorem orbitPrefix_eq (length residue : ℕ) :
    orbitPrefix length residue = (3 ^ oddCount length residue, kstepT^[length] residue) := by
  induction length with
  | zero => rfl
  | succ length ih =>
    change (bif (orbitPrefix length residue).2 % 2 == 0 then (orbitPrefix length residue).1
      else 3 * (orbitPrefix length residue).1, kstepT (orbitPrefix length residue).2) = _
    rw [ih, oddCount_succ, Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (kstepT^[length] residue) with heven | hodd
    · simp only [heven, beq_self_eq_true, Bool.cond_true, Nat.add_zero]
    · simp [hodd, pow_succ, mul_comm]

private theorem kstepT_iterate_le (time n : ℕ) : kstepT^[time] n ≤ 2 ^ time * n := by
  induction time with
  | zero => simp
  | succ time ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2 ^ time) 2, mul_assoc]
    exact (Packed.step_le _).trans (Nat.mul_le_mul_left 2 ih)

private theorem prefixCheck_sound {blocks fuel level n : ℕ} (_hn : 2 ≤ n)
    (hbound : n < 2 ^ level * blocks)
    (hcheck : checkAfterPrefix blocks fuel level (n % 2 ^ level) = true) :
    ∃ i, 1 ≤ i ∧ i ≤ max fuel (2 * level + 1) ∧ kstepT^[i] n < n := by
  let residue := n % 2 ^ level
  change checkAfterPrefix blocks fuel level residue = true at hcheck
  rw [checkAfterPrefix, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    beq_iff_eq, Nat.ble_eq, Nat.blt_eq, Nat.ble_eq] at hcheck
  obtain ⟨⟨⟨⟨rfl, hlevel⟩, hresidue⟩, hsmall⟩, hvector⟩ := hcheck
  let start := fun q : ℕ => 2 ^ level * q + residue
  let image := fun q : ℕ => (orbitPrefix level residue).1 * q + (orbitPrefix level residue).2
  have start_bound : ∀ q < 434, start q < 2 ^ 33 := by
    intro q hq
    calc
      start q < 2 ^ level * (q + 1) := by
        dsimp only [start]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ ≤ 2 ^ 24 * 434 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hlevel) (by omega)
      _ < 2 ^ 33 := by decide
  have image_eq (q : ℕ) : image q = kstepT^[level] (start q) := by
    have equality := iterate_affine (k := level) (m := q) (r := residue) level le_rfl
    rw [Nat.sub_self, pow_zero, one_mul] at equality
    simpa [start, image, orbitPrefix_eq] using equality.symm
  have hvalues : ∀ q < 434, image q < Packed.laneBase := by
    intro q hq
    rw [image_eq]
    calc
      _ ≤ 2 ^ level * start q := kstepT_iterate_le _ _
      _ ≤ 2 ^ 24 * 2 ^ 33 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hlevel) (start_bound q hq).le
      _ < Packed.laneBase := by decide
  rw [Packed.packedLinear, Packed.packedLinear] at hvector
  obtain ⟨steps, hsteps, hdescent⟩ := Packed.vectorCheck_sound
    (fun q hq => (start_bound q hq).trans (by decide)) _ image hvalues hvector
  let q := n / 2 ^ level
  have hq : q < 434 := (Nat.div_lt_iff_lt_mul (by positivity)).2
    (by simpa [mul_comm] using hbound)
  have reconstruct : start q = n := Nat.div_add_mod n (2 ^ level)
  have conclusion := hdescent q hq
  rw [image_eq, reconstruct, ← Function.iterate_add_apply] at conclusion
  have hpositive : 0 < level := by
    by_contra hl
    have : level = 0 := by omega
    simp [this] at hresidue
    omega
  exact ⟨steps + level, by omega, by omega, conclusion⟩

/-- A successful subtree certifies bounded descent for every integer it represents. -/
theorem kstepT_descends_of_boundedSieve {blocks fuel : ℕ} :
    ∀ depth level n, 2 ≤ n → n < 2 ^ (level + depth) * blocks →
      boundedSieve blocks fuel depth level (n % 2 ^ level) = true →
      ∃ i, 1 ≤ i ∧ i ≤ max fuel (2 * (level + depth) + 1) ∧ kstepT^[i] n < n := by
  intro depth
  induction depth with
  | zero =>
    intro level n hn hbound hcheck
    change (certifiesClass fuel level (n % 2 ^ level) ||
      checkAfterPrefix blocks fuel level (n % 2 ^ level)) = true at hcheck
    rw [Nat.add_zero] at hbound ⊢
    rw [Bool.or_eq_true] at hcheck
    rcases hcheck with hclass | hprefix
    · rw [certifiesClass, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hclass
      exact kstepT_descends_of_class hn hclass.1 hclass.2
    · exact prefixCheck_sound hn hbound hprefix
  | succ depth ih =>
    intro level n hn hbound hcheck
    have splitLevel : level + (depth + 1) = level + 1 + depth := by omega
    change (certifiesClass fuel level (n % 2 ^ level) ||
      (boundedSieve blocks fuel depth (level + 1) (n % 2 ^ level) &&
        boundedSieve blocks fuel depth (level + 1) (n % 2 ^ level + 2 ^ level))) =
      true at hcheck
    rw [Bool.or_eq_true, Bool.and_eq_true] at hcheck
    rcases hcheck with hclass | ⟨left, right⟩
    · rw [certifiesClass, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hclass
      obtain ⟨i, hi, hif, hstep⟩ := kstepT_descends_of_class hn hclass.1 hclass.2
      exact ⟨i, hi, le_trans hif (max_le_max_left _ (by omega)), hstep⟩
    · rw [splitLevel] at hbound ⊢
      have residueSplit := Nat.mod_pow_succ (x := n) (b := 2) (k := level)
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ level) with parity | parity
      · rw [parity, Nat.mul_zero, Nat.add_zero] at residueSplit
        exact ih _ n hn hbound (residueSplit.symm ▸ left)
      · rw [parity, Nat.mul_one] at residueSplit
        exact ih _ n hn hbound (residueSplit.symm ▸ right)

end Collatz
