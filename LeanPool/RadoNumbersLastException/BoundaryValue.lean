/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

module

public import LeanPool.RadoNumbersLastException.UpperHalf

/-!
# The Rado number at the last exception

The endpoint colouring and reflection show that at the last exception the Rado number
is exactly one above the Martinelli–Schaal lower bound.
-/

@[expose] public section

namespace RadoNu
open LowerHalf (LB cstar sq_odd LB_odd sq_even mul_pred LB_even q_even)

/-- Moving the right endpoint one place changes the reflected constant to two. -/
private theorem endpoint_arithmetic (k : Nat) (hk : 3 ≤ k) :
    let n := LB (cstar k) k + 1
    cstar k + 2 * (n + 1) = k * (n + 1) + 2 ∧ N2 k 2 ≤ n := by
  dsimp only
  obtain ⟨m, hm⟩ : ∃ m, m = LB (cstar k) k + 1 := ⟨_, rfl⟩
  rw [← hm]
  have hp := even_mul_succ k
  have hj : j0 k 2 = k + 1 := by unfold j0; split <;> omega
  unfold N2
  rw [hj, Nat.mul_add k k 1, Nat.mul_one]
  have hstep := Nat.mul_add k m 1
  rw [Nat.mul_one] at hstep
  have hdis (a : Nat) (hlen : 2 * m = k * k + a * k) :
      2 * (k * m) = k * k * k + a * (k * k) := by
    rw [Nat.mul_left_comm 2 k, hlen, Nat.mul_add, ← Nat.mul_assoc k k k,
      Nat.mul_left_comm k a k]
  let j := k / 2
  by_cases ho : k % 2 = 1
  · have hkj : k = 2 * j + 1 := by dsimp [j]; omega
    have hj1 : 1 ≤ j := by omega
    have hsq := sq_odd hkj
    have hpos : 0 < k * (j + 2) := Nat.mul_pos (by omega) (by omega)
    rw [LB_odd hkj hj1, Nat.sub_add_cancel hpos, Nat.mul_add, Nat.mul_two] at hm
    have hlen : 2 * m = k * k + 3 * k := by omega
    have hmul := hdis 3 hlen
    have hc := (two_cstar hk).1 ho
    constructor <;> omega
  · have hkj : k = 2 * j := by dsimp [j]; omega
    have hj2 : 2 ≤ j := by omega
    have hsq := sq_even hkj
    have hpred := mul_pred (k := k) hj2
    rw [LB_even hkj hj2, q_even hkj hj2] at hm
    have hlen : 2 * m = k * k + 2 * k := by omega
    have hmul := hdis 2 hlen
    have hc := (two_cstar hk).2 (by omega)
    constructor <;> omega

/-- At the last exception the Rado number is exactly one above the Martinelli–Schaal lower bound. -/
theorem boundary_value (k : Nat) (hk : 3 ≤ k) :
    IsRado (cstar k) k (LB (cstar k) k + 1) := by
  let n := LB (cstar k) k + 1
  obtain ⟨hoff, hsize⟩ := endpoint_arithmetic k hk
  change cstar k + 2 * (n + 1) = k * (n + 1) + 2 at hoff
  change N2 k 2 ≤ n at hsize
  constructor
  · intro col
    let reflCol := fun x => col (n + 1 - x)
    have hng : ¬ Good k 2 n reflCol :=
      fun good => thm2 hk (by decide) (by omega) (fun _ => rfl) reflCol (good.mono hsize)
    obtain ⟨x, y, z, hx, hy, hz, heq, hxy, hyz⟩ := exists_mono hng
    change HasMono (cstar k) k n col
    refine ⟨n + 1 - x, n + 1 - y, n + 1 - z, by omega, by omega, by omega,
      ?_, hxy, hyz⟩
    have hs := congrArg (k * ·) (Nat.sub_add_cancel (by omega : z ≤ n + 1))
    rw [Nat.mul_add] at hs
    omega
  · intro m hm hf
    exact not_forced_cstar hk (hf.mono (by omega))

end RadoNu
