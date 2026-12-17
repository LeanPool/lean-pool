/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.Arithmetic

/-! # U3 Projection -/

@[expose] public section
namespace U3
/-- The truncated geometric sum in `1 - a`, giving an inverse of odd `a` modulo the corresponding
power of two. -/
def invApprox (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 1 + (1 - a) * invApprox a n

theorem inv_error (a : ℤ) (n : ℕ) : 1 - a * invApprox a n = (1 - a) ^ n := by
  induction n with
  | zero => simp [invApprox]
  | succ n ih => rw [invApprox, pow_succ, ← ih]; ring

/-- The scaling coefficient used after modulus reduction to remove the first active site from a
charge. -/
def multiplier (d : ℕ) := F d * invApprox (F (d + 1)) d

theorem scaled_site (i s : ℕ) :
    (2 : ℤ) ^ i ∣ multiplier (i + s) * F (i + 1) - F i := by
  let a := F (i + s + 1)
  let u := invApprox a (i + s)
  have odd := F_odd (i + s)
  have div : (2 : ℤ) ∣ 1 - a := by dsimp [a]; omega
  rcases div with ⟨v, hv⟩
  have he : 1 - a * u = (2 : ℤ) ^ i * (2 ^ s * v ^ (i + s)) := by
    rw [show 1 - a * u = (1 - a) ^ (i + s) from inv_error .., hv, mul_pow, pow_add]
    ring
  have hc := cross i s
  have hp : (4 : ℤ) ^ i = (2 : ℤ) ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  rw [hp] at hc
  change F i * a - F (i + 1) * F (i + s) = _ at hc
  refine ⟨2 ^ i * F s * u - F i * (2 ^ s * v ^ (i + s)), ?_⟩
  change F (i + s) * u * F (i + 1) - F i = _
  linear_combination -u * hc - F i * he

theorem drop_div (d : ℕ) (v : ℤ) (x : Fin (d + 1) → ℤ)
    (hv : ∀ i ≤ d, (2 : ℤ) ^ i ∣ v * F (i + 1) - F i) :
    (2 : ℤ) ^ d ∣ v * raw (d + 1) x - raw d (fun i => x i.succ) := by
  induction d with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (fun i => x i.castSucc) (fun i hi => hv i (by omega))
    obtain ⟨l, hl⟩ := hv (n + 1) (le_refl _)
    use k + l * x (Fin.last (n + 1))
    rw [pow_succ] at hl ⊢
    change v * (2 * raw (n + 1) (fun i => x i.castSucc) + F (n + 2) * x (Fin.last (n + 1))) -
      (2 * raw n (fun i => x i.succ.castSucc) + F (n + 1) * x (Fin.last (n + 1))) = _
    linear_combination 2 * hk + x (Fin.last (n + 1)) * hl

/-- Reduce the charge to the smaller modulus and rescale it to represent the sites after the first
one. -/
def drop (d : ℕ) (z : G (d + 1)) : G d :=
  (multiplier d : ℤ) * ZMod.castHom (show 2 ^ d ∣ 2 ^ (d + 1) by simp [pow_succ]) (G d) z

theorem drop_Q (d : ℕ) (x : Fin (d + 1) → ℤ) :
    drop d (Q x) = Q (fun i => x i.succ) := by
  unfold drop Q
  rw [map_intCast, ← Int.cast_mul, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  apply drop_div
  intro i h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  exact scaled_site i s

end U3
