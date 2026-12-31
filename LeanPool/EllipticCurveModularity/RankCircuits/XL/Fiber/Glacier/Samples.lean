/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Fiber.Glacier.High
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Fricke

/-! # Sampling a linear read along local translates -/
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

variable {q : Primes} {n : ℕ}
variable {M : Type*} [AddCommGroup M] [DistribMulAction GA M] {x : M}

/-- The second degeneracy trace vanishes on a new vector,
as an upper-unipotent sum with denominators. -/
lemma new_top (hx : New q n x) (hn : 2 ≤ n) :
    ∑ i : Fin q.val, hereG q (upper (-(i.val / (q.val : ℚ_[q])))) • x = 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have eq (i : Fin q.val) :
      Hecke.w q (r+2) * upper (-(i.val / (q.val : ℚ_[q]))) =
        kin q (Hecke.lower q (r+1) i) * Hecke.w q (r+2) := by
    have : (q.val : ℚ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
    ext <;> simp only [mul_a, Hecke.w_a, upper_a, mul_one, Hecke.w_b, upper_c, mul_zero,
      add_zero, Hecke.lower, kin_lower, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow,
      lower_a, lower_b, Hecke.w_c, mul_neg, zero_mul, neg_zero, mul_b, upper_b, upper_d,
      zero_add, Hecke.w_d, mul_c, lower_c, lower_d, one_mul, mul_d, neg_mul, neg_neg]
    rw [pow_succ]
    field_simp
  apply MulAction.injective (Wq q (r+2))
  dsimp only
  rw [smul_zero, Finset.smul_sum]
  have hz := hx.right
  rw [Lower_succ_succ] at hz
  refine (Finset.sum_congr rfl ?_).trans hz
  intro i _
  rw [Wq, ← mul_smul, ← map_mul, eq, map_mul, mul_smul, hereG_kin]

variable {A : Type*} [AddCommGroup A]

variable (q) in
/-- The function `g ↦ f (hereG q g • x)` sampling the read `f` along translates of `x`. -/
def sample (f : M →+ A) (x : M) (g : Gq q) :=
  f (hereG q g • x)

lemma sample_one (f : M →+ A) (x : M) : sample q f x 1 = f x := by simp [sample]

lemma sample_stable (f : M →+ A) {U} (h : Stable q U x) (g) (k : Kq q)
    (hk : k ∈ U) :
    sample q f x (g * kin q k) = sample q f x g := by
  rw [sample, map_mul, mul_smul, hereG_kin, h _ hk]; rfl

lemma sample_flag (f : M →+ A) (h : Stable q (flag q n) x) :
    AtFlag n (sample q f x) := sample_stable f h

variable {f : M →+ A}

lemma sample_deep (hx : New q n x) (hn : 2 ≤ n)
    (sym : Balanced (sample q f x)) :
    Deep n (sample q f x) where
  hn := hn
  flag := sample_flag f hx.stable
  sym := sym
  top := by unfold sample; rw [← map_sum, new_top hx hn, map_zero]
  bot g := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hz := hx.left
    rw [Lower_succ_succ] at hz
    unfold sample
    simp only [map_mul, hereG_kin, mul_smul]
    simp_rw [mul_comm ((q.val : ℤ_[q]) ^ _)]
    rw [← map_sum, ← Finset.smul_sum]
    change f (hereG q g • ∑ i, hereK q (Hecke.lower q (r+1) i) • x) = 0
    rw [hz, smul_zero, map_zero]

lemma sample_iw_vanish (hx : New q 1 x) (z : f x = 0)
    (h : NFixed (sample q f x)) (k : Kq q) :
    q.val • sample q f x (kin q k) = 0 := by
  rcases h.iw (sample_flag f hx.stable) k with e|e
  · rw [e, sample_one, z, smul_zero]
  rw [e]
  have sum : ∑ i, sample q f x (kin q (Hecke.neighbor q i)) = 0 := by
    simp only [sample, hereG_kin, ← map_sum, ← Lower_one, hx.left, map_zero]
  rw [Fintype.sum_option] at sum
  simpa only [Hecke.neighbor, map_one, map_mul, kin_upper, kin_turn, h _ _, sample_one,
    z, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using sum

end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
