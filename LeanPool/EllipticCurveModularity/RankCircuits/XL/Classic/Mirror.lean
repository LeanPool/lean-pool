/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Engrave
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Fricke

/-! Fricke representative. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open OAI.NumberTheory.Transcendence.MixedTate.Modular

variable (N : ℕ) [NeZero N]

/-- The Fricke matrix `[[0, -1], [N, 0]]` as a positive rational matrix. -/
def mirror : QG := QG.of 0 (-1) N 0 (by simpa using Nat.pos_of_ne_zero (NeZero.ne N))

theorem mirror_mat : rational (mirror N) = W N := by
  apply Units.ext
  rw [rational_val, val_W (Nat.pos_of_ne_zero (NeZero.ne N))]; rfl

theorem mirror_twice (f : Music) : irat (mirror N) • irat (mirror N) • f = f := by
  have h : mirror N * mirror N = QG.scalar (Units.mk0 (-N : ℚ) (by simp [NeZero.ne N])) := by
    ext <;> simp [mirror]
  rw [← mul_smul, ← map_mul, h, scalar]

theorem mirror_eval (f : Music) :
    ((irat (mirror N) • f) 1).val = fricke N (f 1).val := by
  have h : irat (mirror N) • f = irat ((mirror N)⁻¹) • f := by
    rw [map_inv, eq_inv_smul_iff, mirror_twice]
  rw [h]
  change (f (1 * _)).val = _
  rw [one_mul, ← mul_one (irat _), Sect.equiv, Tone.val_inv_smul, mirror_mat]; rfl

theorem unit_N (q : Primes) :
    ∃ u : ℤ_[q]ˣ, (N : ℤ_[q]) = u * q ^ N.factorization q.val := by
  have hv : (N : ℤ_[q]).valuation = N.factorization q.val := by
    rw [← Int.natCast_inj]
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast,
      Nat.factorization_def _ q.prop]
  rw [← hv]
  exact ⟨_, PadicInt.unitCoeff_spec (by simp [NeZero.ne N])⟩

theorem mirror_local (q : Primes) : ∃ k ∈ Level.gamma0 N q,
    qrat q (mirror N) = Auto.Hecke.w q (N.factorization q.val) * kin q k := by
  obtain ⟨u,h⟩ := unit_N N q
  have v := congrArg (fun z : ℤ_[q] => (z : ℚ_[q])) h
  simp only [PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow] at v
  rw [Level.gamma0_apply]
  refine ⟨GL2.diagA (-u) * GL2.diagD (-1),
    mul_mem (diagA_mem_flag ..) (diagD_mem_flag ..), ?_⟩
  ext <;> simp only [mirror, qrat_a, QG.of_a, Rat.cast_zero, map_mul, kin_diagA, kin_diagD,
    GL2.mul_a, Hecke.w_a, GL2.diagA_a, val_kinUnit, Units.val_neg, PadicInt.coe_neg, GL2.diagD_a,
    mul_one, GL2.diagA_b, GL2.diagD_c, mul_zero, add_zero, mul_neg, zero_mul, neg_zero,
    Hecke.w_b, GL2.mul_c, GL2.diagA_c, GL2.diagA_d, qrat_b, QG.of_b, Rat.cast_neg, Rat.cast_one,
    GL2.mul_b, GL2.diagD_b, GL2.diagD_d, Units.val_one, PadicInt.coe_one, GL2.mul_d, zero_add,
    qrat_c, QG.of_c, Rat.cast_natCast, Hecke.w_c, neg_mul, neg_neg, Hecke.w_d, qrat_d, QG.of_d]
  rw [v, mul_comm]

theorem Flagged.mirror {N : ℕ} [NeZero N] {f} (h : Flagged N f) :
    Flagged N (irat (mirror N) • f) := by
  intro q
  apply (h q).shift
  obtain ⟨k,hk,e⟩ := mirror_local N q
  intro g hg
  obtain ⟨g',hg',e'⟩ := Auto.Hecke.conjugate_w_exists q _ _ hg
  exact ⟨k⁻¹ * g' * k, mul_mem (mul_mem (inv_mem hk) hg') hk, by
    rw [evG_irat, e, map_mul, map_mul, map_inv]
    rw [← inv_mul_eq_iff_eq_mul.mpr e']; group⟩

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
