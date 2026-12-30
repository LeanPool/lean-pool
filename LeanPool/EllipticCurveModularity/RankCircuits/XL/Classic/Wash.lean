/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Sheet
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Hecke
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.SectHecke
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Strong

/-! Hecke kills boundary after split-prime subtraction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

variable {f : Music} {N : ℕ} {q : Primes}

theorem cusp_of_lim_K (h : ∀ k : KA, Tone.lim (f (ig k)) = 0) : Cusp f := by
  intro g
  obtain ⟨a,k,rfl⟩ := factor_irat_ig g
  rw [Sect.equiv]
  apply Tone.Cusp.move
  rw [Tone.cusp_iff]
  intro γ
  rw [← Tone.val_inv_sgQ, Tone.zeroAt_iff, ← Sect.equiv, map_inv, irat_sgQ,
    ← map_inv, ← map_mul]
  exact h _

open Hecke

private theorem lim_alpha (q : Primes) (i : ℕ) (t : Tone) :
    Tone.lim (stepA q i • t) = Tone.lim t / q := by
  have h := Tone.lim_tri (stepA q i) (by simp [stepA, QG.primeA]) (stepA q i • t)
  rw [inv_smul_smul] at h
  simp [stepA, QG.primeA] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr q.prop.ne_zero)).mpr h.symm

private theorem lim_beta (q : Primes) (t : Tone) :
    Tone.lim (QG.primeD q • t) = Tone.lim t * q := by
  have h := Tone.lim_tri (QG.primeD q) rfl (QG.primeD q • t)
  simp only [QG.primeD, inv_smul_smul, QG.diagD_m, GL2.diagD_a, Rat.cast_one, mul_one,
    GL2.diagD_d, Units.val_mk0, Rat.cast_natCast] at h
  exact ((eq_div_iff (Nat.cast_ne_zero.mpr q.prop.ne_zero)).mp h).symm

theorem wash_full (hf : Fixed (Level.full N) f) (h : q.val ≡ 1 [MOD N]) :
    Cusp (Hec q f - ((q : ℂ)+1) • f) := by
  apply cusp_of_lim_K
  intro k
  rw [Sect.sub_apply, Sect.smul_apply, map_sub, map_smul, smul_eq_mul, Sect.Hec_congr hf h,
    Fintype.sum_option, map_add, map_sum]
  simp only [step, lim_beta, lim_alpha,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.prop.ne_zero)]
  ring

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
