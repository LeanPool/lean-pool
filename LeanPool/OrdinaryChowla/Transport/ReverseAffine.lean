/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.SmoothAffine
import Mathlib.Tactic.FieldSimp

/-! # Reversing a progression in the smooth factor -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a : Orbit F.realification} {N M : ℝ}

/-- Polynomial for a rational affine substitution. -/
def ratSub (r c : ℚ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C c + MvPolynomial.C r * MvPolynomial.X i

lemma rat_degree (r c : ℚ) (i : Unit) :
    ratSub r c i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 r) (weightedSupportLE_X _ i)

/-- Reindexing of an orbit by a rational affine map. -/
def ratAffine (F : NilpotentLieFiltration L s) (r c : ℚ) : Orbit F →* Orbit F :=
  F.polynomialOrbitSubstitute (ratSub r c) (rat_degree r c)

lemma ratAffine_log (r c : ℚ) (g : Orbit F) :
    (ratAffine F r c g).log = substitute (ratSub r c) g.log := rfl

lemma ratAffine_comp (r c t z : ℚ) (g : Orbit F) :
    ratAffine F r c (ratAffine F t z g) = ratAffine F (t * r) (z + t * c) g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  change eval x ((ratAffine F r c (ratAffine F t z g)).log -
    (ratAffine F (t * r) (z + t * c) g).log) = 0
  rw [map_sub, ratAffine_log, ratAffine_log, ratAffine_log, eval_substitute,
    eval_substitute, eval_substitute, sub_eq_zero]
  apply congrArg (fun y => eval y g.log)
  funext i
  simp [ratSub]
  ring

@[simp] lemma ratAffine_id (g : Orbit F) : ratAffine F 1 0 g = g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  change eval x ((ratAffine F 1 0 g).log - g.log) = 0
  rw [map_sub, ratAffine_log, eval_substitute]
  simp [ratSub]

/-- Reindex by the inverse of the progression map with residue `b`. -/
def reverse (F : NilpotentLieFiltration L s) (p : ℕ) (b : Fin p) : Orbit F →* Orbit F :=
  ratAffine F (1 / (p : ℚ)) (-(b.val : ℚ) / p)

@[simp] lemma progression_reverse (b : Fin p) (g : Orbit F) :
    progression F p b (reverse F p b g) = g := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt b.isLt))
  change ratAffine F (p : ℚ) (b.val : ℚ) (ratAffine F _ _ g) = g
  rw [ratAffine_comp, show 1 / (p : ℚ) * p = 1 by field_simp, show -(b.val : ℚ) / p + 1 / p *
    b.val = 0 by ring,
    ratAffine_id]

@[simp] lemma reverse_progression (b : Fin p) (g : Orbit F) :
    reverse F p b (progression F p b g) = g := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt b.isLt))
  change ratAffine F (1 / (p : ℚ)) (-(b.val : ℚ) / p) (ratAffine F (p : ℚ) (b.val : ℚ) g) = g
  rw [ratAffine_comp, show (p : ℚ) * (1 / p) = 1 by field_simp, show (b.val : ℚ) + p *
    (-(b.val : ℚ) / p) = 0 by
    field_simp; ring, ratAffine_id]

lemma progression_injective (F : NilpotentLieFiltration L s) (p : ℕ) (b : Fin p) :
    Function.Injective (progression F p b) :=
  Function.LeftInverse.injective (reverse_progression b)

private lemma eval_rat (r c : ℚ) (z : Unit → ℝ) (f : Poly (ℝ ⊗[ℚ] L)) :
    eval₂ z (substitute (ratSub r c) f) =
      eval₂ (fun i => (c : ℝ) + (r : ℝ) * z i) f := by
  induction f using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
      simp [ratSub]
  | add f g hf hg => simp only [map_add, hf, hg]

lemma coordinate_ratAffine (r c : ℚ) (a : Orbit F.realification) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom
      (ratAffine F.realification r c a).log =
      realAxisAffinePullback (fun _ => (c : ℝ)) (fun _ => (r : ℝ))
        (coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log) := by
  apply MvPolynomial.funext
  intro x
  rw [ratAffine_log, ← coordinate_eval₂, eval_rat, coordinate_eval₂, realAxisAffinePullback_eval]

lemma Slow.ratAffine (h : Slow F e N D a) (hN : 0 < N) (hM : 0 < M) (r c : ℚ)
    (hphys : |(c : ℝ)| + |(r : ℝ)| * M ≤ 4 * N) :
    Slow F e M (affineCost s D) (Transport.ratAffine F.realification r c a) := by
  have hs := (slow_iff hN).mp h
  apply (slow_iff hM).mpr
  intro α j
  let Q := coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log
  have hdeg : Q.totalDegree ≤ s :=
    (degreeLE_one_iff_basis_totalDegree (e.baseChange ℝ) s a.log).mp a.degreeLE j
  have hcoeff (β) : |Q.coeff β| ≤ D / monomialScale (fun _ : Unit => N) β := by
    unfold Q
    rw [coeff_coordinate]
    exact hs β j
  have hcard : (Q.support.card : ℝ) ≤ ((s : ℝ) + 1) * 2 ^ s := by
    have hx := polynomial_support_card_le Q hdeg
    rw [Fintype.card_unit] at hx
    exact_mod_cast hx
  have hl := realAxisAffinePullback_coeff_bound (fun _ => N) (fun _ => M)
    (fun _ => (c : ℝ)) (fun _ => (r : ℝ)) (fun _ => hN) (fun _ => hM) Q
    (by norm_num : (1 : ℝ) ≤ 4) hcoeff (fun _ => hphys) hdeg α
  have he := congrArg (fun v : MvPolynomial Unit ℝ => v.coeff α)
    (coordinate_ratAffine (e := e) r c a j)
  rw [coeff_coordinate] at he
  change |((e.baseChange ℝ).coord j).toAddMonoidHom (coefficients _ α)| ≤ _
  rw [he]
  apply hl.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos _ (fun _ => hM) α).le
  unfold affineCost
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (Nat.cast_nonneg _)) (by positivity)

lemma Slow.inverse_progression (h : Slow F e N D a) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Slow F e (P * N) (affineCost s D) (reverse F.realification p b a) := by
  have hN' := zero_lt_one.trans_le hN
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (mem_primes.mp hp).2.pos
  have hl : (P : ℝ) ≤ p := Nat.cast_le.mpr (mem_primes.mp hp).1.1
  have hb : (b.val : ℝ) ≤ p := Nat.cast_le.mpr b.isLt.le
  unfold reverse
  apply h.ratAffine hN' (mul_pos (Nat.cast_pos.mpr hP) hN')
  push_cast
  rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hp',
    abs_of_pos (by positivity : 0 < 1 / (p : ℝ))]
  field_simp
  nlinarith only [hb, mul_le_mul_of_nonneg_right hl hN'.le,
    mul_le_mul_of_nonneg_right hN hp'.le, hp']

end Chowla.Transport
