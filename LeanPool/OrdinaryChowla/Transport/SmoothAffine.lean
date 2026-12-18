/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.IntegralAffine
public import LeanPool.OrdinaryChowla.Transport.Budget
public import LeanPool.OrdinaryChowla.Progressions.Lattices.FullAffineCoefficientBound
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialKernelValues
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialTermCount

/-! # Quantitative smoothness on each progression -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a r : Orbit F.realification} {N : ℝ}

lemma mono_scale (N : ℝ) (α : Unit →₀ ℕ) :
    monomialScale (fun _ : Unit => N) α = N ^ deg α := by
  conv_lhs => rw [← monoIndex_deg α]
  simp only [monomialScale, monoIndex, unitMonomial, Finsupp.prod_single_index, pow_zero]

lemma slow_iff (hN : 0 < N) :
    Slow F e N D a ↔ ∀ α i, |realCoords e (coefficients a.log α) i| ≤
      (D : ℝ) / monomialScale (fun _ : Unit => N) α := by
  unfold Slow Smooth
  simp only [mono_scale, le_div_iff₀ (pow_pos hN _)]

private lemma eval_affine (p b : ℕ) (z : Unit → ℝ) (f : Poly (ℝ ⊗[ℚ] L)) :
    eval₂ z (substitute (affineSub p b) f) =
      eval₂ (fun i => (b : ℝ) + (p : ℝ) * z i) f := by
  induction f using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
      simp [affineSub]
  | add f g hf hg => simp only [map_add, hf, hg]

lemma coordinate_progression (b : Fin p) (a : Orbit F.realification) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom
      (progression F.realification p b a).log =
      realAxisAffinePullback (fun _ => b.val) (fun _ => p)
        (coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log) := by
  apply MvPolynomial.funext
  intro x
  rw [progression, F.realification.polynomialOrbitSubstitute_log,
    ← coordinate_eval₂, eval_affine, coordinate_eval₂, realAxisAffinePullback_eval]

lemma Slow.progression (h : Slow F e (P * N) D a) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Slow F e N (affineCost s D) (Transport.progression F.realification p b a) := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hPN : 0 < (P : ℝ) * N := mul_pos (Nat.cast_pos.mpr hP) hN'
  have hs := (slow_iff hPN).mp h
  apply (slow_iff hN').mpr
  intro α j
  let Q := coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log
  have hdeg : Q.totalDegree ≤ s :=
    (degreeLE_one_iff_basis_totalDegree (e.baseChange ℝ) s a.log).mp a.degreeLE j
  have hcoeff (β) : |Q.coeff β| ≤ D / monomialScale (fun _ : Unit => P * N) β := by
    unfold Q
    rw [coeff_coordinate]
    exact hs β j
  have hcard : (Q.support.card : ℝ) ≤ ((s : ℝ) + 1) * 2 ^ s := by
    have hx := polynomial_support_card_le Q hdeg
    rw [Fintype.card_unit] at hx
    exact_mod_cast hx
  have hp' : (p : ℝ) ≤ 2 * P := by exact_mod_cast (mem_primes.mp hp).1.2.le
  have hb : (b.val : ℝ) ≤ p := by exact_mod_cast b.isLt.le
  have hphys (_ : Unit) : |(b.val : ℝ)| + |(p : ℝ)| * N ≤ 4 * (P * N) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith only [hb, hp', mul_le_mul_of_nonneg_right hp' hN'.le,
      mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) P)]
  have hl := realAxisAffinePullback_coeff_bound (fun _ => P * N) (fun _ => N)
    (fun _ => b.val) (fun _ => p) (fun _ => hPN) (fun _ => hN') Q
    (by norm_num : (1 : ℝ) ≤ 4) hcoeff hphys hdeg α
  have he := congrArg (fun v : MvPolynomial Unit ℝ => v.coeff α)
    (coordinate_progression (e := e) b a j)
  rw [coeff_coordinate] at he
  change |((e.baseChange ℝ).coord j).toAddMonoidHom (coefficients _ α)| ≤ _
  rw [he]
  apply hl.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos _ (fun _ => hN') α).le
  unfold affineCost
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (Nat.cast_nonneg _)) (by positivity)

lemma Quality.progression (h : Quality F e (P * N) D a r)
    (hN : 1 ≤ N) (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Quality F e N (affineCost s D) (Transport.progression F.realification p b a)
      (Transport.progression F.realification p b r) := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  exact ⟨ha.progression hN hP hp b, q, hq, hd.trans (affineCost_ge s D), hr.progression b⟩

end Chowla.Transport
