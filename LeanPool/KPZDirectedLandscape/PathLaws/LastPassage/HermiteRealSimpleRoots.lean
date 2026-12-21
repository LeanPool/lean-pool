/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianHermiteOrthogonality
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel
public import Mathlib.Analysis.Polynomial.Order

/-! Gaussian orthogonality needed for the real roots of Hermite polynomials. -/

@[expose] public section

open MeasureTheory Polynomial

namespace PathLaws

/-- A polynomial of degree less than `n` is Gaussian orthogonal to the
probabilists' Hermite polynomial, by `integral_polynomial_mul_hermite_gaussian`.
This pairing is an input to the sign-change proof of real-rootedness; the
real-rootedness prerequisite is identified in Foster–Krasikov Lemma 1 and
equation (3). -/
theorem integral_polynomial_mul_hermite_gaussian_of_natDegree_lt
    (p : Polynomial ℝ) (n : ℕ) (hp : p.natDegree < n) :
    Integrable (fun x : ℝ => p.eval x * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) ∧
    (∫ x : ℝ, p.eval x * aeval x (hermite n) *
      Real.exp (-(x ^ 2 / 2))) = 0 := by
  -- Integration by parts transfers all derivatives to the lower-degree factor.
  have h := integral_polynomial_mul_hermite_gaussian p n
  have hz := iterate_derivative_eq_zero hp
  refine ⟨h.1, ?_⟩
  simpa only [hz, Polynomial.eval_zero, zero_mul, integral_zero] using h.2.2

/-- A monic real polynomial with no real roots is positive, by
`Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg`: every point
satisfies its root-order premise because there are no real roots. -/
theorem monic_eval_pos_of_no_real_roots (p : Polynomial ℝ) (hp : p.Monic)
    (hroots : ∀ x : ℝ, ¬ p.IsRoot x) (x : ℝ) : 0 < p.eval x := by
  -- A rootless polynomial lies to the right of all of its real roots.
  apply Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
  · intro y hy
    exact (hroots y hy).elim
  · rw [hp.leadingCoeff]
    exact zero_le_one

/-- Removing the real roots of a monic polynomial leaves a positive monic
factor, by `Polynomial.exists_prod_multiset_X_sub_C_mul`. -/
theorem monic_real_root_factorization (p : Polynomial ℝ) (hp : p.Monic) :
    ∃ q : Polynomial ℝ,
      (p.roots.map fun a => X - C a).prod * q = p ∧
      p.roots.card + q.natDegree = p.natDegree ∧
      q.Monic ∧ q.roots = 0 ∧ ∀ x : ℝ, 0 < q.eval x := by
  -- Remove all real linear factors, with their multiplicities.
  obtain ⟨q, hfactor, hdegree, hroots⟩ := p.exists_prod_multiset_X_sub_C_mul
  have hprod : ((p.roots.map fun a => X - C a).prod * q).Monic := by
    rw [hfactor]
    exact hp
  have hq : q.Monic := (monic_multisetProd_X_sub_C p.roots).of_mul_monic_left
    hprod
  refine ⟨q, hfactor, hdegree, hq, hroots, ?_⟩
  -- The residual has no real roots, so it is positive everywhere.
  apply monic_eval_pos_of_no_real_roots q hq
  intro x hx
  have hxmem : x ∈ q.roots := (mem_roots hq.ne_zero).2 hx
  rw [hroots] at hxmem
  exact Multiset.notMem_zero x hxmem

/-- A multiset splits into pairs and a duplicate-free remainder, and its
linear-factor product becomes a square when multiplied by the remainder's
product. The pairing uses `Multiset.cons_erase`. -/
theorem real_linear_factors_pair_with_remainder (m : Multiset ℝ) :
    ∃ s t : Multiset ℝ, t.Nodup ∧ m = s + s + t ∧
      (m.map fun a => X - C a).prod * (t.map fun a => X - C a).prod =
        ((s.map fun a => X - C a).prod * (t.map fun a => X - C a).prod) ^ 2 := by
  classical
  -- Pair each new occurrence with an existing unpaired occurrence when possible.
  obtain ⟨s, t, ht, hm⟩ : ∃ s t : Multiset ℝ, t.Nodup ∧ m = s + s + t := by
    induction m using Multiset.induction_on with
    | empty => exact ⟨0, 0, by simp, by simp⟩
    | cons a m ih =>
      obtain ⟨s, t, ht, rfl⟩ := ih
      by_cases ha : a ∈ t
      · refine ⟨a ::ₘ s, t.erase a, ht.erase a, ?_⟩
        have he := Multiset.cons_erase ha
        simp only [Multiset.cons_add, Multiset.add_cons]
        nth_rewrite 1 [← he]
        simp only [Multiset.add_cons]
      · refine ⟨s, a ::ₘ t, Multiset.nodup_cons.mpr ⟨ha, ht⟩, ?_⟩
        simp only [Multiset.add_cons]
  refine ⟨s, t, ht, hm, ?_⟩
  -- The paired factors and the extra copy of the remainder form a square.
  rw [hm]
  simp only [Multiset.map_add, Multiset.prod_add]
  ring

/-- Pairing all real roots in `monic_real_root_factorization` yields a square
identity with the positive rootless residual, without losing multiplicities. -/
theorem monic_real_root_square_factorization (p : Polynomial ℝ) (hp : p.Monic) :
    ∃ s t : Multiset ℝ, ∃ q : Polynomial ℝ,
      t.Nodup ∧ p.roots = s + s + t ∧ q.Monic ∧ q.roots = 0 ∧
      (∀ x : ℝ, 0 < q.eval x) ∧
      p * (t.map fun a => X - C a).prod =
        q * ((s.map fun a => X - C a).prod *
          (t.map fun a => X - C a).prod) ^ 2 := by
  -- Factor all real roots and retain the positive rootless factor.
  obtain ⟨q, hfactor, _, hq, hroots, hpos⟩ := monic_real_root_factorization p hp
  -- Split the complete root multiset into pairs and its parity remainder.
  obtain ⟨s, t, ht, hm, hsquare⟩ := real_linear_factors_pair_with_remainder p.roots
  refine ⟨s, t, q, ht, hm, hq, hroots, hpos, ?_⟩
  rw [← hfactor]
  calc
    (p.roots.map fun a => X - C a).prod * q *
        (t.map fun a => X - C a).prod =
      q * ((p.roots.map fun a => X - C a).prod *
        (t.map fun a => X - C a).prod) := by ring
    _ = q * ((s.map fun a => X - C a).prod *
        (t.map fun a => X - C a).prod) ^ 2 := by rw [hsquare]

private theorem hermite_odd_root_count_ge (n : ℕ) : ∃ s t : Multiset ℝ,
    t.Nodup ∧ ((hermite n).map (algebraMap ℤ ℝ)).roots = s + s + t ∧
    n ≤ t.card := by
  classical
  -- Split the complete real-root multiset into paired and unpaired roots.
  let p : Polynomial ℝ := (hermite n).map (algebraMap ℤ ℝ)
  have hp : p.Monic := (hermite_monic n).map _
  obtain ⟨s, t, q, ht, hm, _, _, hpos, hfactor⟩ :=
    monic_real_root_square_factorization p hp
  let r : Polynomial ℝ := (t.map fun a => X - C a).prod
  let z : Polynomial ℝ := (s.map fun a => X - C a).prod * r
  have hz : z.Monic := (monic_multisetProd_X_sub_C s).mul (monic_multisetProd_X_sub_C t)
  -- A monic polynomial is nonzero at some real point.
  have hx : ∃ x : ℝ, z.eval x ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hz.ne_zero
    apply Polynomial.funext
    intro x
    simpa only [eval_zero] using hn x
  obtain ⟨x, hx⟩ := hx
  refine ⟨s, t, ht, hm, ?_⟩
  -- If fewer than n roots remain unpaired, orthogonality applies.
  by_contra hn
  have hlt : r.natDegree < n := by
    dsimp [r]
    rw [natDegree_multiset_prod_X_sub_C_eq_card]
    omega
  have hi := integral_polynomial_mul_hermite_gaussian_of_natDegree_lt r n hlt
  -- Transfer the polynomial square identity to pointwise evaluations.
  have heval (y : ℝ) : r.eval y * aeval y (hermite n) = q.eval y * (z.eval y)^2 := by
    have hh := congrArg (Polynomial.eval y) hfactor
    simp only [eval_mul, eval_pow] at hh
    have hpy : p.eval y = aeval y (hermite n) := by
      simp [p, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [hpy] at hh
    dsimp [r, z] at *
    simp only [eval_mul]
    nlinarith only [hh]
  -- The residual and Gaussian density are positive, and the other factor is a square.
  have hnonneg : 0 ≤ fun y : ℝ => r.eval y * aeval y (hermite n) * Real.exp (-(y ^ 2 / 2)) := by
    intro y
    change 0 ≤ r.eval y * aeval y (hermite n) * Real.exp (-(y ^ 2 / 2))
    rw [heval]
    exact mul_nonneg (mul_nonneg (hpos y).le (sq_nonneg _)) (Real.exp_pos _).le
  -- Continuity makes positivity at one point persist on a positive-measure interval.
  have hcont : Continuous (fun y : ℝ => r.eval y * aeval y (hermite n) * Real.exp (-(y ^ 2 / 2)))
    := by
    have : (fun y : ℝ => r.eval y * aeval y (hermite n) * Real.exp (-(y ^ 2 / 2))) =
        (fun y : ℝ => q.eval y * (z.eval y)^2 * Real.exp (-(y ^ 2 / 2))) := by
      funext y
      rw [heval]
    rw [this]
    fun_prop
  have hpoint : r.eval x * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2)) ≠ 0 := by
    rw [heval]
    exact ne_of_gt (mul_pos (mul_pos (hpos x) (sq_pos_of_ne_zero hx)) (Real.exp_pos _))
  -- Strict positivity contradicts the zero integral from orthogonality.
  have hpositive := integral_pos_of_integrable_nonneg_nonzero hcont hi.1 hnonneg hpoint
  rw [hi.2] at hpositive
  exact lt_irrefl 0 hpositive

/-- The degree-`n` probabilists' Hermite polynomial has exactly `n` real
roots, all simple, as required in Foster–Krasikov Theorem 1. -/
theorem hermite_real_roots_simple (n : ℕ) :
    ((hermite n).map (algebraMap ℤ ℝ)).roots.Nodup ∧
      ((hermite n).map (algebraMap ℤ ℝ)).roots.card = n := by
  classical
  -- Orthogonality forces at least `n` unpaired real roots.
  obtain ⟨s, t, ht, hm, hn⟩ := hermite_odd_root_count_ge n
  let p : Polynomial ℝ := (hermite n).map (algebraMap ℤ ℝ)
  change p.roots.Nodup ∧ p.roots.card = n
  change p.roots = s + s + t at hm
  -- The root count cannot exceed the degree; hence no paired roots remain.
  have hdeg : p.natDegree = n := by
    simpa only [p, natDegree_hermite] using (hermite_monic n).natDegree_map (algebraMap ℤ ℝ)
  have hcard := card_roots' p
  rw [hdeg] at hcard
  have heq : p.roots.card = s.card + s.card + t.card := by
    rw [hm]
    simp only [Multiset.card_add]
  have hs : s.card = 0 := by omega
  have hs0 : s = 0 := Multiset.card_eq_zero.mp hs
  have hmt : p.roots = t := by simpa [hs0] using hm
  constructor
  · rw [hmt]; exact ht
  · omega

/-- The physicists' Hermite roots are exactly the probabilists' roots divided
by `√2`, retaining all `n` simple real roots; see `physicistsHermite_eq_scaled`
and Foster–Krasikov Theorem 1. -/
theorem physicists_hermite_real_roots_simple (n : ℕ) :
    let r := (((hermite n).map (algebraMap ℤ ℝ)).roots.map fun x => x / Real.sqrt 2)
    r.Nodup ∧ r.card = n ∧ ∀ x : ℝ, x ∈ r ↔ physicistsHermite n x = 0 := by
  classical
  dsimp only
  -- Positive scaling is injective, so cardinality and simplicity are preserved.
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hinj : Function.Injective (fun x : ℝ => x / Real.sqrt 2) := by
    intro a b hab
    exact (div_left_inj' hs).mp hab
  refine ⟨Multiset.Nodup.map hinj (hermite_real_roots_simple n).1, ?_, ?_⟩
  · simpa only [Multiset.card_map] using (hermite_real_roots_simple n).2
  · -- The exact normalization gives both directions of root membership.
    intro x
    rw [Multiset.mem_map]
    rw [physicistsHermite_eq_scaled, mul_eq_zero]
    have hpow : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero _ hs
    simp only [hpow, false_or]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := (mem_roots ((hermite_monic n).map (algebraMap ℤ ℝ)).ne_zero).mp hy
      rw [IsRoot, eval_map, ← aeval_def] at hy'
      convert hy' using 1
      field_simp
    · intro hx
      refine ⟨Real.sqrt 2 * x, ?_, ?_⟩
      · apply (mem_roots ((hermite_monic n).map (algebraMap ℤ ℝ)).ne_zero).mpr
        simpa only [IsRoot, eval_map, ← aeval_def] using hx
      · field_simp

/-- The normalized polynomial evaluates to the physicists' Hermite function,
and its actual root multiset is the scaled probabilists' root multiset, with
multiplicities preserved. See `physicistsHermite_eq_scaled` and
Foster–Krasikov Theorem 1. -/
theorem physicists_hermite_polynomial_roots (n : ℕ) :
    (∀ x : ℝ, (C ((Real.sqrt 2) ^ n) *
      (((hermite n).map (algebraMap ℤ ℝ)).comp (C (Real.sqrt 2) * X))).eval x =
        physicistsHermite n x) ∧
    (C ((Real.sqrt 2) ^ n) *
      (((hermite n).map (algebraMap ℤ ℝ)).comp (C (Real.sqrt 2) * X))).roots =
      (((hermite n).map (algebraMap ℤ ℝ)).roots.map fun x => x / Real.sqrt 2) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  constructor
  · -- The coordinate change gives the stated physicists' evaluation.
    intro x
    rw [physicistsHermite_eq_scaled]
    simp [Polynomial.eval_comp, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  · -- Nonzero scalar multiplication and the affine root formula preserve multiplicities.
    rw [Polynomial.roots_C_mul _ (pow_ne_zero _ hs)]
    have h := Polynomial.roots_comp_C_mul_X_add_C
      ((hermite n).map (algebraMap ℤ ℝ)) (Real.sqrt 2) 0 (isUnit_iff_ne_zero.mpr hs)
    simpa only [map_zero, add_zero, sub_zero, Ring.inverse_eq_inv, div_eq_mul_inv,
      mul_comm] using h

end PathLaws
