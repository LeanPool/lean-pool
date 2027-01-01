/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.ThreeStateMinorCoefficient

/-! # Exact conjugate-pair branch of the physical C153 parity generator -/

@[expose] public section

noncomputable section
open Matrix Polynomial
open scoped BigOperators Norms.Operator

namespace C153.ThreeStateC1

private theorem parityGenerator_map_star (m : PhysicalThree) :
    (parityGenerator m).map (starRingEnd ℂ) = parityGenerator m := by
  ext i j
  change star (parityGenerator m i j) = parityGenerator m i j
  apply Complex.ext
  · rfl
  · change -(parityGenerator m i j).im = (parityGenerator m i j).im
    rw [parityGenerator_im_zero, neg_zero]

theorem conjugate_is_parity_root (m : PhysicalThree) {z : ℂ}
    (hz : (parityGenerator m).charpoly.IsRoot z) :
    (parityGenerator m).charpoly.IsRoot (star z) := by
  have h := Polynomial.IsRoot.map (starRingEnd ℂ) hz
  rw [← Matrix.charpoly_map, parityGenerator_map_star] at h
  exact h

private theorem parity_trace_im_zero (m : PhysicalThree) :
    (parityGenerator m).trace.im = 0 := by
  change Complex.imCLM (∑ i, parityGenerator m i i) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i _ ↦ parityGenerator_im_zero m i i)

private theorem exp_alias_pair_polynomial (z w : ℂ) (hw : w.im = 0) :
    ((X : ℂ[X]) - C z) * (X - C (star z)) * (X - C w) =
      pairPolynomial (-z.re) z.im (-w.re) := by
  let U : ℂ[X] := X + C ((-z.re : ℝ) : ℂ)
  let V : ℂ[X] := C ((z.im : ℂ) * Complex.I)
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hconj : star z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext
    · change z.re = ((z.re : ℂ) - (z.im : ℂ) * Complex.I).re
      simp [Complex.mul_re]
    · change -z.im = ((z.re : ℂ) - (z.im : ℂ) * Complex.I).im
      simp [Complex.mul_im]
  have hwReal : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hw]
  have h₁ : (X : ℂ[X]) - C z = U - V := by
    rw [hz]
    simp only [U, V, map_add, Complex.ofReal_neg, map_neg]
    ring
  have h₂ : (X : ℂ[X]) - C (star z) = U + V := by
    rw [hconj]
    simp only [U, V, map_sub, Complex.ofReal_neg, map_neg]
    ring
  have h₃ : (X : ℂ[X]) - C w = X + C ((-w.re : ℝ) : ℂ) := by
    rw [hwReal, Complex.ofReal_re, Complex.ofReal_neg, map_neg, sub_eq_add_neg]
  have hV : V ^ 2 = -C ((z.im ^ 2 : ℝ) : ℂ) := by
    dsimp only [V]
    rw [← map_pow, mul_pow, Complex.I_sq, mul_neg_one, map_neg, Complex.ofReal_pow]
  rw [h₁, h₂, h₃, show (U - V) * (U + V) = U ^ 2 - V ^ 2 by ring, hV, sub_neg_eq_add]
  rfl

/-- An actual nonreal root and its conjugate exhaust two roots of the
physical signed generator. The third root is real and nonpositive;
this is the exact branch used in C.1, without diagonalizability. -/
theorem physical_nonreal_root_gives_pair (m : PhysicalThree) {z : ℂ}
    (hz : (parityGenerator m).charpoly.IsRoot z) (him : z.im ≠ 0) :
    ∃ v : ℝ, 0 ≤ v ∧ 0 < -z.re ∧
      (parityGenerator m).charpoly = pairPolynomial (-z.re) z.im v := by
  classical
  let p := (parityGenerator m).charpoly
  have hp : p.Monic := Matrix.charpoly_monic _
  have hc := conjugate_is_parity_root m hz
  have hzm : z ∈ p.roots := (Polynomial.mem_roots hp.ne_zero).mpr hz
  have hcm : star z ∈ p.roots := (Polynomial.mem_roots hp.ne_zero).mpr hc
  have hd : star z ≠ z := by
    intro he
    have hi := congrArg Complex.im he
    change -z.im = z.im at hi
    exact him (by linarith)
  have hcm' : star z ∈ p.roots.erase z := (Multiset.mem_erase_of_ne hd).mpr hcm
  have hcard : p.roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    simp [p, Matrix.charpoly_natDegree_eq_dim]
  have hlCard : ((p.roots.erase z).erase (star z)).card = 1 := by
    rw [Multiset.card_erase_of_mem hcm', Multiset.card_erase_of_mem hzm, hcard]
    decide
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hlCard
  have hroots : p.roots = z ::ₘ star z ::ₘ {w} := by
    calc
      _ = z ::ₘ p.roots.erase z := (Multiset.cons_erase hzm).symm
      _ = z ::ₘ star z ::ₘ (p.roots.erase z).erase (star z) := by rw [Multiset.cons_erase hcm']
      _ = _ := by rw [hw]
  have hwm : w ∈ p.roots := by rw [hroots]; simp
  have hwr : (parityGenerator m).charpoly.IsRoot w := (Polynomial.mem_roots hp.ne_zero).mp hwm
  have htrace := Matrix.trace_eq_sum_roots_charpoly (parityGenerator m)
  change (parityGenerator m).trace = p.roots.sum at htrace
  rw [hroots, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_singleton] at htrace
  have hi := congrArg Complex.im htrace
  rw [parity_trace_im_zero, Complex.add_im, Complex.add_im] at hi
  change 0 = z.im + (-z.im + w.im) at hi
  have hiw : w.im = 0 := by linarith
  have hwsector := physical_parity_sector_seven m hwr
  have hzsector := physical_parity_sector_seven m hz
  have hev : p = (X - C z) * (X - C (star z)) * (X - C w) := by
    have hf := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
      (IsAlgClosed.card_roots_eq_natDegree (p := p))
    rw [hroots] at hf
    simpa [mul_assoc] using hf.symm
  refine ⟨-w.re, by linarith [abs_nonneg w.im], by linarith [abs_pos.mpr him], ?_⟩
  exact hev.trans (exp_alias_pair_polynomial z w hiw)

/-- The true small-defect branch supplies the actual real/conjugate-pair
factorization used by the later minor inequalities, not just an approximate
eigenvalue or an assumed branch. -/
theorem physical_small_defect_pair (m : PhysicalThree)
    {r : ℝ} (hr : 0 < r) (hp : (paritySample m 1).re ≤ -r)
    (hδ : 4 * parityDefect m < (r / 2) ^ 3) :
    ∃ a β v : ℝ, 0 < a ∧ 0 ≤ v ∧ β ≠ 0 ∧
      a < -Real.log (r / 2) ∧ |β| ≤ 7 * a ∧
      (parityGenerator m).charpoly = pairPolynomial a β v ∧
      ‖Complex.exp (-(a : ℂ) + (β : ℂ) * Complex.I) - paritySample m 1‖ < r / 2 := by
  obtain ⟨z, hz, him, hlo, _, hsector, _, hdist⟩ :=
    physical_parity_small_defect_localizes m hr hp hδ
  obtain ⟨v, hv, ha, hfac⟩ := physical_nonreal_root_gives_pair m hz him
  refine ⟨-z.re, z.im, v, ha, hv, him, by linarith, hsector, hfac, ?_⟩
  have h : -(((-z.re : ℝ) : ℂ)) + (z.im : ℂ) * Complex.I = z := by
    rw [Complex.ofReal_neg, neg_neg, Complex.re_add_im]
  rw [h]
  exact hdist

/-- On the label ordering used in (C.3), small physical defect supplies
the finite signed-minor hypotheses with K=75a, where a is already bounded
by the parity requirement alone. The later Schur and moving limits are
not used to obtain these estimates. -/
theorem physical_small_defect_supplies_C3 (m : PhysicalThree)
    {r : ℝ} (hr : 0 < r) (hp : (paritySample m 1).re ≤ -r)
    (hδ : 4 * parityDefect m < (r / 2) ^ 3)
    (h01 : diagonalRate m 1 ≤ diagonalRate m 0)
    (h12 : diagonalRate m 2 ≤ diagonalRate m 1) (h1 : 0 < diagonalRate m 1) :
    ∃ a : ℝ, 0 < a ∧ a < -Real.log (r / 2) ∧
      diagonalRate m 0 * (diagonalRate m 1 - 75 * a) ≤ unsignedRate m 1 0 * unsignedRate m 0 1 ∧
      unsignedRate m 2 0 + selfOddTwice m 0 ≤ 75 * a * diagonalRate m 0 / diagonalRate m 1 ∧
      unsignedRate m 2 1 + selfOddTwice m 1 ≤ 75 * a ∧ diagonalRate m 2 ≤ 2 * (75 * a) := by
  obtain ⟨a, β, v, ha, hv, _, haCap, hsector, hpair, _⟩ := physical_small_defect_pair m hr hp hδ
  have hm := principal_minors_bounded_of_pair m hpair ha.le hv hsector h01 (h12.trans h01)
  exact ⟨a, ha, haCap, fastPair_bounds_C3 m h01 h12 h1 hm.1 hm.2.1⟩

end C153.ThreeStateC1
