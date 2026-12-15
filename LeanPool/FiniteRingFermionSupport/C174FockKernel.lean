/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174CARSupport
public import LeanPool.FiniteRingFermionSupport.C174Fock
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.Module

/-! Every operator with zero CAR graded derivatives is a scalar on full Fock space. -/

@[expose] public section

namespace C174Fock

open C174CARSupport

variable {N : ℕ}

private theorem constant_of_flip {α : Type*} (d : Config N → α)
    (hflip : ∀ i q, d (flip i q) = d q) (p q : Config N) : d p = d q := by
  have hpiece : ∀ s : Finset (Fin N), d (s.piecewise p q) = d q := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | @insert i s hi ih =>
      by_cases hsame : p i = q i
      · have hstep : (insert i s).piecewise p q = s.piecewise p q := by
          funext k
          by_cases hk : k = i
          · subst k
            simpa [Finset.piecewise, hi] using hsame
          · simp [Finset.piecewise, hk]
        rwa [hstep]
      · have hnot : p i = !(q i) := by
          cases hp : p i <;> cases hq : q i <;> simp_all
        have hstep : (insert i s).piecewise p q = flip i (s.piecewise p q) := by
          funext k
          by_cases hk : k = i
          · subst k
            simpa [Finset.piecewise, hi] using hnot
          · simp [Finset.piecewise, flip_apply_of_ne hk, hk]
        rw [hstep, hflip]
        exact ih
  simpa only [Finset.piecewise_univ] using hpiece Finset.univ

/-- Occupations distinguish configurations, and the ladder operators connect them. -/
theorem scalar_of_commutes_ann_cre (X : Op N)
    (hAnn : ∀ i, ann i * X = X * ann i)
    (hCre : ∀ i, cre i * X = X * cre i) :
    ∃ z : ℂ, X = z • (1 : Op N) := by
  have hocc (i : Fin N) : occ i * X = X * occ i := by
    rw [← cre_mul_ann, mul_assoc, hAnn i, ← mul_assoc, hCre i, mul_assoc]
  have hoff (p q : Config N) (hpq : p ≠ q) : X p q = 0 := by
    have hdiff : ∃ i, p i ≠ q i := by
      by_contra h
      apply hpq
      funext i
      exact of_not_not (fun hi => h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hdiff
    have hentry := congrArg (fun M : Op N => M p q) (hocc i)
    simp only [occ, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    cases hp : p i <;> cases hq : q i
    · exact (hi (hp.trans hq.symm)).elim
    · simpa [hp, hq] using hentry.symm
    · simpa [hp, hq] using hentry
    · exact (hi (hp.trans hq.symm)).elim
  have hdiag : X = Matrix.diagonal (fun q => X q q) := by
    ext p q
    by_cases hpq : p = q
    · subst p
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hpq, hoff _ _ hpq]
  have hflip (i : Fin N) (q : Config N) : X (flip i q) (flip i q) = X q q := by
    have hcomm : ladder i (q i) * X = X * ladder i (q i) := by
      cases hq : q i
      · exact hCre i
      · exact hAnn i
    have hcomm' : ladder i (q i) * Matrix.diagonal (fun q => X q q) =
        Matrix.diagonal (fun q => X q q) * ladder i (q i) := by
      rw [← hdiag]
      exact hcomm
    have hentry := congrArg (fun M : Op N => M (flip i q) q) hcomm'
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, ladder_apply] at hentry
    rw [mul_comm (X (flip i q) (flip i q))] at hentry
    exact (mul_left_cancel₀ (jwSign_ne_zero i q) hentry).symm
  let vac : Config N := fun _ => false
  have hconst (p : Config N) : X p p = X vac vac :=
    constant_of_flip (fun q => X q q) hflip p vac
  refine ⟨X vac vac, ?_⟩
  ext p q
  by_cases hpq : p = q
  · subst p
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hconst q
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hpq, smul_zero, hoff p q hpq]

theorem parityConj_ladder (i : Fin N) (b : Bool) :
    parityConj (parity N) (ladder i b) = -(ladder i b) := by
  rw [parityConj, parity_ladder_skew, neg_mul, mul_assoc, parity_mul_parity, mul_one]

/-- Off-site CAR give zero site derivatives for the parity components of any local jump. -/
theorem outsideFockDerivatives_zero
    {c : Fin N → Op N} {S : Set (Fin N)} {x : Fin N} (hx : x ∉ S) {V : Op N}
    (hgrade : ∀ i, parityConj (parity N) (c i) = -(c i))
    (hCAR : ∀ i j, i ≠ j →
      c i * c j + c j * c i = 0 ∧ star (c i) * c j + c j * star (c i) = 0)
    (hV : V ∈ localAlgebra c S) :
    gradedDerivative false (c x) (evenPart (parity N) V) = 0 ∧
    gradedDerivative false (star (c x)) (evenPart (parity N) V) = 0 ∧
    gradedDerivative true (c x) (oddPart (parity N) V) = 0 ∧
    gradedDerivative true (star (c x)) (oddPart (parity N) V) = 0 := by
  refine outside_derivatives_zero (parity_mul_parity N) (parity_conjTranspose N)
    (hgrade x) (fun i _ => hgrade i) ?_ hV
  intro j hj
  have hjx : x ≠ j := by
    rintro rfl
    exact hx hj
  have h := hCAR x j hjx
  exact ⟨eq_neg_iff_add_eq_zero.mpr h.1, eq_neg_iff_add_eq_zero.mpr h.2⟩

/-- A joint zero of all graded derivatives has no odd part and a scalar even part. -/
theorem scalar_of_zero_gradedDerivatives (V : Op N)
    (hEvenAnn : ∀ i, gradedDerivative false (ann i) (evenPart (parity N) V) = 0)
    (hEvenCre : ∀ i, gradedDerivative false (cre i) (evenPart (parity N) V) = 0)
    (hOddAnn : ∀ i, gradedDerivative true (ann i) (oddPart (parity N) V) = 0)
    (hOddCre : ∀ i, gradedDerivative true (cre i) (oddPart (parity N) V) = 0) :
    ∃ z : ℂ, V = z • (1 : Op N) := by
  obtain ⟨z, hz⟩ := scalar_of_commutes_ann_cre (evenPart (parity N) V)
    (fun i => sub_eq_zero.mp (hEvenAnn i)) (fun i => sub_eq_zero.mp (hEvenCre i))
  let O := oddPart (parity N) V
  have hOcomm (i : Fin N) (b : Bool) :
      ladder i b * (parity N * O) = (parity N * O) * ladder i b := by
    let g := ladder i b
    have hgO : g * O = -(O * g) := by
      apply eq_neg_iff_add_eq_zero.mpr
      cases b
      · exact hOddCre i
      · exact hOddAnn i
    have hgP : g * parity N = -(parity N * g) := by
      change _ = -(parity N * ladder i b)
      rw [parity_ladder_skew, neg_neg]
    calc
      g * (parity N * O) = (g * parity N) * O := (mul_assoc ..).symm
      _ = -(parity N * (g * O)) := by rw [hgP, neg_mul, mul_assoc]
      _ = (parity N * O) * g := by rw [hgO, mul_neg, neg_neg, mul_assoc]
  obtain ⟨w, hw⟩ := scalar_of_commutes_ann_cre (parity N * O)
    (fun i => hOcomm i true) (fun i => hOcomm i false)
  have hPself : parityConj (parity N) (parity N) = parity N := by
    simp only [parityConj, parity_mul_parity, one_mul]
  have hPone : parityConj (parity N) (1 : Op N) = 1 := by
    simp only [parityConj, mul_one, parity_mul_parity]
  have hPEven : parityConj (parity N) (parity N * O) = parity N * O := by
    rw [hw, parityConj_smul, hPone]
  have hPOdd : parityConj (parity N) (parity N * O) = -(parity N * O) := by
    rw [parityConj_mul _ _ _ (parity_mul_parity N), hPself]
    change parity N * parityConj (parity N) (oddPart (parity N) V) = _
    rw [parityConj_oddPart _ _ (parity_mul_parity N), mul_neg]
  have hzero : parity N * O = 0 := by
    have hneg : parity N * O = -(parity N * O) := hPEven.symm.trans hPOdd
    have hsum : parity N * O + parity N * O = 0 := eq_neg_iff_add_eq_zero.mp hneg
    calc
      parity N * O = (1 / 2 : ℂ) • (parity N * O + parity N * O) := by module
      _ = 0 := by rw [hsum, smul_zero]
  have hOzero : O = 0 := by
    calc
      O = parity N * (parity N * O) := by rw [← mul_assoc, parity_mul_parity, one_mul]
      _ = 0 := by rw [hzero, mul_zero]
  use z
  rw [← evenPart_add_oddPart (parity N) V, show oddPart (parity N) V = 0 from hOzero,
    add_zero, hz]

end C174Fock
