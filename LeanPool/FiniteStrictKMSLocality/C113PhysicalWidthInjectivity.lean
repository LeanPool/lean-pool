/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113EvenGlobalCoefficients
public import LeanPool.FiniteStrictKMSLocality.C113OddGlobalCoefficients
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalGrade
public import LeanPool.FiniteStrictKMSLocality.C113JWPositive
public import LeanPool.FiniteStrictKMSLocality.C113JacobiConsequences
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalSpinLocality
public import LeanPool.FiniteStrictKMSLocality.C113IsingReflection
public import Mathlib.Analysis.CStarAlgebra.Classes

/-! The full-matrix physical forbidden-tail argument of C113 Theorem 1. -/

@[expose] public section

open Matrix Set Module NormedSpace
open scoped BigOperators Matrix

noncomputable section

namespace C113

/-- Equation (13) on a left-boundary or interior physical interval. -/
theorem physical_forward_tail_injective_left_or_interior {n a k : ℕ}
    {h : Fin (n + 1) → ℝ} {J : Fin n → ℝ} {β : ℝ} (hh : ∀ s, 0 < h s)
    (hJ : ∀ s, 0 < J s) (hβ : 0 < β) (hk : 0 < k) (hn : 2 * k ≤ n + 1)
    (hi : a + k < n + 1) (X : JW.SpinMatrix (n + 1))
    (hX : X ∈ spinLocalSubspace (spinInterval (n + 1) a (a + k))) (htr : X.trace = 0)
    (hTail : spinForbiddenTailZero k
      (exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J) * X *
        (exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J))⁻¹)) : X = 0 := by
  let R : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℂ :=
    exp (JW.skewJacobi (JW.physicalGamma h J) β)
  let M := exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J)
  let B := jwMonomialBasis (n + 1)
  have hmin {p : ℕ} {r c : Fin p → Fin (2 * (n + 1))} (hr : StrictMono r)
      (hc : StrictMono c) : (R.submatrix r c).det ≠ 0 :=
    JW.physical_gibbs_exp_ordered_minor_ne_zero hh hJ hβ hr hc
  have hmini {p : ℕ} {r c : Fin p → Fin (2 * (n + 1))} (hr : Function.Injective r)
      (hc : Function.Injective c) : (R.submatrix r c).det ≠ 0 :=
    C113Jacobi.submatrix_det_ne_zero_of_ordered R (fun hr hc => hmin hr hc) hr hc
  have hlocal := (spin_mem_interval_iff_jwCoord a (a + k) X).mp hX
  let coeff (p : ℕ) (Q : powersetCard (Fin (2 * (n + 1))) p) := B.repr X Q.val
  have houtput {p : ℕ} (Q : powersetCard (Fin (2 * (n + 1))) p)
      (hQ : ¬ JWFitsWidth (jwNaturalIndices (n + 1) Q.val) k) :
      ∑ U, coeff p U * (R.submatrix (subsetOrder Q) (subsetOrder U)).det = 0 := by
    have hcoord := physical_gibbs_jw_coordinate h J β Q X
    have hz : B.coord Q.val (M * X * M⁻¹) = 0 := hTail Q.val hQ
    calc
      _ = ∑ U, (R.submatrix (subsetOrder Q) (subsetOrder U)).det * coeff p U :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = 0 := hcoord.symm.trans hz
  have hsites (p : ℕ) (Q : powersetCard (Fin (2 * (n + 1))) p) :
      tupleSites (subsetOrder Q) = jwNaturalIndices (n + 1) Q.val := by
    change majoranaTupleSet (minorColumns Q) = _
    simp only [majoranaTupleSet_minorColumns, jwNaturalIndices, Finset.map_eq_image,
      Function.Embedding.coeFn_mk]
  have hcoeff (p : ℕ) (hp : p ≠ 0) : coeff p = 0 := by
    rcases Nat.even_or_odd p with he | ho
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
      apply even_global_coefficients_detect hi.le hn he R (fun hr hc => hmin hr hc) (coeff (q + 1))
      · intro H hH
        apply hlocal H.val
        simpa only [majoranaTupleSet_minorColumns, jwNaturalIndices, Finset.map_eq_image,
          Function.Embedding.coeFn_mk] using hH
      · intro Q hQ
        apply houtput Q
        simpa only [majoranaTupleSet_minorColumns, jwNaturalIndices, Finset.map_eq_image,
          Function.Embedding.coeFn_mk] using hQ
    · apply odd_global_coefficients_detect hi.le hn hk (Or.inr hi) ho R
        (fun hr hc => hmini hr hc) (coeff p)
      · intro H hH
        apply hlocal H.val
        simpa only [hsites] using hH
      · intro Q hQ
        apply houtput Q
        simpa only [hsites] using hQ
  apply B.repr.injective
  ext Q
  rw [map_zero, Finsupp.zero_apply]
  by_cases hQ : Q = ∅
  · rw [hQ]
    exact (spin_trace_eq_zero_iff_empty_jwCoord X).mp htr
  · have hp : Q.card ≠ 0 := fun hc => hQ (Finset.card_eq_zero.mp hc)
    exact congrFun (hcoeff Q.card hp) (powersetCard.ofCard rfl)

private theorem traceless_empty_interval_zero {n a : ℕ} (X : JW.SpinMatrix n)
    (hX : X ∈ spinLocalSubspace (spinInterval n a a)) (htr : X.trace = 0) : X = 0 := by
  let B := jwMonomialBasis n
  apply B.repr.injective
  ext Q
  rw [map_zero, Finsupp.zero_apply]
  by_cases hQ : Q = ∅
  · rw [hQ]
    exact (spin_trace_eq_zero_iff_empty_jwCoord X).mp htr
  · apply (spin_mem_interval_iff_jwCoord a a X).mp hX Q
    intro hloc
    apply hQ
    have hb (r : ℕ) (hr : r ∈ jwNaturalIndices n Q) : r < 2 * n := by
      rw [jwNaturalIndices] at hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
      exact i.isLt
    have hq := jw_labels_injective_on_lt (jwNaturalIndices n Q) ∅ hb (by simp) (fun s _ => by
      have hz : jwPauliLabel (jwNaturalIndices n Q) s = 0 := by
        by_contra hn
        have h := hloc s hn
        omega
      simpa [jwPauliLabel] using hz)
    simpa [jwNaturalIndices] using hq

/-- Equation (13) for every physical interval, including the reflected right boundary. -/
theorem physical_forward_tail_injective {n a k : ℕ}
    {h : Fin (n + 1) → ℝ} {J : Fin n → ℝ} {β : ℝ} (hh : ∀ s, 0 < h s)
    (hJ : ∀ s, 0 < J s) (hβ : 0 < β) (hn : 2 * k ≤ n + 1)
    (hi : a + k ≤ n + 1) (X : JW.SpinMatrix (n + 1))
    (hX : X ∈ spinLocalSubspace (spinInterval (n + 1) a (a + k))) (htr : X.trace = 0)
    (hTail : let M := exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J)
      spinForbiddenTailZero k (M * X * M⁻¹)) : X = 0 := by
  by_cases hk : k = 0
  · subst k
    exact traceless_empty_interval_zero X hX htr
  by_cases hs : a + k < n + 1
  · exact physical_forward_tail_injective_left_or_interior hh hJ hβ (Nat.pos_of_ne_zero hk)
      hn hs X hX htr hTail
  have he : a + k = n + 1 := by omega
  apply ising_right_boundary_tail_injective_of_left (by omega) h J β _ X _ htr hTail
  · intro A hA ht
    dsimp only
    intro hf
    exact physical_forward_tail_injective_left_or_interior
      (h := h ∘ Fin.rev) (J := J ∘ Fin.rev)
      (fun s => hh s.rev) (fun s => hJ s.rev) hβ (Nat.pos_of_ne_zero hk)
      hn (a := 0) (by omega) A (by simpa only [Nat.zero_add] using hA) ht hf
  · rw [he] at hX
    simpa only [show n + 1 - k = a by omega] using hX

end C113
