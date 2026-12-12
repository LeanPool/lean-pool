/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Group.PiLex

/-! # Fixed Cell Laurent Product -/

@[expose] public section
noncomputable section

open Set
open scoped Pointwise

namespace C181Broader

/-- Integer multi-indices for characters on the fixed-dimensional torus. -/
abbrev LaurentModes (d : ℕ) := Fin d → ℤ
/-- Finite complex Laurent coefficients indexed by torus characters. -/
abbrev LaurentCoeffs (d : ℕ) := AddMonoidAlgebra ℂ (LaurentModes d)

/-- The actual Laurent grade nF∩ℤᵈ in the momentum coordinates of Appendix A.1. -/
def fixedCellLaurentGrade {d : ℕ} (F : Set (Fin d → ℝ)) (n : ℕ) : Set (LaurentModes d) :=
  {k | (fun i => (k i : ℝ)) ∈ (n : ℝ) • F}

/-- Coefficient one at the leading index, and all other nonzero terms
in the same grade and strictly below it in the additive lex order. -/
def fixedCellMonic {d : ℕ} (F : Set (Fin d → ℝ)) (n : ℕ)
    (k : LaurentModes d) (p : LaurentCoeffs d) : Prop :=
  p.coeff k = 1 ∧
    ∀ i ∈ p.coeff.support, i ∈ fixedCellLaurentGrade F n ∧ toLex i ≤ toLex k

/-- Evaluation on the same unit-torus characters as the Haar Gram modes. -/
def fixedCellLaurentAt {d : ℕ} (x : UnitAddTorus (Fin d)) : LaurentCoeffs d →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (LaurentModes d)
    { toFun := fun k => UnitAddTorus.mFourier k.toAdd x
      map_one' := by
        change UnitAddTorus.mFourier (0 : LaurentModes d) x = 1
        simp [UnitAddTorus.mFourier_zero]
      map_mul' := by
        intro a b
        exact UnitAddTorus.mFourier_add }

theorem fixedCellLaurentAt_readback {d : ℕ} (p : LaurentCoeffs d)
    (x : UnitAddTorus (Fin d)) :
    fixedCellLaurentAt x p = p.coeff.sum fun a b => b * UnitAddTorus.mFourier a x := by
  simp [fixedCellLaurentAt, AddMonoidAlgebra.lift_apply']

/-- The exact exterior supremum from the hard specialization of the weighted norm. -/
def fixedCellHardSup {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (p : LaurentCoeffs d) : ℝ :=
  sSup ((fun x => ‖fixedCellLaurentAt x p‖) '' E)

private theorem fixedCellLaurentAt_continuous {d : ℕ} (p : LaurentCoeffs d) :
    Continuous (fun x => fixedCellLaurentAt x p) := by
  simp_rw [fixedCellLaurentAt_readback, Finsupp.sum]
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (UnitAddTorus.mFourier k).continuous

private theorem add_mem_laurent_grade {d : ℕ} {F : Set (Fin d → ℝ)} (hF : Convex ℝ F)
    {n m : ℕ} {i j : LaurentModes d}
    (hi : i ∈ fixedCellLaurentGrade F n) (hj : j ∈ fixedCellLaurentGrade F m) :
    i + j ∈ fixedCellLaurentGrade F (n + m) := by
  change (fun l => ((i + j) l : ℝ)) ∈ ((n + m : ℕ) : ℝ) • F
  rw [Nat.cast_add, hF.add_smul (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have h : (fun l => (i l : ℝ)) + (fun l => (j l : ℝ)) ∈
      (n : ℝ) • F + (m : ℝ) • F :=
    Set.add_mem_add hi hj
  have he : (fun l => ((i + j) l : ℝ)) =
      (fun l => (i l : ℝ)) + (fun l => (j l : ℝ)) := by
    funext l
    simp only [Pi.add_apply, Int.cast_add]
  rw [he]
  exact h

/-- Actual monic competitors multiply between the convex lattice grades,
with no cancellation at the leading index, and with the correct
fixed-exterior sup bound. This is the finite premise for (A.1)'s log-infimum
subadditivity; no L² submultiplicativity or directional limit is assumed. -/
theorem fixedCell_monic_mul_hard_sup {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : Convex ℝ F) {E : Set (UnitAddTorus (Fin d))}
    (hE : IsCompact E) (hne : E.Nonempty)
    {n m : ℕ} {k j : LaurentModes d} {p q : LaurentCoeffs d}
    (hp : fixedCellMonic F n k p) (hq : fixedCellMonic F m j q) :
    fixedCellMonic F (n + m) (k + j) (p * q) ∧
    fixedCellHardSup E (p * q) ≤ fixedCellHardSup E p * fixedCellHardSup E q := by
  classical
  obtain ⟨hpk, hp⟩ := hp
  obtain ⟨hqj, hq⟩ := hq
  have hk : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by simp [hpk])
  have hj : j ∈ q.coeff.support := Finsupp.mem_support_iff.mpr (by simp [hqj])
  have off (a b : LaurentModes d) (ha : a ∈ p.coeff.support) (hb : b ∈ q.coeff.support)
      (h : a ≠ k ∨ b ≠ j) : a + b ≠ k + j := by
    have h₁ := (hp a ha).2
    have h₂ := (hq b hb).2
    have lt : toLex (a + b) < toLex (k + j) := by
      change (toLex a + toLex b : Lex (LaurentModes d)) < toLex k + toLex j
      rcases h with h | h
      · exact add_lt_add_of_lt_of_le (lt_of_le_of_ne h₁ (fun e => h (congrArg ofLex e))) h₂
      · exact add_lt_add_of_le_of_lt h₁ (lt_of_le_of_ne h₂ (fun e => h (congrArg ofLex e)))
    exact fun e => (ne_of_lt lt) (congrArg toLex e)
  constructor
  · constructor
    · simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single j]
        · simp [hpk, hqj]
        · intro b hb hbj
          rw [ite_eq_right (off k b hk hb (Or.inr hbj))]
        · exact fun h => (h hj).elim
      · intro a ha hak
        exact Finset.sum_eq_zero fun b hb => ite_eq_right (off a b ha hb (Or.inl hak))
      · exact fun h => (h hk).elim
    · intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp
        ((AddMonoidAlgebra.support_coeff_mul_subset p q) hw)
      exact ⟨add_mem_laurent_grade hF (hp a ha).1 (hq b hb).1,
        add_le_add (hp a ha).2 (hq b hb).2⟩
  · have bp : BddAbove ((fun x => ‖fixedCellLaurentAt x p‖) '' E) :=
      (hE.image (fixedCellLaurentAt_continuous p).norm).bddAbove
    have bq : BddAbove ((fun x => ‖fixedCellLaurentAt x q‖) '' E) :=
      (hE.image (fixedCellLaurentAt_continuous q).norm).bddAbove
    have pn : 0 ≤ fixedCellHardSup E p := by
      obtain ⟨x, hx⟩ := hne
      exact (norm_nonneg _).trans (le_csSup bp ⟨x, hx, rfl⟩)
    apply csSup_le (hne.image _)
    rintro _ ⟨x, hx, rfl⟩
    change ‖fixedCellLaurentAt x (p * q)‖ ≤ _
    rw [map_mul (fixedCellLaurentAt x), norm_mul]
    exact mul_le_mul (le_csSup bp ⟨x, hx, rfl⟩) (le_csSup bq ⟨x, hx, rfl⟩)
      (norm_nonneg _) pn

end C181Broader
