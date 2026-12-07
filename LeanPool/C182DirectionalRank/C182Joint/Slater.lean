/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
public import LeanPool.C182DirectionalRank.Fredholm.FeatureMajorant
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Top-degree Andréief sector as an actual nonnegative measure on ordered tuples.
The 1/n! volume on a common spatial subset is the determinant of the restricted mode Gram. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory C182Fredholm
open scoped ComplexConjugate ComplexOrder
namespace C182Joint
variable {X I : Type*} [MeasurableSpace X]
theorem top_andreief {J : Type*} [Fintype J] [DecidableEq J] (μ : Measure X) [SigmaFinite μ]
    (f : J → X → ℂ) (h : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ)
    (n : ℕ) (hn : Fintype.card J = n) :
    coefficient μ (kernel f) n = (gramMatrix μ f).det.re := by
  classical
  obtain ⟨hi,eq⟩ := integrated_ordered_gram μ f h n
  rw [ordered_minors_eq_factorial] at eq
  have ps : (univ : Finset J).powersetCard n = {univ} := by
    rw [←hn, ← Finset.card_univ, powersetCard_self]
  rw [ps,Finset.sum_singleton] at eq
  let e : (univ : Finset J) ≃ J := ⟨Subtype.val,fun j => ⟨j, mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  change _ = (n.factorial:ℂ) * ((gramMatrix μ f).submatrix e e).det at eq
  rw [Matrix.det_submatrix_equiv_self] at eq
  have re : (∫ p : Fin n → X, (corr (kernel f) p).re ∂Measure.pi fun _ => μ) =
      (∫ p : Fin n → X, corr (kernel f) p ∂Measure.pi fun _ => μ).re := integral_re hi
  rw [coefficient,re,eq]
  simp [Complex.mul_re,Nat.factorial_ne_zero]

/-- The finite-configuration measure in a chosen sector, with determinant density. -/
def sector (μ : Measure X) (f : I → X → ℂ) (s : Finset I) : Measure (Fin s.card → X) :=
  (Measure.pi fun _ : Fin s.card => μ).withDensity (fun p =>
    ENNReal.ofReal ((corr (kernel fun j : s => f j.val) p).re / (s.card.factorial : ℝ)))

omit [MeasurableSpace X] in
theorem density_nonneg (f : I → X → ℂ) (s : Finset I) (p : Fin s.card → X) :
    0 ≤ (corr (kernel fun j : s => f j.val) p).re := by
  let E : Matrix s (Fin s.card) ℂ := Matrix.of fun j i => f j.val (p i)
  exact (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self E).det_nonneg).1

theorem sector_on_set [DecidableEq I] (μ : Measure X) [SigmaFinite μ] (f : I → X → ℂ) (s : Finset I)
    (h : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ)
    {B : Set X} (hB : MeasurableSet B) :
    sector μ f s (Set.univ.pi (fun _ => B)) =
      ENNReal.ofReal (gramMatrix (μ.restrict B) (fun j : s => f j.val)).det.re := by
  classical
  let ν := μ.restrict B
  have hh (i j : s) : Integrable (fun y => f i.val y * conj (f j.val y)) ν := (h _ _).restrict
  have hi : Integrable (fun p : Fin s.card → X => (corr (kernel fun j : s => f j.val)
      p).re) (Measure.pi fun _ => ν) := (integrated_ordered_gram ν (fun j : s => f j.val) hh
      s.card).1.re
  rw [sector,withDensity_apply _ (MeasurableSet.univ_pi fun _ => hB),Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const (s.card.factorial:ℝ))
    (Filter.Eventually.of_forall fun y => div_nonneg (density_nonneg f s y) (Nat.cast_nonneg _))]
  rw [integral_div]
  exact congrArg ENNReal.ofReal (top_andreief ν (fun j : s => f j.val) hh s.card (by simp))

theorem sector_mass [DecidableEq I] (μ : Measure X) [SigmaFinite μ] (f : I → X → ℂ) (s : Finset I)
    (h : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ) :
    sector μ f s Set.univ = ENNReal.ofReal (gramMatrix μ (fun j : s => f j.val)).det.re := by
  simpa using sector_on_set μ f s h (B:=Set.univ) MeasurableSet.univ
end C182Joint
