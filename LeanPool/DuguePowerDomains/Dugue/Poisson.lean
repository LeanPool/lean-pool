/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import Mathlib.Data.Nat.Choose.Cast
public import LeanPool.DuguePowerDomains.Dugue.Block

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-! # Linear halfspaces from a single Poisson variable -/

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
open MvPowerSeries Finset Real
open scoped Nat

namespace Dugue.Poisson

/-- Internal component of the Dugué power-domain formalization. -/
def index : ℕ ≃ (Unit →₀ ℕ) where
  toFun := Finsupp.single ()
  invFun k := k ()
  left_inv n := by simp
  right_inv k := by apply Finsupp.ext; intro u; cases u; simp

@[simp] theorem index_apply (n : ℕ) : index n () = n := Finsupp.single_eq_same
@[simp] theorem index_at (k : Unit →₀ ℕ) : index (k ()) = k := index.apply_symm_apply k

/-- Internal component of the Dugué power-domain formalization. -/
def terms (r : ℝ) (n : ℕ) := r^n / (n ! : ℝ)

theorem sum_terms (r : ℝ) : HasSum (terms r) (exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

/-- Internal component of the Dugué power-domain formalization. -/
def series (r : ℝ) : MvPowerSeries Unit ℝ :=
  fun k => exp (-r) * terms r (k ())

@[simp] theorem co (r : ℝ) (k : Unit →₀ ℕ) :
    coeff k (series r) = exp (-r) * terms r (k ()) := rfl

theorem series_add (r s : ℝ) : series (r+s) = series r * series s := by
  ext k
  rw [coeff_mul, co, neg_add, exp_add]
  have hs : ∑ p ∈ antidiagonal k, coeff p.1 (series r) * coeff p.2 (series s) =
      ∑ p ∈ antidiagonal (k ()), (exp (-r) * terms r p.1) * (exp (-s) * terms s p.2) := by
    refine sum_bij' (fun p _ => (p.1 (), p.2 ())) (fun p _ => (index p.1, index p.2))
      ?_ ?_ (by intros; simp) (by intros; simp) (by intros; rfl)
    · intro p hp
      exact mem_antidiagonal.mpr (congrArg (fun w : Unit →₀ ℕ => w ()) (mem_antidiagonal.mp hp))
    · intro p hp
      apply mem_antidiagonal.mpr
      apply Finsupp.ext
      intro i
      cases i
      simpa using mem_antidiagonal.mp hp
  rw [hs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (exp (-r) * terms r i) * (exp (-s) * terms s j))]
  unfold terms
  rw [add_pow, div_eq_mul_inv, sum_mul, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi))]
  field_simp

theorem series_zero : series 0 = 1 := by
  ext k
  rw [co, coeff_one]
  by_cases h : k = 0
  · simp [h, terms]
  have hn : k () ≠ 0 := fun e => h (by apply Finsupp.ext; intro i; cases i; exact e)
  simp [h, terms, zero_pow hn]

theorem series_mass (r : ℝ) : HasSum (fun k => coeff k (series r)) 1 := by
  rw [← index.hasSum_iff]
  simpa [Function.comp_def, ← exp_add] using (sum_terms r).mul_left (exp (-r))

variable {d : ℕ}

/-- Internal component of the Dugué power-domain formalization. -/
def half (h : (Fin d → ℝ) →L[ℝ] ℝ) : Block d Unit where
  a q := series (h q)
  zero := by rw [map_zero, series_zero]
  add q t := by rw [map_add, series_add]
  mass q := series_mass (h q)
  pos q := by simpa [terms] using exp_pos (-h q)
  cont k := by simp only [co, terms]; fun_prop
  major K hk := by
    obtain ⟨C, hc⟩ := hk.exists_bound_of_continuousOn h.continuous.continuousOn
    let G : MvPowerSeries Unit ℝ := fun k => exp |C| * terms |C| (k ())
    have hg (k : Unit →₀ ℕ) : coeff k G = exp |C| * terms |C| (k ()) := rfl
    have hn : CoeffNonneg G := by intro k; rw [hg]; unfold terms; positivity
    refine ⟨G, hn, ?_, ?_⟩
    · intro R _
      rw [← index.summable_iff]
      refine ((sum_terms (|C| * R)).summable.mul_left (exp |C|)).congr fun n => ?_
      have hd : (index n).sum (fun _ k => k) = n := Finsupp.sum_single_index rfl
      simp only [Function.comp_apply, hd]
      rw [abs_of_nonneg (hn _), hg, index_apply]
      simp only [terms, mul_pow]
      ring
    intro q hq k
    have he : |h q| ≤ |C| := (hc q hq).trans (le_abs_self _)
    rw [hg, co, abs_mul, abs_of_pos (exp_pos _)]
    unfold terms
    rw [abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans he))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he _) (by positivity))
      (by positivity) (exp_pos _).le

theorem halfspace (h : (Fin d → ℝ) →L[ℝ] ℝ) : FinitePass {x | 0 ≤ h x} := by
  refine ⟨Unit, inferInstance, half h, ?_⟩
  ext x
  change 0 ≤ h x ↔ ∀ k, 0 ≤ coeff k (series (h x))
  constructor
  · intro hx k
    rw [co]
    unfold terms
    positivity
  · intro hx
    have ht := hx (index 1)
    rw [co] at ht
    simpa [terms] using nonneg_of_mul_nonneg_right ht (exp_pos _)

end Dugue.Poisson
