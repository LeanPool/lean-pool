/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14CartesianHardCompressionCore
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Eq14 Original High Low Tuple Gate -/

public section
noncomputable section
open Filter Set
open scoped BigOperators

namespace C181Broader

/-- Printed Eq. (13): the original half-threshold leaves finitely many
modes, and their cardinal is at most twice this same one-body trace. -/
theorem eq14_half_threshold_native_finite {I : Type*} (ell : I → ℝ)
    (hn : ∀ i, 0 ≤ ell i) (hs : Summable ell) :
    ∃ H : Finset I, (∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) ∧
      (H.card : ℝ) ≤ 2 * ∑' i, ell i := by
  classical
  have hE : ∀ᶠ i in cofinite, ell i < (1 : ℝ) / 2 :=
    hs.tendsto_cofinite_zero.eventually_lt_const (by norm_num)
  have hF : {i : I | (1 : ℝ) / 2 ≤ ell i}.Finite := by
    refine (mem_cofinite.mp hE).subset ?_
    intro i hi
    change (1 : ℝ) / 2 ≤ ell i at hi
    change ¬ ell i < (1 : ℝ) / 2
    exact not_lt_of_ge hi
  let H := hF.toFinset
  have hH (i : I) : i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i := hF.mem_toFinset
  have ha : (∑ _i ∈ H, (1 : ℝ) / 2) ≤ ∑ i ∈ H, ell i :=
    Finset.sum_le_sum (fun i hi => (hH i).1 hi)
  rw [Finset.sum_const, nsmul_eq_mul] at ha
  have hb := hs.sum_le_tsum H (fun i _ => hn i)
  exact ⟨H, hH, by linarith only [ha.trans hb]⟩

/-- True physical normalized depths, with the original exponential gap. -/
theorem eq14_native_mode_depth_bounds {x C R : ℝ} (hR : 0 < R) (hx : 0 ≤ x)
    (hg : Real.exp (-C * R) ≤ 1 - x) :
    0 ≤ -Real.log (1-x) / R ∧ -Real.log (1-x) / R ≤ C := by
  have hpos : 0 < 1-x := (Real.exp_pos _).trans_le hg
  have hn : Real.log (1-x) ≤ 0 := Real.log_nonpos hpos.le (sub_le_self _ hx)
  refine ⟨div_nonneg (neg_nonneg.mpr hn) hR.le, (div_le_iff₀ hR).2 ?_⟩
  have hl := Real.log_le_log (Real.exp_pos _) hg
  rw [Real.log_exp] at hl
  linarith only [hl]

/-- The Appendix B low-mode branch: any factor below 1/2 bounds the whole
product by 1/2, and the true tuple log charge is at most twice its occupation. -/
theorem eq14_native_low_tuple_charge {I : Type*} {n : ℕ}
    (ell : I → ℝ) (hn : ∀ i, 0 ≤ ell i) (hu : ∀ i, ell i ≤ 1)
    (p : Fin n → I) (hLow : ∃ i, ell (p i) < 1 / 2) :
    let m := ∏ j : Fin n, ell (p j)
    0 ≤ -Real.log (1-m) ∧ -Real.log (1-m) ≤ 2 * m := by
  intro m
  obtain ⟨i, hi⟩ := hLow
  have hm0 : 0 ≤ m := Finset.prod_nonneg (fun j _ => hn (p j))
  have hup : m ≤ ell (p i) := by
    simpa only [Finset.prod_singleton] using
      (Finset.prod_le_prod_of_subset_of_le_one₀ (f := fun j => ell (p j))
        (Finset.subset_univ ({i} : Finset (Fin n))) (fun j _ => hn (p j))
        (fun j _ _ => hu (p j)))
  have hf : (1 : ℝ) / 2 ≤ 1-m := by linarith only [hup, hi]
  have hh : 0 < (1 : ℝ) / 2 := by norm_num
  have hNon : Real.log (1-m) ≤ 0 := Real.log_nonpos (hh.trans_le hf).le (sub_le_self _ hm0)
  have hbound := C182Fredholm.singleton_log_bound hh hm0 hf
  rw [Real.norm_eq_abs, abs_of_nonpos hNon] at hbound
  refine ⟨neg_nonneg.mpr hNon, hbound.trans_eq ?_⟩
  ring

end C181Broader
