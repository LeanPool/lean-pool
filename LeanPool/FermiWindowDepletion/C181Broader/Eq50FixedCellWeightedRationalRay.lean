/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedSup
import all LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedSup
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Eq50 Fixed Cell Weighted Rational Ray -/

public section
noncomputable section

open Filter Set
open scoped Pointwise Topology

namespace C181Broader

private theorem eq50_weighted_single_on_any_phase {d : ℕ}
    (J : Set (UnitAddTorus (Fin d))) (k : LaurentModes d) :
    fixedCellHardSup J (AddMonoidAlgebra.single k 1) ≤ 1 := by
  by_cases hJ : J.Nonempty
  · apply csSup_le (hJ.image _)
    rintro _ ⟨z, _, rfl⟩
    change ‖fixedCellLaurentAt z (AddMonoidAlgebra.single k 1)‖ ≤ 1
    rw [fixedCellLaurentAt_readback, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    · rw [one_mul]
      exact ((UnitAddTorus.mFourier k).norm_coe_le_norm z).trans_eq (by exact
        UnitAddTorus.mFourier_norm)
    · simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hJ]
    simp only [fixedCellHardSup, Set.image_empty, Real.sSup_empty, zero_le_one]

/-- Bounds for the literal log of the positive weighted sup infimum.
The lower coefficient is the amplitude w*s/2, not the squared weight w*s. -/
theorem eq50_fixed_cell_weighted_t_linear_bounds {d n : ℕ} {F : Set (Fin d → ℝ)}
    (I : Set (UnitAddTorus (Fin d))) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    {k : LaurentModes d} (hk : k ∈ fixedCellLaurentGrade F n) :
    -(w * s * (n : ℝ)) / 2 ≤ eq50FixedCellWeightedPrintedT F I w s n k ∧
      eq50FixedCellWeightedPrintedT F I w s n k ≤ 0 := by
  let a := eq50FixedCellExteriorAmplitude w s n
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hw hs) (Nat.cast_nonneg _))) (by norm_num))
  have low : a ≤ eq50FixedCellWeightedChebyshev F I w s n k := by
    apply le_csInf (eq50_weighted_values_nonempty I w s hk)
    rintro _ ⟨p, hp, rfl⟩
    have hLower := eq50_fixed_cell_weighted_monic_sup_lower I w s hp
    change min 1 a ≤ _ at hLower
    rw [min_eq_right ha1] at hLower
    exact hLower
  let p := (AddMonoidAlgebra.single k 1 : LaurentCoeffs d)
  have pp : fixedCellMonic F n k p := eq50_weighted_monic_single hk
  have pHi : eq50FixedCellWeightedSup I w s n p ≤ 1 := by
    change max (fixedCellHardSup I p) (a * fixedCellHardSup Iᶜ p) ≤ 1
    apply max_le (eq50_weighted_single_on_any_phase I k)
    exact (mul_le_mul_of_nonneg_left (eq50_weighted_single_on_any_phase Iᶜ k) ha0.le).trans
      (by simpa only [mul_one] using ha1)
  have high : eq50FixedCellWeightedChebyshev F I w s n k ≤ 1 :=
    (csInf_le (eq50_weighted_values_bdd (n := n) F I w s k) ⟨p, pp, rfl⟩).trans pHi
  have hlog := Real.log_le_log ha0 low
  change Real.log (Real.exp (-(w * s * (n : ℝ)) / 2)) ≤ _ at hlog
  rw [Real.log_exp] at hlog
  exact ⟨hlog, Real.log_nonpos (ha0.le.trans low) high⟩

/-- Original angular slope (integer mode coordinates divided by grade). -/
@[expose] def eq50FixedCellWeightedRaySlope {d : ℕ} (n : ℕ) (k : LaurentModes d) : Fin d → ℝ :=
  fun i => (k i : ℝ) / (n : ℝ)

theorem eq50_fixed_cell_weighted_ray_slope_mem_iff {d n : ℕ} {F : Set (Fin d → ℝ)}
    (hn : 0 < n) (k : LaurentModes d) :
    eq50FixedCellWeightedRaySlope n k ∈ F ↔ k ∈ fixedCellLaurentGrade F n := by
  have nz : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  constructor
  · intro hk
    refine Set.mem_smul_set.mpr ⟨eq50FixedCellWeightedRaySlope n k, hk, ?_⟩
    funext i
    change (n : ℝ) * ((k i : ℝ) / (n : ℝ)) = (k i : ℝ)
    field_simp [nz]
  · intro hk
    obtain ⟨x, hx, e⟩ := Set.mem_smul_set.mp hk
    have eq : eq50FixedCellWeightedRaySlope n k = x := by
      funext i
      have hi := congrFun e i
      change (n : ℝ) * x i = (k i : ℝ) at hi
      change (k i : ℝ) / (n : ℝ) = x i
      rw [← hi]
      field_simp [nz]
    rwa [eq]

theorem eq50_fixed_cell_weighted_ray_slope_constant {d r l : ℕ}
    (hr : 0 < r) (hl : 0 < l) (g : LaurentModes d) :
    eq50FixedCellWeightedRaySlope (r * l) (l • g) = eq50FixedCellWeightedRaySlope r g := by
  funext i
  change ((((l • g) i : ℤ) : ℝ) / ((r * l : ℕ) : ℝ)) = (g i : ℝ) / (r : ℝ)
  have hn : (((l • g) i : ℤ) : ℝ) = (l : ℝ) * (g i : ℝ) := by
    change ((l • g i : ℤ) : ℝ) = _
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [hn, Nat.cast_mul]
  have rz : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr : (0 : ℝ) < r).ne'
  have lz : (l : ℝ) ≠ 0 := (Nat.cast_pos.mpr hl : (0 : ℝ) < l).ne'
  apply (div_eq_div_iff (mul_ne_zero rz lz) rz).2
  ring

/-- A genuine Fekete limit along the fixed original rational angular ray.
Only positive multiples have a normalized value; the zero value is used
internally just to apply stock Subadditive.tendsto_lim. -/
theorem eq50_fixed_cell_weighted_rational_ray_limit {d r : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) (I : Set (UnitAddTorus (Fin d))) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hr : 0 < r) (g : LaurentModes d) (hg : eq50FixedCellWeightedRaySlope r g ∈ F) :
    ∃ a : ℝ, a ∈ Icc (-(w * s) / 2) 0 ∧
      Tendsto (fun l : ℕ =>
        eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) / ((r * l : ℕ) : ℝ)) atTop (𝓝 a) ∧
      ∀ l > 0, a ≤ eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) / ((r * l : ℕ) : ℝ) := by
  let C := w * s / 2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hw hs) (by norm_num)
  have flip : -C = -(w * s) / 2 := by dsimp [C]; ring
  have hNorm {n : ℕ} {k : LaurentModes d} (hk : k ∈ fixedCellLaurentGrade F n) :
      -C * (n : ℝ) ≤ eq50FixedCellWeightedPrintedT F I w s n k ∧
      eq50FixedCellWeightedPrintedT F I w s n k ≤ 0 := by
    obtain ⟨lo, hi⟩ := eq50_fixed_cell_weighted_t_linear_bounds I hw hs hk
    refine ⟨?_, hi⟩
    calc
      _ = -(w * s * (n : ℝ)) / 2 := by dsimp [C]; ring
      _ ≤ _ := lo
  let u (l : ℕ) := if l=0 then 0 else eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g)
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have g0 := (eq50_fixed_cell_weighted_ray_slope_mem_iff hr g).mp hg
  have grade (l : ℕ) (hl : 0 < l) : l • g ∈ fixedCellLaurentGrade F (r * l) := by
    simpa only [Nat.mul_comm l r] using
      (eq50_fixed_cell_weighted_t_positive_multiple cF I w s g0 hl).1
  have sub : Subadditive u := by
    intro l m
    rcases l.eq_zero_or_pos with rfl|hl
    · simp [u]
    rcases m.eq_zero_or_pos with rfl|hm
    · simp [u]
    simp only [u, ite_eq_right hl.ne', ite_eq_right hm.ne', ite_eq_right (Nat.add_pos_left hl
      m).ne',
      Nat.mul_add, add_nsmul]
    exact eq50_fixed_cell_weighted_t_subadditive cF I w s (grade l hl) (grade m hm)
  have bu : BddBelow (range (fun l : ℕ => u l / (l : ℝ))) := by
    refine ⟨-C * (r : ℝ), ?_⟩
    rintro _ ⟨l, rfl⟩
    rcases l.eq_zero_or_pos with rfl|hl
    · simp only [Nat.cast_zero, div_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) rp.le
    apply (le_div_iff₀ (Nat.cast_pos.mpr hl : (0 : ℝ)<l)).2
    rw [show u l = eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) by simp [u, hl.ne']]
    simpa only [Nat.cast_mul, mul_assoc] using (hNorm (grade l hl)).1
  have read (l : ℕ) (hl : 0 < l) :
      (u l / (l : ℝ)) / (r : ℝ) =
        eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) / ((r * l : ℕ) : ℝ) := by
    rw [show u l = eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) by simp [u, hl.ne'],
      div_div, Nat.cast_mul, mul_comm (l : ℝ) (r : ℝ)]
  have actual : Tendsto
      (fun l : ℕ => eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) / ((r * l : ℕ) : ℝ))
      atTop (𝓝 (sub.lim / (r : ℝ))) := by
    apply ((sub.tendsto_lim bu).div_const (r : ℝ)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    exact read l hl
  have bd : ∀ᶠ l : ℕ in atTop,
      -C ≤ eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) / ((r * l : ℕ) : ℝ) ∧
        eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) / ((r * l : ℕ) : ℝ) ≤ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
    have hlr : 0 < r * l := Nat.mul_pos hr hl
    obtain ⟨a, b⟩ := hNorm (grade l hl)
    exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hlr)).2 a,
      div_nonpos_of_nonpos_of_nonneg b (Nat.cast_nonneg _)⟩
  refine ⟨_, ⟨?_, le_of_tendsto actual (bd.mono fun _ x => x.2)⟩, actual, ?_⟩
  · rw [← flip]
    exact ge_of_tendsto actual (bd.mono fun _ x => x.1)
  · intro l hl
    rw [← read l hl]
    exact div_le_div_of_nonneg_right (sub.lim_le_div bu hl.ne') rp.le

end C181Broader
