/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-! # Eq50 Fixed Cell Weighted Sup -/

public section
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace Pointwise

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the two-level weighted sup norm. -/
local instance eq50WeightedSupHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance eq50WeightedSupProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle)
  :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The exterior amplitude weight at grade n, not the weight of the squared energy. -/
@[expose] def eq50FixedCellExteriorAmplitude (w s : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(w * s * (n : ℝ)) / 2)

theorem eq50_fixed_cell_exterior_amplitude_mul (w s : ℝ) (n m : ℕ) :
    eq50FixedCellExteriorAmplitude w s (n + m) =
      eq50FixedCellExteriorAmplitude w s n * eq50FixedCellExteriorAmplitude w s m := by
  unfold eq50FixedCellExteriorAmplitude
  rw [← Real.exp_add]
  congr 1
  rw [Nat.cast_add]
  ring

theorem eq50_fixed_cell_exterior_amplitude_sq (w s : ℝ) (n : ℕ) :
    (eq50FixedCellExteriorAmplitude w s n)^2 = Real.exp (-(w * s * (n : ℝ))) := by
  unfold eq50FixedCellExteriorAmplitude
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Actual two-phase maximum, on I and its literal complement. -/
@[expose] def eq50FixedCellWeightedSup {d : ℕ} (I : Set (UnitAddTorus (Fin d)))
    (w s : ℝ) (n : ℕ) (p : LaurentCoeffs d) : ℝ :=
  max (fixedCellHardSup I p) (eq50FixedCellExteriorAmplitude w s n * fixedCellHardSup Iᶜ p)

/-- The weighted sup-norm values attained by the prescribed monic polynomials. -/
@[expose] def eq50FixedCellWeightedSupValues {d : ℕ} (F : Set (Fin d → ℝ))
    (I : Set (UnitAddTorus (Fin d))) (w s : ℝ) (n : ℕ) (k : LaurentModes d) : Set ℝ :=
  {y | ∃ p, fixedCellMonic F n k p ∧ eq50FixedCellWeightedSup I w s n p = y}

/-- The infimum of the weighted sup norms at a prescribed Laurent mode. -/
@[expose] def eq50FixedCellWeightedChebyshev {d : ℕ} (F : Set (Fin d → ℝ))
    (I : Set (UnitAddTorus (Fin d))) (w s : ℝ) (n : ℕ) (k : LaurentModes d) : ℝ :=
  sInf (eq50FixedCellWeightedSupValues F I w s n k)

/-- The logarithm of the weighted Chebyshev infimum. -/
@[expose] def eq50FixedCellWeightedPrintedT {d : ℕ} (F : Set (Fin d → ℝ))
    (I : Set (UnitAddTorus (Fin d))) (w s : ℝ) (n : ℕ) (k : LaurentModes d) : ℝ :=
  Real.log (eq50FixedCellWeightedChebyshev F I w s n k)

private theorem eq50_hard_sup_nonneg {d : ℕ} (J : Set (UnitAddTorus (Fin d)))
    (p : LaurentCoeffs d) : 0 ≤ fixedCellHardSup J p := by
  apply Real.sSup_nonneg
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

private theorem eq50_hard_sup_bdd {d : ℕ} (J : Set (UnitAddTorus (Fin d)))
    (p : LaurentCoeffs d) : BddAbove ((fun z => ‖fixedCellLaurentAt z p‖) '' J) := by
  have h : IsCompact (univ : Set (UnitAddTorus (Fin d))) := isCompact_univ
  exact (h.image (fixedCellLaurentAt_continuous p).norm).bddAbove.mono
    (Set.image_mono (subset_univ J))

private theorem eq50_hard_sup_point {d : ℕ} {J : Set (UnitAddTorus (Fin d))}
    (p : LaurentCoeffs d) {z : UnitAddTorus (Fin d)} (hz : z ∈ J) :
    ‖fixedCellLaurentAt z p‖ ≤ fixedCellHardSup J p :=
  le_csSup (eq50_hard_sup_bdd J p) ⟨z, hz, rfl⟩

private theorem eq50_hard_sup_mul_any_cut {d : ℕ} (J : Set (UnitAddTorus (Fin d)))
    (p q : LaurentCoeffs d) :
    fixedCellHardSup J (p * q) ≤ fixedCellHardSup J p * fixedCellHardSup J q := by
  by_cases hJ : J.Nonempty
  · apply csSup_le (hJ.image _)
    rintro _ ⟨z, hz, rfl⟩
    change ‖fixedCellLaurentAt z (p * q)‖ ≤ _
    rw [map_mul (fixedCellLaurentAt z), norm_mul]
    exact mul_le_mul (eq50_hard_sup_point p hz) (eq50_hard_sup_point q hz)
      (norm_nonneg _) (eq50_hard_sup_nonneg J p)
  · rw [Set.not_nonempty_iff_eq_empty.mp hJ]
    simp only [fixedCellHardSup, Set.image_empty, Real.sSup_empty, mul_zero, le_rfl]

/-- Exact degree addition and original lexicographic monicity with the actual weighted max. -/
theorem eq50_fixed_cell_weighted_monic_mul {d n m : ℕ} {F : Set (Fin d → ℝ)}
    (hF : Convex ℝ F) (I : Set (UnitAddTorus (Fin d))) (w s : ℝ)
    {k j : LaurentModes d} {p q : LaurentCoeffs d}
    (hp : fixedCellMonic F n k p) (hq : fixedCellMonic F m j q) :
    fixedCellMonic F (n + m) (k + j) (p * q) ∧
      eq50FixedCellWeightedSup I w s (n + m) (p * q) ≤
        eq50FixedCellWeightedSup I w s n p * eq50FixedCellWeightedSup I w s m q := by
  refine ⟨(fixedCell_monic_mul_hard_sup hF (E := univ) isCompact_univ Set.univ_nonempty hp hq).1,
    ?_⟩
  have pn : 0 ≤ eq50FixedCellWeightedSup I w s n p :=
    (eq50_hard_sup_nonneg I p).trans (le_max_left _ _)
  change max (fixedCellHardSup I (p * q))
      (eq50FixedCellExteriorAmplitude w s (n + m) * fixedCellHardSup Iᶜ (p * q)) ≤ _
  apply max_le
  · exact (eq50_hard_sup_mul_any_cut I p q).trans
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (eq50_hard_sup_nonneg I q) pn)
  · calc
      _ ≤ eq50FixedCellExteriorAmplitude w s (n + m) *
          (fixedCellHardSup Iᶜ p * fixedCellHardSup Iᶜ q) :=
        mul_le_mul_of_nonneg_left (eq50_hard_sup_mul_any_cut Iᶜ p q) (Real.exp_pos _).le
      _ = (eq50FixedCellExteriorAmplitude w s n * fixedCellHardSup Iᶜ p) *
          (eq50FixedCellExteriorAmplitude w s m * fixedCellHardSup Iᶜ q) := by
        rw [eq50_fixed_cell_exterior_amplitude_mul]
        ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (mul_nonneg (Real.exp_pos _).le (eq50_hard_sup_nonneg Iᶜ q)) pn

private theorem eq50_one_le_whole_haar_sup {d : ℕ} {k : LaurentModes d} {p : LaurentCoeffs d}
    (hpk : p.coeff k = 1) : 1 ≤ fixedCellHardSup univ p := by
  let U := UnitAddTorus (Fin d)
  let μ : Measure U := volume
  let v := fun i : LaurentModes d => UnitAddTorus.mFourierLp (d := Fin d) 2 i
  let f := Finsupp.linearCombination ℂ v p.coeff
  have hv : Orthonormal ℂ v := UnitAddTorus.orthonormal_mFourier
  have hcoeff : inner ℂ (v k) f = 1 := (hv.inner_right_finsupp p.coeff k).trans hpk
  have hf1 : 1 ≤ ‖f‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (v k) f
    rw [hcoeff, norm_one, hv.norm_eq_one, one_mul] at h
    exact h
  have hae : ⇑f =ᵐ[μ] fun x => fixedCellLaurentAt x p := by
    refine (Lp.coeFn_linearCombination p.coeff v).trans ?_
    simp_rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hterm (i : LaurentModes d) :
        (p.coeff i • ⇑(v i)) =ᵐ[μ] (fun z => p.coeff i * UnitAddTorus.mFourier i z) := by
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 i] with z hz
      change p.coeff i * v i z = _
      rw [hz]
    refine (eventuallyEq_sum fun i (_ : i ∈ p.coeff.support) => hterm i).trans ?_
    apply Eventually.of_forall
    intro z
    rw [Finset.sum_apply]
    change (∑ i ∈ p.coeff.support, p.coeff i * UnitAddTorus.mFourier i z) = fixedCellLaurentAt z p
    rw [fixedCellLaurentAt_readback, Finsupp.sum]
  have hbound := Lp.norm_le_of_ae_bound (eq50_hard_sup_nonneg univ p) (f := f) (by
    filter_upwards [hae] with z hz
    rw [hz]
    exact eq50_hard_sup_point p (mem_univ z))
  exact hf1.trans (by simpa [measureUnivNNReal] using hbound)

/-- A lower bound for every actual monic value from exact extraction of its
coefficient one on whole normalized Haar. No bounded-away-from-zero
assumption is supplied for the weighted infimum. -/
theorem eq50_fixed_cell_weighted_monic_sup_lower {d n : ℕ} {F : Set (Fin d → ℝ)}
    (I : Set (UnitAddTorus (Fin d))) (w s : ℝ) {k : LaurentModes d} {p : LaurentCoeffs d}
    (hp : fixedCellMonic F n k p) :
    min 1 (eq50FixedCellExteriorAmplitude w s n) ≤ eq50FixedCellWeightedSup I w s n p := by
  let a := eq50FixedCellExteriorAmplitude w s n
  let c := min 1 a
  let B := eq50FixedCellWeightedSup I w s n p
  have hc : 0 < c := lt_min zero_lt_one (Real.exp_pos _)
  have hB : fixedCellHardSup univ p ≤ B / c := by
    apply csSup_le (Set.univ_nonempty.image _)
    rintro _ ⟨z, _, rfl⟩
    apply (le_div_iff₀ hc).2
    by_cases hz : z ∈ I
    · calc
        _ ≤ ‖fixedCellLaurentAt z p‖ * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
        _ ≤ fixedCellHardSup I p := by simpa only [mul_one] using eq50_hard_sup_point p hz
        _ ≤ _ := le_max_left _ _
    · calc
        _ ≤ ‖fixedCellLaurentAt z p‖ * a :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
        _ ≤ a * fixedCellHardSup Iᶜ p := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (eq50_hard_sup_point p hz) (Real.exp_pos _).le
        _ ≤ _ := le_max_right _ _
  simpa only [one_mul] using (le_div_iff₀ hc).mp ((eq50_one_le_whole_haar_sup hp.1).trans hB)

private theorem eq50_weighted_monic_single {d n : ℕ} {F : Set (Fin d → ℝ)} {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) :
    fixedCellMonic F n k (AddMonoidAlgebra.single k 1) := by
  classical
  constructor
  · simp [AddMonoidAlgebra.coeff_single]
  · intro j hj
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single k (one_ne_zero : (1 : ℂ) ≠ 0),
      Finset.mem_singleton] at hj
    subst j
    exact ⟨hk, le_rfl⟩

private theorem eq50_weighted_values_nonempty {d n : ℕ} {F : Set (Fin d → ℝ)}
    (I : Set (UnitAddTorus (Fin d))) (w s : ℝ) {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) :
    (eq50FixedCellWeightedSupValues F I w s n k).Nonempty :=
  ⟨_, ⟨_, eq50_weighted_monic_single hk, rfl⟩⟩

private theorem eq50_weighted_values_bdd {d n : ℕ} (F : Set (Fin d → ℝ))
    (I : Set (UnitAddTorus (Fin d))) (w s : ℝ) (k : LaurentModes d) :
    BddBelow (eq50FixedCellWeightedSupValues F I w s n k) :=
  ⟨_, fun _ ha => by
    obtain ⟨p, hp, rfl⟩ := ha
    exact eq50_fixed_cell_weighted_monic_sup_lower I w s hp⟩

theorem eq50_fixed_cell_weighted_chebyshev_pos {d n : ℕ} {F : Set (Fin d → ℝ)}
    (I : Set (UnitAddTorus (Fin d))) (w s : ℝ) {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) :
    0 < eq50FixedCellWeightedChebyshev F I w s n k := by
  refine (lt_min zero_lt_one (Real.exp_pos (-(w * s * (n : ℝ)) / 2))).trans_le ?_
  apply le_csInf (eq50_weighted_values_nonempty I w s hk)
  rintro _ ⟨p, hp, rfl⟩
  exact eq50_fixed_cell_weighted_monic_sup_lower I w s hp

theorem eq50_fixed_cell_weighted_chebyshev_mul {d n m : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) (I : Set (UnitAddTorus (Fin d))) (w s : ℝ)
    {k j : LaurentModes d} (hk : k ∈ fixedCellLaurentGrade F n)
    (hj : j ∈ fixedCellLaurentGrade F m) :
    eq50FixedCellWeightedChebyshev F I w s (n + m) (k + j) ≤
      eq50FixedCellWeightedChebyshev F I w s n k * eq50FixedCellWeightedChebyshev F I w s m j := by
  let A := eq50FixedCellWeightedSupValues F I w s n k
  let B := eq50FixedCellWeightedSupValues F I w s m j
  let C := eq50FixedCellWeightedSupValues F I w s (n + m) (k + j)
  have nA : A.Nonempty := eq50_weighted_values_nonempty I w s hk
  have nB : B.Nonempty := eq50_weighted_values_nonempty I w s hj
  have bddS {l : ℕ} {i : LaurentModes d} : BddBelow (eq50FixedCellWeightedSupValues F I w s l i) :=
    eq50_weighted_values_bdd F I w s i
  have hA : 0 < sInf A := eq50_fixed_cell_weighted_chebyshev_pos I w s hk
  have hB : 0 < sInf B := eq50_fixed_cell_weighted_chebyshev_pos I w s hj
  have pair (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ B) : sInf C ≤ a * b := by
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨mon, h⟩ := eq50_fixed_cell_weighted_monic_mul cF I w s hp hq
    exact (csInf_le bddS ⟨p * q, mon, rfl⟩).trans h
  have z (a : ℝ) (ha : a ∈ A) : sInf C ≤ a * sInf B := by
    have ap : 0 < a := hA.trans_le (csInf_le bddS ha)
    have vb : sInf C / a ≤ sInf B := le_csInf nB (fun b hb =>
      (div_le_iff₀ ap).2 (by rw [mul_comm b a]; exact pair a ha b hb))
    exact ((div_le_iff₀ ap).1 vb).trans_eq (mul_comm _ _)
  have hh : sInf C / sInf B ≤ sInf A := le_csInf nA (fun a ha => (div_le_iff₀ hB).2 (z a ha))
  exact (div_le_iff₀ hB).1 hh

theorem eq50_fixed_cell_weighted_t_subadditive {d n m : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) (I : Set (UnitAddTorus (Fin d))) (w s : ℝ)
    {k j : LaurentModes d} (hk : k ∈ fixedCellLaurentGrade F n)
    (hj : j ∈ fixedCellLaurentGrade F m) :
    eq50FixedCellWeightedPrintedT F I w s (n + m) (k + j) ≤
      eq50FixedCellWeightedPrintedT F I w s n k + eq50FixedCellWeightedPrintedT F I w s m j := by
  have hA := eq50_fixed_cell_weighted_chebyshev_pos I w s hk
  have hB := eq50_fixed_cell_weighted_chebyshev_pos I w s hj
  have hC := eq50_fixed_cell_weighted_chebyshev_pos I w s (add_mem_laurent_grade cF hk hj)
  have h := Real.log_le_log hC (eq50_fixed_cell_weighted_chebyshev_mul cF I w s hk hj)
  unfold eq50FixedCellWeightedPrintedT
  rwa [Real.log_mul hA.ne' hB.ne'] at h

/-- Positive integer multiples remain in the authentic grade and obey the same homogeneous bound. -/
theorem eq50_fixed_cell_weighted_t_positive_multiple {d n : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) (I : Set (UnitAddTorus (Fin d))) (w s : ℝ)
    {k : LaurentModes d} (hk : k ∈ fixedCellLaurentGrade F n) {r : ℕ} (hr : 0 < r) :
    r • k ∈ fixedCellLaurentGrade F (r * n) ∧
      eq50FixedCellWeightedPrintedT F I w s (r * n) (r • k) ≤
        (r : ℝ) * eq50FixedCellWeightedPrintedT F I w s n k := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  clear hr
  induction r' with
  | zero => simpa using (And.intro hk
      (le_rfl : eq50FixedCellWeightedPrintedT F I w s n k ≤ eq50FixedCellWeightedPrintedT F I w s
        n k))
  | succ r' ih =>
      have hG := add_mem_laurent_grade cF ih.1 hk
      have hL := (eq50_fixed_cell_weighted_t_subadditive cF I w s ih.1 hk).trans (add_le_add ih.2
        le_rfl)
      exact ⟨by simpa only [Nat.succ_mul, succ_nsmul] using hG,
        by simpa only [Nat.succ_mul, succ_nsmul, Nat.cast_succ, add_mul, one_mul] using hL⟩

end C181Broader
