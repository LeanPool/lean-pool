/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.RegPredictable
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Fields
import LeanPool.FPPFluctuations.Lattice.RegGain.Posterior
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A collision sum with a small exceptional mass gives the variance lower bound. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- A finite extended variance bound also gives the second moment and the real variance bound. -/
theorem regGain_memLp_variance_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : AEMeasurable T P)
    {A : ℝ} (hA : 0 ≤ A) (hV : evariance T P ≤ ENNReal.ofReal A) :
    MemLp T 2 P ∧ variance T P ≤ A := by
  have he : evariance T P < ⊤ := hV.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(evariance_lt_top_iff_memLp hT.aestronglyMeasurable).1 he, ?_⟩
  unfold variance
  simpa only [ENNReal.toReal_ofReal hA] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hV

private theorem regGain_covariance_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T V : Ω → ℝ}
    (hT : MemLp T 2 P) (hV : MemLp V 2 P) (hcov : 0 ≤ covariance T V P) :
    covariance T V P ^ 2 ≤ variance T P * variance V P := by
  let X (ω : Ω) := T ω - ∫ ξ, T ξ ∂P
  let Y (ω : Ω) := V ω - ∫ ξ, V ξ ∂P
  have hX : MemLp X 2 P := hT.sub (memLp_const _)
  have hY : MemLp Y 2 P := hV.sub (memLp_const _)
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := P) Real.HolderConjugate.two_two
    (f := X) (g := Y) (by simpa using hX) (by simpa using hY)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hh
  have hle : covariance T V P ≤ Real.sqrt (variance T P) * Real.sqrt (variance V P) := by
    calc
      covariance T V P = ∫ ω, X ω * Y ω ∂P := rfl
      _ ≤ ∫ ω, |X ω| * |Y ω| ∂P := integral_mono (hX.integrable_mul hY)
        (hX.norm.integrable_mul hY.norm) (fun ω => by rw [← abs_mul]; exact le_abs_self _)
      _ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := hh
      _ = _ := by rw [variance_eq_integral hT.aemeasurable, variance_eq_integral hV.aemeasurable]
  have hs := pow_le_pow_left₀ hcov hle 2
  rwa [mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)] at hs

section

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
variable (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
variable (μ : PtNorm 1) (η t : ℝ) (v : ℝ≥0) (n b : ℕ)
variable (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t))
variable (hγ : ∀ w, MeasurableSet {ω | γ ω = w})

local notation "T" => (fun ω => (passageTime ω 0 (regTarget n t) : ℝ))
local notation "I" => regMiddle n
local notation "Y" => regHeights μ η n t
local notation "U" => regVarianceTest F P μ η t v n b γ
local notation "S" => (∑ i ∈ I, ∑ y ∈ Y i, ∫ ω, regPosterior P γ i y ω ^ 2 ∂P)

include hγ in
private theorem regGain_memLp_varianceTest (i : ℤ) : MemLp (U i) 2 P :=
  (memLp_two_iff_integrable_sq
    (reg_integrable_varianceTest F P μ η t v n b γ hγ i).aestronglyMeasurable).2
    (reg_integrable_varianceTest_sq F P μ η t v n b γ hγ i)

include hP hγ in
/-- The factor lost to the bad event is at most one half of the sum of collision masses. -/
theorem regGain_variance_lower (hb : 1 ≤ b) (hT : MemLp T 2 P)
    (hp : ∀ᵐ ω ∂P, (γ ω).IsPath) (E : Set (Config 1)) (hE : MeasurableSet E)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hgood : ∀ i ∈ I, ∀ᵐ ω ∂P, ω ∉ E → ∀ y ∈ Y i,
      regFirstHit i (γ ω) = some (vtx i y) → c * (b : ℝ) ≤ (regHeavyIn v i y b ω (γ ω) : ℝ))
    (hcolumn : ∀ i ∈ I,
      a * (∑ y ∈ Y i, ∫ ω, regPosterior P γ i y ω * (regHeavyIn v i y b ω (γ ω) : ℝ) ∂P) ≤
        covariance T (U i) P)
    (hS : 0 < S) (hbad : ((regMiddle n).card : ℝ) * P.real E ≤ S / 2) :
    ((a * c / 2) ^ 2 / 20000) * S / (b : ℝ) ^ 2 ≤ variance T P := by
  let V (ω : Config 1) := ∑ i ∈ I, U i ω
  let A (i : ℤ) : ℝ := ∑ y ∈ Y i, ∫ ω, regPosterior P γ i y ω ^ 2 ∂P
  have hb₀ : 0 < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV : MemLp V 2 P := by
    exact memLp_finsetSum _ fun i _ => regGain_memLp_varianceTest F P μ η t v n b γ hγ i
  obtain ⟨_, _, hmean, hsq⟩ := reg_integral_variance_test_sq_le F P hP μ v η t n b hb γ hγ
  have hvar : variance V P ≤ 20000 * (b : ℝ) ^ 4 * S := by
    rw [variance_of_integral_eq_zero hV.aemeasurable hmean]
    exact hsq
  have hlocal (i : ℤ) (hi : i ∈ I) :
      a * (c * (b : ℝ)) * (A i - P.real E) ≤ covariance T (U i) P := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (regGain_column_heavy_lower P γ hγ hp v i b (Y i) E hE (by positivity) (hgood i hi))
      ha.le).trans (hcolumn i hi)
  have hsum : a * (c * (b : ℝ)) * (S - ((regMiddle n).card : ℝ) * P.real E) ≤ covariance T V P := by
    rw [covariance_fun_sum_right'
      (fun i _ => regGain_memLp_varianceTest F P μ η t v n b γ hγ i) hT]
    have hh := Finset.sum_le_sum hlocal
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hh
    exact hh
  have hcov : (a * c / 2) * (b : ℝ) * S ≤ covariance T V P := by
    calc
      _ = a * (c * (b : ℝ)) * (S / 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith only [hbad]) (by positivity)).trans hsum
  have hcov₀ : 0 ≤ covariance T V P := (by positivity : 0 ≤ (a * c / 2) * (b : ℝ) * S).trans hcov
  have hcs := (pow_le_pow_left₀ (by positivity) hcov 2).trans
    ((regGain_covariance_sq_le P hT hV hcov₀).trans (mul_le_mul_of_nonneg_left hvar
      (variance_nonneg T P)))
  have hcancel : 0 < 20000 * (b : ℝ) ^ 4 * S := by positivity
  apply (mul_le_mul_iff_left₀ hcancel).1
  calc
    _ = ((a * c / 2) * (b : ℝ) * S) ^ 2 := by field_simp
    _ ≤ _ := by convert hcs using 1

end

end FPPLattice
