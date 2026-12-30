/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.ConjugatingWeights
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

/-! Squared exponential envelopes on the disjoint threshold half-lines. -/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The exponential and polynomial envelope for the packed Fredholm factors. -/
noncomputable def packedFactorsEnvelope {m : ℕ} (b : Fin m → ℝ) (c : ℝ)
    (u : Fin m × ℝ) : ℝ :=
  Real.exp (-c * (u.2 - b u.1)) * (1 + u.2 ^ 2) ^ (m + 1)

theorem packedFactors_envelope_nonneg {m : ℕ} (b : Fin m → ℝ) (c : ℝ) (u : Fin m × ℝ) :
    0 ≤ packedFactorsEnvelope b c u := by
  unfold packedFactorsEnvelope
  positivity

theorem packedFactors_weight_le {m : ℕ} (ξ : Fin m → ℝ) (u : Fin m × ℝ) :
    packedConjugatingWeight ξ u ≤ (1 + u.2 ^ 2) ^ (m + 1) := by
  unfold packedConjugatingWeight
  exact pow_le_pow_right₀ (by linarith only [sq_nonneg u.2])
    (Nat.succ_le_succ (by simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (s := (Finset.univ : Finset (Fin m))) (fun i => ξ i < ξ u.1)))

theorem packedFactors_ae_threshold {m : ℕ} (b : Fin m → ℝ) :
    ∀ᵐ u ∂fredholmMeasure b, u ∈ Fredholm.thresholdSet b :=
  ae_restrict_mem (Fredholm.measurableSet_thresholdSet b)

private theorem packedFactors_integrable_sections {m : ℕ} (b : Fin m → ℝ)
    {f : Fin m × ℝ → ℝ} (hf : Measurable f)
    (hi : ∀ i, IntegrableOn (fun x => f (i, x)) (Ioi (b i))) :
    Integrable f (fredholmMeasure b) := by
  change IntegrableOn f (Fredholm.thresholdSet b) (Measure.count.prod volume)
  rw [← integrable_indicator_iff (Fredholm.measurableSet_thresholdSet b)]
  apply (integrable_prod_iff
    (hf.indicator (Fredholm.measurableSet_thresholdSet b)).aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun i => ?_, Integrable.of_finite⟩
  have he : (fun x => (Fredholm.thresholdSet b).indicator f (i, x)) =
      (Ioi (b i)).indicator (fun x => f (i, x)) := by
    funext x
    by_cases hx : b i < x <;>
      simp only [Set.indicator, Fredholm.thresholdSet, mem_ofPred_eq, mem_Ioi, hx, ite_true,
        ite_false]
  rw [he, integrable_indicator_iff measurableSet_Ioi]
  exact hi i

private theorem packedFactors_polynomial_isBigO (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ => (1 + x ^ 2) ^ n) =O[atTop] fun x => Real.exp (c * x) := by
  have hpow : (fun x : ℝ => x ^ (2 * n)) =O[atTop] fun x => Real.exp (c * x) :=
    (isLittleO_pow_exp_pos_mul_atTop (2 * n) hc).isBigO
  refine (IsBigO.of_bound (2 ^ n) ?_).trans hpow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx 2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hx)
    _),
    pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hx2]) _

theorem packedFactors_square_envelope {m : ℕ} (b : Fin m → ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u => packedFactorsEnvelope b c u ^ 2) (fredholmMeasure b) := by
  apply packedFactors_integrable_sections
  · apply measurable_from_prod_countable_right
    intro i
    unfold packedFactorsEnvelope
    fun_prop
  · intro i
    have hpoly : Continuous (fun x : ℝ => (1 + x ^ 2) ^ ((m + 1) * 2)) := by fun_prop
    have hi := integrableOn_exp_neg_mul_of_isBigO_exp (c := b i)
      (hpoly.continuousOn.locallyIntegrableOn measurableSet_Ici)
      (packedFactors_polynomial_isBigO ((m + 1) * 2) hc) (show c < 2 * c by linarith)
    refine ((hi.mono_set Ioi_subset_Ici_self).const_mul (Real.exp (2 * c * b i))).congr ?_
    apply ae_of_all
    intro x
    change Real.exp (2 * c * b i) *
      (Real.exp (-(2 * c) * x) * (1 + x ^ 2) ^ ((m + 1) * 2)) =
      (Real.exp (-c * (x - b i)) * (1 + x ^ 2) ^ (m + 1)) ^ 2
    rw [← mul_assoc, ← Real.exp_add, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring

theorem packedFactors_norm_of_bound {m : ℕ} (b : Fin m → ℝ) {c A : ℝ} (hc : 0 < c)
    (hA : 0 ≤ A) {f : Fin m × ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ u ∈ Fredholm.thresholdSet b, |f u| ≤ A * packedFactorsEnvelope b c u) :
    MemLp f 2 (fredholmMeasure b) ∧
      factorL2 (fredholmMeasure b) f ≤ A * factorL2 (fredholmMeasure b)
        (packedFactorsEnvelope b c) := by
  have hD := (packedFactors_square_envelope b hc).const_mul (A ^ 2)
  have hle : ∀ᵐ u ∂fredholmMeasure b, f u ^ 2 ≤ A ^ 2 * packedFactorsEnvelope b c u ^ 2 := by
    filter_upwards [packedFactors_ae_threshold b] with u hu
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hbound u hu) 2
  have hi : Integrable (fun u => f u ^ 2) (fredholmMeasure b) :=
    hD.mono' (hf.pow_const 2).aestronglyMeasurable
      (hle.mono fun u hu => (Real.norm_of_nonneg (sq_nonneg _) : ‖f u ^ 2‖ = _).symm ▸ hu)
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi, ?_⟩
  unfold factorL2
  have hI := integral_mono_ae hi hD hle
  rw [integral_const_mul] at hI
  refine (Real.sqrt_le_sqrt hI).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]

end KPZDirectedLandscape.KPZFixedPoint
