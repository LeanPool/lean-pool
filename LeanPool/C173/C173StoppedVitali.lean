/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Measure-level convergence of normalized fixed-radius likelihoods. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C173.Call21

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Convergence in measure under one finite reference measure plus a uniform
second norm bound gives strong L¹ convergence and a square-integrable limit. -/
theorem vitali_L1_of_L2 [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {r : Ω → ℝ} {B : ℝ≥0∞}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hB : B < ∞)
    (h2 : ∀ n, eLpNorm (f n) 2 P ≤ B) (hlim : TendstoInMeasure P f atTop r) :
    MemLp r 2 P ∧ Tendsto (fun n ↦ eLpNorm (f n - r) 1 P) atTop (𝓝 0) := by
  have hr : MemLp r 2 P := by
    rw [memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)]
    exact (eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall h2) hlim hf).trans_lt hB
  have hUI : UnifIntegrable f 1 P := by
    unfold UnifIntegrable
    have hsmall : Tendsto (fun x : ℝ≥0∞ ↦ B * x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) :=
      ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hB.ne (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
      (fun _ ↦ zero_le) ?_
    intro δ
    refine iSup_le fun n ↦ iSup_le fun s ↦ iSup_le fun hs ↦ ?_
    have hlocal := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := P.restrict s) (p := 1) (q := 2) (by norm_num) (hf n).restrict
    rw [Measure.restrict_apply_univ,
      show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] at hlocal
    exact hlocal.trans (mul_le_mul'
      ((eLpNorm_mono_measure (f n) Measure.restrict_le_self).trans (h2 n))
      (ENNReal.rpow_le_rpow hs (by norm_num)))
  exact ⟨hr, tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hf
    (hr.mono_exponent (by norm_num)) hUI hlim⟩

/-- Strong L¹ of nonnegative normalized approximants implies normalization
of the nonnegative limit, not vice versa. Includes the real L¹ formulation. -/
theorem normalized_real_L1 {f : ℕ → Ω → ℝ} {r : Ω → ℝ}
    (hf : ∀ n, Integrable (f n) P) (hr : Integrable r P)
    (hn : ∀ n, (∫ x, f n x ∂P) = 1) (hrpos : ∀ᵐ x ∂P, 0 ≤ r x)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n - r) 1 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |f n x - r x| ∂P) atTop (𝓝 0) ∧
    (∫ x, r x ∂P) = 1 ∧ P.withDensity (fun x ↦ ENNReal.ofReal (r x)) univ = 1 := by
  have hI := tendsto_integral_of_L1' r (Eventually.of_forall hf) hlim
  have hnorm : (∫ x, r x ∂P) = 1 :=
    tendsto_nhds_unique hI (by simpa only [hn] using tendsto_const_nhds (x := (1 : ℝ)))
  have henc (n : ℕ) :
      eLpNorm (f n - r) 1 P = ENNReal.ofReal (∫ x, |f n x - r x| ∂P) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (((hf n).sub hr).aestronglyMeasurable),
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hf n).sub hr)]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  refine ⟨?_, hnorm, ?_⟩
  · simpa only [Function.comp_def, henc, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] using hreal
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hr hrpos, hnorm, ENNReal.ofReal_one]

/-- Bounded moving tests transfer under strong L¹ of the weights. This works
on the same reference probability without assuming any grid bridge law. -/
theorem bounded_test_transfer {f : ℕ → Ω → ℝ} {r : Ω → ℝ}
    (hf : ∀ n, Integrable (f n) P) (hr : Integrable r P)
    (hL1 : Tendsto (fun n ↦ ∫ x, |f n x - r x| ∂P) atTop (𝓝 0))
    {F : ℕ → Ω → ℝ} {G : Ω → ℝ} {M : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hM : ∀ n, ∀ᵐ x ∂P, ‖F n x‖ ≤ M)
    (hFG : ∀ᵐ x ∂P, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n ↦ ∫ x, f n x * F n x ∂P) atTop (𝓝 (∫ x, r x * G x ∂P)) := by
  have hA (n : ℕ) := ((hf n).sub hr).mul_bdd (hF n) (hM n)
  have hC (n : ℕ) := hr.mul_bdd (hF n) (hM n)
  have hsmall : Tendsto (fun n ↦ ∫ x, (f n x - r x) * F n x ∂P) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ M * ∫ x, |f n x - r x| ∂P)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hL1)
      (fun _ ↦ norm_nonneg _) ?_
    intro n
    calc
      ‖∫ x, (f n x - r x) * F n x ∂P‖ ≤ ∫ x, ‖(f n x - r x) * F n x‖ ∂P :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * |f n x - r x| ∂P := by
        apply integral_mono_ae (hA n).norm (((hf n).sub hr).abs.const_mul M)
        filter_upwards [hM n] with x hx
        rw [norm_mul, Real.norm_eq_abs]
        change |f n x - r x| * ‖F n x‖ ≤ M * |f n x - r x|
        rw [mul_comm |f n x - r x|]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = M * ∫ x, |f n x - r x| ∂P := integral_const_mul _ _
  have hbase : Tendsto (fun n ↦ ∫ x, r x * F n x ∂P) atTop (𝓝 (∫ x, r x * G x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖r x‖ * M)
      (fun n ↦ hr.aestronglyMeasurable.mul (hF n)) (hr.norm.mul_const M) ?_ ?_
    · intro n
      filter_upwards [hM n] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    · filter_upwards [hFG] with x hx
      exact tendsto_const_nhds.mul hx
  have hsum := hsmall.add hbase
  have heq (n : ℕ) :
      (∫ x, (f n x - r x) * F n x ∂P) + (∫ x, r x * F n x ∂P) =
        ∫ x, f n x * F n x ∂P := by
    change (∫ x, (f n - r) x * F n x ∂P) + _ = _
    rw [← integral_add (hA n) (hC n)]
    congr 1
    funext x
    simp only [Pi.sub_apply]
    ring
  simpa only [heq, zero_add] using hsum


/-- Transfer bounded moving tests under the encoded tilted measures on the
same reference space. The encodings are not used as real weights until
finiteness and a.e. measurability justify that conversion. -/
theorem bounded_withDensity_transfer {q : ℕ → Ω → ℝ≥0∞} {r : Ω → ℝ}
    (hq : ∀ n, AEMeasurable (q n) P) (hqfin : ∀ n, ∀ᵐ w ∂P, q n w < ∞)
    (hf : ∀ n, Integrable (fun w ↦ (q n w).toReal) P)
    (hr : Integrable r P) (hrpos : ∀ᵐ w ∂P, 0 ≤ r w)
    (hL1 : Tendsto (fun n ↦ ∫ w, |(q n w).toReal - r w| ∂P) atTop (𝓝 0))
    {F : ℕ → Ω → ℝ} {G : Ω → ℝ} {M : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hM : ∀ n, ∀ᵐ w ∂P, ‖F n w‖ ≤ M)
    (hFG : ∀ᵐ w ∂P, Tendsto (fun n ↦ F n w) atTop (𝓝 (G w))) :
    Tendsto (fun n ↦ ∫ w, F n w ∂(P.withDensity (q n))) atTop
      (𝓝 (∫ w, G w ∂(P.withDensity (fun w ↦ ENNReal.ofReal (r w))))) := by
  have hq' (n : ℕ) :
      (∫ w, F n w ∂(P.withDensity (q n))) = ∫ w, (q n w).toReal * F n w ∂P := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hq n) (hqfin n)]
    rfl
  have hr' :
      (∫ w, G w ∂(P.withDensity (fun w ↦ ENNReal.ofReal (r w)))) = ∫ w, r w * G w ∂P := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hr.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hrpos] with w hw
    rw [ENNReal.toReal_ofReal hw, smul_eq_mul]
  simpa only [hq', hr'] using bounded_test_transfer hf hr hL1 hF hM hFG

end C173.Call21
