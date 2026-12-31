/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeStoppedWeightLimit
public import LeanPool.C173.C173StoppedVitali

/-! The L¹ endpoint for the actual fixed-radius grid density for Eq. (19). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace C173.Call21

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The grid density with the native initial Gibbs factor, stopped heights,
and literal Brownian increments; no modification of the grid model. -/
def gridDensity (path : GibbsQuarticPath P K 0 0 T) (u R τ : ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) : Ω → ℝ≥0∞ :=
  Call01.gridWeight (Call11.initialWeight path u) (fun j ↦ t (j+1) - t j)
    (fun j ↦ Call11.stoppedHeight path u R τ (t j) (t j).coe_nonneg)
    (fun j ↦ Call01.rawIncrement path (t j) (t (j+1))) n

private theorem gridDensity_eq (path : GibbsQuarticPath P K 0 0 T) (u R τ : ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) :
    gridDensity path u R τ t n w =
      ENNReal.ofReal ((gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
        Real.exp (nativeStoppedLog path u R τ t n w)) :=
  nativeStoppedWeight_eq_exp path u R τ t n w

/-- Literal encoded grid weights are finite everywhere and a.e. measurable. -/
theorem gridDensity_finite_measurable (path : GibbsQuarticPath P K 0 0 T) (u R τ : ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) :
    (∀ w, gridDensity path u R τ t n w < ∞) ∧
      AEMeasurable (gridDensity path u R τ t n) P := by
  have he : gridDensity path u R τ t n = fun w ↦
      ENNReal.ofReal ((gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
        Real.exp (nativeStoppedLog path u R τ t n w)) :=
    funext (gridDensity_eq path u R τ t n)
  rw [he]
  exact ⟨fun _ ↦ ENNReal.ofReal_lt_top, (aemeasurable_const.mul
    (Real.continuous_exp.measurable.comp_aemeasurable
      (nativeStoppedLog_aemeasurable path u R τ t n))).ennreal_ofReal⟩

/-- A finite second moment of an encoded density is the square of the L²
seminorm of its literal real values. -/
theorem real_grid_L2_of_encoded {q : Ω → ℝ≥0∞} (hm : AEMeasurable q P)
    (hfinite : ∀ w, q w < ∞) {C : ℝ≥0∞} (hC : (∫⁻ w, q w ^ 2 ∂P) ≤ C) :
    eLpNorm (fun w ↦ (q w).toReal) 2 P ≤ C ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.ennreal_toReal.aestronglyMeasurable]
  have hpow (w : Ω) : ‖(q w).toReal‖ₑ ^ ((2 : ℝ≥0∞).toReal) = q w ^ 2 := by
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hfinite w).ne]
  simp_rw [hpow, ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow hC (by norm_num)

/-- The actual stopped limiting likelihood is square integrable, is the
strong L¹ limit of its grids, and has mass one. Its mass is a conclusion.
The encoded finite-grid square bound is the separately verified input. -/
theorem native_stopped_L1_and_mass [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) {a u R τ : ℝ}
    (ha : 0 < a) (hT : 0 < T) (hu : 0 ≤ u) (hR : 0 < R) (hτ : 0 < τ)
    (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ k, StrictMono (t k)) (h0 : ∀ k, t k 0 = 0)
    (hend : ∀ k, (t k (n k) : ℝ) = τ) (hδ : ∀ k, 0 ≤ δ k)
    (hm : ∀ k j, j < n k → (t k (j + 1) : ℝ) - t k j ≤ δ k)
    (hlim : Tendsto δ atTop (𝓝 0)) {C : ℝ≥0∞} (hC : C < ∞)
    (h2 : ∀ k, (∫⁻ w, gridDensity path u R τ (t k) (n k) w ^ 2 ∂P) ≤ C) :
    let f := fun k w ↦ (gridDensity path u R τ (t k) (n k) w).toReal
    let r := nativeStoppedWeight path u R τ
    MemLp r 2 P ∧ (∀ k, Integrable (f k) P) ∧
      Tendsto (fun k ↦ ∫ w, |f k w - r w| ∂P) atTop (𝓝 0) ∧
      (∫ w, r w ∂P) = 1 ∧ P.withDensity (fun w ↦ ENNReal.ofReal (r w)) univ = 1 := by
  let q := fun k ↦ gridDensity path u R τ (t k) (n k)
  let f := fun k w ↦ (q k w).toReal
  let r := nativeStoppedWeight path u R τ
  change MemLp r 2 P ∧ (∀ k, Integrable (f k) P) ∧ _ ∧ _ ∧ _
  have hfinite (k) := (gridDensity_finite_measurable path u R τ (t k) (n k)).1
  have hq (k) := (gridDensity_finite_measurable path u R τ (t k) (n k)).2
  have hf (k) : AEStronglyMeasurable (f k) P := (hq k).ennreal_toReal.aestronglyMeasurable
  have he2 (k) : eLpNorm (f k) 2 P ≤ C ^ (1 / 2 : ℝ) :=
    real_grid_L2_of_encoded (hq k) (hfinite k) (h2 k)
  have hb : C ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.ne
  have htm : TendstoInMeasure P f atTop r :=
    native_stopped_weight_tendstoInMeasure path hT u R hR.le hτ
      (fun k ↦ (ht k).monotone) (fun k ↦ by simp [h0 k]) hend hδ hm hlim
  obtain ⟨hr2, hL1⟩ := vitali_L1_of_L2 hf hb he2 htm
  have hfi (k) : Integrable (f k) P := by
    have hMem : MemLp (f k) 2 P := by
      rw [memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)]
      exact (he2 k).trans_lt hb
    exact memLp_one_iff_integrable.mp (hMem.mono_exponent (by norm_num))
  have hri : Integrable r P := memLp_one_iff_integrable.mp (hr2.mono_exponent (by norm_num))
  have hmass (k) : P.withDensity (q k) univ = 1 :=
    ((Call11.stopped_grid_with_doubled path ha hT hu hco (ht k) (h0 k) (n k)).1).1
  have hmean (k) : (∫ w, f k w ∂P) = 1 := by
    have he : ENNReal.ofReal (∫ w, f k w ∂P) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hfi k)
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      have heq : (fun w ↦ ENNReal.ofReal (f k w)) = q k :=
        funext fun w ↦ ENNReal.ofReal_toReal (hfinite k w).ne
      rw [heq]
      simpa only [Measure.restrict_univ] using
        (withDensity_apply (q k) MeasurableSet.univ).symm.trans (hmass k)
    have htoreal := congrArg ENNReal.toReal he
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.toReal_one] at htoreal
  have hrpos : ∀ᵐ w ∂P, 0 ≤ r w := by
    apply Eventually.of_forall
    intro w
    have hz (v : ι → ℝ) : 0 ≤ gibbsNormalizer v 0 K T :=
      integral_nonneg (fun _ ↦ Real.exp_nonneg _)
    exact mul_nonneg (div_nonneg (hz _) (hz _)) (Real.exp_nonneg _)
  obtain ⟨hconv, hmeanR, hmassR⟩ := normalized_real_L1 hfi hri hmean hrpos hL1
  exact ⟨hr2, hfi, hconv, hmeanR, hmassR⟩

end C173.Call21
