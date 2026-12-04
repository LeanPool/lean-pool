/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.PhysicalRankOnePauli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Physical Moment Trace for the accepted finite-energy statements. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter InnerProductSpace FourierTransform
open scoped ENNReal ComplexConjugate ComplexOrder
namespace CXS6105f.DirichletCore
open HalflineGround

/-- Monotone bounded form diagonals compute the full extended sum as the
supremum of cutoff diagonal sums, including infinity. No domain/spectral
identification is assumed here. -/
theorem tsum_iSup_of_monotone {ι : Type*} (F : ℕ → ι → ℝ≥0∞)
    (hF : ∀ i, Monotone (fun n => F n i)) :
    (∑' i, ⨆ n, F n i) = ⨆ n, ∑' i, F n i := by
  let : MeasurableSpace ι := ⊤
  have hm : Monotone F := by
    intro m n hmn i
    exact hF i hmn
  simpa only [lintegral_count] using
    (lintegral_iSup (μ := Measure.count) (fun _ => Measurable.of_discrete) hm)


lemma zeroExtendLp_smul (c : ℂ) (F : HL2) : zeroExtendLp (c • F) = c • zeroExtendLp F := by
  apply Lp.ext
  have hhalf := Lp.coeFn_smul c F
  have hline : zeroExtend (c • F) =ᵐ[volume] (fun x => c • zeroExtend F x) := by
    change ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), (c • F) x = c • F x at hhalf
    rw [ae_restrict_iff' measurableSet_Ioi] at hhalf
    filter_upwards [hhalf] with x hx
    by_cases hp : x ∈ Ioi (0 : ℝ)
    · simp only [zeroExtend, indicator_of_mem hp]
      exact hx hp
    · simp [zeroExtend,hp]
  filter_upwards [zeroExtendLp_coeFn (c • F), Lp.coeFn_smul c (zeroExtendLp F),
    zeroExtendLp_coeFn F, hline] with x h1 h2 h3 h4
  rw [h1,h2]
  change zeroExtend (c • F) x = c • zeroExtendLp F x
  rw [h3,h4]

lemma physicalWavefunction_smul_ae (c : ℂ) (F : HL2) :
    physicalWavefunction (c • F) =ᵐ[volume] (fun q => c • physicalWavefunction F q) := by
  have hs : (𝓕⁻ (zeroExtendLp (c • F)) : Lp ℂ 2 (volume : Measure ℝ)) =
      c • (𝓕⁻ (zeroExtendLp F) : Lp ℂ 2 (volume : Measure ℝ)) := by
    rw [zeroExtendLp_smul]
    exact fourierInv_smul c (zeroExtendLp F)
  have hc := Lp.coeFn_smul c (𝓕⁻ (zeroExtendLp F) : Lp ℂ 2 (volume : Measure ℝ))
  have hscale : (2*Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have ht := (Measure.quasiMeasurePreserving_smul volume hscale).ae hc
  filter_upwards [ht] with q hq
  simp only [physicalWavefunction,hs]
  have h := hq
  simp only [smul_eq_mul] at h ⊢
  rw [show q / (2*Real.pi) = (2*Real.pi)⁻¹*q by ring, h]
  change _ * (c * _) = c * (_ * _)
  ring

/-- Extended literal coordinate moment. Divergent moments retain infinity. -/
def extendedMoment (μ : Measure ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x^2 * ‖f x‖^2) ∂μ

/-- Bounded spectral truncation of the coordinate-square form. -/
def truncatedMoment (μ : Measure ℝ) (n : ℕ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (min (x^2) (n : ℝ) * ‖f x‖^2) ∂μ

lemma extendedMoment_congr {μ : Measure ℝ} {f h : ℝ → ℂ} (heq : f =ᵐ[μ] h) :
    extendedMoment μ f = extendedMoment μ h :=
  lintegral_congr_ae (heq.mono fun x hx => by simp only [hx])

lemma extendedMoment_smul (μ : Measure ℝ) (c : ℂ) (f : ℝ → ℂ) :
    extendedMoment μ (fun x => c • f x) =
      ENNReal.ofReal (‖c‖^2) * extendedMoment μ f := by
  unfold extendedMoment
  simp only [norm_smul, mul_pow]
  have he (x : ℝ) : x^2 * (‖c‖^2 * ‖f x‖^2) = ‖c‖^2 * (x^2 * ‖f x‖^2) := by ring
  simp_rw [he, ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma truncatedMoment_smul (μ : Measure ℝ) (n : ℕ) (c : ℂ) (f : ℝ → ℂ) :
    truncatedMoment μ n (fun x => c • f x) =
      ENNReal.ofReal (‖c‖^2) * truncatedMoment μ n f := by
  unfold truncatedMoment
  simp only [norm_smul, mul_pow]
  have he (x : ℝ) : min (x^2) (n : ℝ) * (‖c‖^2 * ‖f x‖^2) =
      ‖c‖^2 * (min (x^2) (n : ℝ) * ‖f x‖^2) := by ring
  simp_rw [he, ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma extendedMoment_eq_iSup_truncated {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    extendedMoment μ f = ⨆ n : ℕ, truncatedMoment μ n f := by
  have hmeas (n : ℕ) : AEMeasurable
      (fun x => ENNReal.ofReal (min (x^2) (n : ℝ) * ‖f x‖^2)) μ := by
    exact (((aemeasurable_id.pow_const 2).min aemeasurable_const).mul
      (hf.norm.aemeasurable.pow_const 2)).ennreal_ofReal
  have hmono : ∀ᵐ x ∂μ, Monotone
      (fun n : ℕ => ENNReal.ofReal (min (x^2) (n : ℝ) * ‖f x‖^2)) := by
    filter_upwards [] with x m n hmn
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (min_le_min_left _ (by exact_mod_cast hmn)) (sq_nonneg _)
  have he (x : ℝ) : (⨆ n : ℕ, ENNReal.ofReal (min (x^2) (n : ℝ) * ‖f x‖^2)) =
      ENNReal.ofReal (x^2*‖f x‖^2) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    · obtain ⟨n,hn⟩ := exists_nat_gt (x^2)
      apply le_iSup_of_le n
      rw [min_eq_left hn.le]
  unfold extendedMoment truncatedMoment
  simp_rw [← he]
  exact lintegral_iSup' hmeas hmono

lemma extendedMoment_eq_integral {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : Integrable (fun x => x ^ 2 * ‖f x‖ ^ 2) μ) :
    extendedMoment μ f = ENNReal.ofReal (∫ x, x^2*‖f x‖^2 ∂μ) := by
  exact (ofReal_integral_eq_lintegral_ofReal hf
    (Eventually.of_forall (fun x => by positivity))).symm

/-- Physical positive traces defined by monotone bounded coordinate forms on
the positive square root of a density. Claims require density positivity; the
total definitions alone do not impose it. Divergent traces retain infinity. -/
def physicalEnergyTrace {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    (G : HL2 →L[ℂ] HL2) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∑' k, truncatedMoment halfline n (C112.Hilbert.positiveOperatorSqrt G (b k))
/-- The supremum of truncated position moments of the density square root in a Hilbert basis. -/
def physicalPositionTrace {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    (G : HL2 →L[ℂ] HL2) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∑' k, truncatedMoment volume n
    (physicalWavefunction (C112.Hilbert.positiveOperatorSqrt G (b k)))

lemma extendedPhysicalEnergy_smul (c : ℂ) (F : HL2) :
    extendedMoment halfline (fun x => (c • F : HL2) x) =
      ENNReal.ofReal (‖c‖ ^ 2) * extendedMoment halfline F := by
  rw [extendedMoment_congr (Lp.coeFn_smul c F)]
  exact extendedMoment_smul halfline c F
lemma extendedPhysicalPosition_smul (c : ℂ) (F : HL2) :
    extendedMoment volume (physicalWavefunction (c • F)) =
      ENNReal.ofReal (‖c‖^2)*extendedMoment volume (physicalWavefunction F) := by
  rw [extendedMoment_congr (physicalWavefunction_smul_ae c F)]
  exact extendedMoment_smul volume c _

lemma truncatedMoment_congr {μ : Measure ℝ} {n : ℕ} {f h : ℝ → ℂ} (heq : f =ᵐ[μ] h) :
    truncatedMoment μ n f = truncatedMoment μ n h :=
  lintegral_congr_ae (heq.mono fun x hx => by simp only [hx])

lemma truncatedPhysicalEnergy_smul (n : ℕ) (c : ℂ) (F : HL2) :
    truncatedMoment halfline n (fun x => (c • F : HL2) x) =
      ENNReal.ofReal (‖c‖^2)*truncatedMoment halfline n F := by
  rw [truncatedMoment_congr (Lp.coeFn_smul c F)]
  exact truncatedMoment_smul halfline n c F
lemma truncatedPhysicalPosition_smul (n : ℕ) (c : ℂ) (F : HL2) :
    truncatedMoment volume n (physicalWavefunction (c • F)) =
      ENNReal.ofReal (‖c‖^2)*truncatedMoment volume n (physicalWavefunction F) := by
  rw [truncatedMoment_congr (physicalWavefunction_smul_ae c F)]
  exact truncatedMoment_smul volume n c _

/-- For normalized rank-one densities the actual monotone bounded-form E trace
is the literal extended physical orbital moment, in every Hilbert basis. -/
theorem physicalEnergyTrace_rankOne {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    {F : HL2} (hn : ‖F‖ = 1) :
    physicalEnergyTrace b (rankOne ℂ F F) = extendedMoment halfline F := by
  unfold physicalEnergyTrace
  rw [C112.Hilbert.normalized_rankOne_positiveOperatorSqrt hn]
  simp_rw [rankOne_apply, truncatedPhysicalEnergy_smul, norm_inner_symm F]
  simp_rw [ENNReal.tsum_mul_right, C112.Hilbert.tsum_ofReal_norm_sq_inner, hn]
  simpa only [one_pow, ENNReal.ofReal_one, one_mul] using
    (extendedMoment_eq_iSup_truncated (Lp.aestronglyMeasurable F)).symm

/-- The physical Q trace uses the full-line inverse Fourier coordinate;
normalization, projection and Parseval derive equality with the orbital moment. -/
theorem physicalPositionTrace_rankOne {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    {F : HL2} (hn : ‖F‖ = 1) :
    physicalPositionTrace b (rankOne ℂ F F) = extendedMoment volume (physicalWavefunction F) := by
  unfold physicalPositionTrace
  rw [C112.Hilbert.normalized_rankOne_positiveOperatorSqrt hn]
  simp_rw [rankOne_apply, truncatedPhysicalPosition_smul, norm_inner_symm F]
  simp_rw [ENNReal.tsum_mul_right, C112.Hilbert.tsum_ofReal_norm_sq_inner, hn]
  simpa only [one_pow, ENNReal.ofReal_one, one_mul] using (extendedMoment_eq_iSup_truncated
    (physicalWavefunction_memLp F).aestronglyMeasurable).symm

lemma truncatedMoment_monotone (μ : Measure ℝ) (f : ℝ → ℂ) :
    Monotone (fun n : ℕ => truncatedMoment μ n f) := by
  intro m n hmn
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (min_le_min_left _ (by exact_mod_cast hmn)) (sq_nonneg _)

/-- Each coordinate cutoff is a genuine bounded quadratic moment on L2. -/
lemma truncatedMoment_le_norm {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 μ) (n : ℕ) :
    truncatedMoment μ n f ≤ ENNReal.ofReal (n : ℝ)*ENNReal.ofReal (∫ x, ‖f x‖^2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => sq_nonneg _))]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- Monotone bounded-form trace agrees with the nonnegative full moment sum. -/
theorem physicalEnergyTrace_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    (G : HL2 →L[ℂ] HL2) :
    physicalEnergyTrace b G = ∑' k, extendedMoment halfline
      (C112.Hilbert.positiveOperatorSqrt G (b k)) := by
  unfold physicalEnergyTrace
  simp_rw [extendedMoment_eq_iSup_truncated (Lp.aestronglyMeasurable _)]
  exact (tsum_iSup_of_monotone _ (fun k => truncatedMoment_monotone _ _)).symm

theorem physicalPositionTrace_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    (G : HL2 →L[ℂ] HL2) :
    physicalPositionTrace b G = ∑' k, extendedMoment volume
      (physicalWavefunction (C112.Hilbert.positiveOperatorSqrt G (b k))) := by
  unfold physicalPositionTrace
  simp_rw [extendedMoment_eq_iSup_truncated (physicalWavefunction_memLp _).aestronglyMeasurable]
  exact (tsum_iSup_of_monotone _ (fun k => truncatedMoment_monotone _ _)).symm

end CXS6105f.DirichletCore
