/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126SingularConditionalConcavityDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumConditionalRangeJoinDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumBinaryMixingUpperDraft
public import LeanPool.CyclicCompressionKMS.C126QuantumJordanMixtureDraft

/-!
Actual finite-dimensional conditional entropy continuity in nats. A is the
fixed first target factor; B is the entire conditioning system. The entropy
and singular-value trace norm are the accepted actual matrix definitions.
Singular and noncommuting densities, zero distance and dimension-one targets
are included. The common-mixture lemma is immediately discharged using the
actual normalized Jordan construction. The endpoint has only PSD/trace-one
state premises and contains one binary entropy term and no card(B).
-/

@[expose] public section

noncomputable section
namespace C126QuantumConditionalAFW

open Matrix C126TypedCyclicDraft C126QuantumEntropy C126TraceNormCore
open C126QuantumEntropy.FlaggedBlockDraft
open scoped ComplexOrder MatrixOrder Topology
open Filter Set
attribute [local instance] Classical.propDecidable

variable {A B : Type} [Fintype A] [Fintype B]

/-- The source AFW modulus, with natural logarithms and continuous 0 log 0. -/
def conditionalModulus (d : ℕ) (t : ℝ) : ℝ :=
  2 * t * Real.log d + (1 + t) * Real.binEntropy (t / (1 + t))

@[simp] theorem conditionalModulus_zero (d : ℕ) : conditionalModulus d 0 = 0 := by
  simp [conditionalModulus]

/-- Trace one derives positive target dimension; no nonempty premise is added. -/
theorem log_target_card_nonneg (X : Matrix (A × B) (A × B) ℂ)
    (htX : Matrix.trace X = 1) : 0 ≤ Real.log (Fintype.card A) := by
  have hc := (SubadditivityDraft.density_marginal_dimensions_pos X htX).1
  have hc1 : 1 ≤ Fintype.card A := hc
  exact Real.log_nonneg (by exact_mod_cast hc1)

/-- One lower mixing estimate and one upper estimate in each direction.
The correction states live on the same whole A x B system. -/
theorem common_mixture_bound
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y etaPlus etaMinus : Matrix (A × B) (A × B) ℂ)
    (hX : Density X) (hY : Density Y)
    (hPlus : Density etaPlus) (hMinus : Density etaMinus)
    (hcommon : p • etaMinus + (1 - p) • X = p • etaPlus + (1 - p) • Y) :
    (1-p) * |conditionalEntropy X - conditionalEntropy Y| ≤
      2 * p * Real.log (Fintype.card A) + Real.binEntropy p := by
  have hLX := C126SingularConditionalConcavityDraft.conditional_concave_density
    p hp hp1 etaMinus X hMinus.1 hX.1 hMinus.2 hX.2
  have hLY := C126SingularConditionalConcavityDraft.conditional_concave_density
    p hp hp1 etaPlus Y hPlus.1 hY.1 hPlus.2 hY.2
  have hUX := C126QuantumBinaryMixingUpper.conditionalEntropy_mixing_upper
    p hp hp1 etaMinus X hMinus hX
  have hUY := C126QuantumBinaryMixingUpper.conditionalEntropy_mixing_upper
    p hp hp1 etaPlus Y hPlus hY
  rw [hcommon] at hLX hUX
  have hP := ConditionalRangeDraft.conditionalEntropy_target_card_bounds
    etaPlus hPlus.1 hPlus.2
  have hN := ConditionalRangeDraft.conditionalEntropy_target_card_bounds
    etaMinus hMinus.1 hMinus.2
  have hPlo := mul_le_mul_of_nonneg_left hP.1 hp
  have hPhi := mul_le_mul_of_nonneg_left hP.2 hp
  have hNlo := mul_le_mul_of_nonneg_left hN.1 hp
  have hNhi := mul_le_mul_of_nonneg_left hN.2 hp
  have hforward : (1-p) * (conditionalEntropy X - conditionalEntropy Y) ≤
      2 * p * Real.log (Fintype.card A) + Real.binEntropy p := by
    nlinarith only [hLX, hUY, hPhi, hNlo]
  have hreverse : -(2 * p * Real.log (Fintype.card A) + Real.binEntropy p) ≤
      (1-p) * (conditionalEntropy X - conditionalEntropy Y) := by
    nlinarith only [hLY, hUX, hPlo, hNhi]
  have habs := abs_le.mpr ⟨hreverse, hforward⟩
  simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)] using habs

/-- Actual-norm AFW for arbitrary finite PSD trace-one matrices. There is no
entropy inequality, correction witness or norm-identification premise. -/
theorem conditionalEntropy_traceNorm
    (X Y : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : Matrix.trace X = 1) (htY : Matrix.trace Y = 1) :
    |conditionalEntropy X - conditionalEntropy Y| ≤
      conditionalModulus (Fintype.card A) (traceNorm (X-Y) / 2) := by
  have hDX : Density X := ⟨hX, htX⟩
  have hDY : Density Y := ⟨hY, htY⟩
  let t : ℝ := traceNorm (X-Y) / 2
  have ht : 0 ≤ t := div_nonneg (traceNorm_nonneg _) (by norm_num)
  by_cases ht0 : t = 0
  · have hXY := (C126QuantumJordanMixture.state_half_traceNorm_zero_iff X Y hDX hDY).mp ht0
    change |conditionalEntropy X - conditionalEntropy Y| ≤ conditionalModulus (Fintype.card A) t
    rw [ht0, conditionalModulus_zero, hXY, sub_self, abs_zero]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let p : ℝ := t / (1+t)
  rcases C126QuantumJordanMixture.state_common_mixture X Y hDX hDY htpos with
    ⟨etaPlus, etaMinus, Omega, hPlus, hMinus, hOmega,
      hpartPlus, hpartMinus, hdiff, hnormX, hnormY, hleft, hright, hp, hp1⟩
  have hcommon : p • etaMinus + (1-p) • X = p • etaPlus + (1-p) • Y := by
    calc
      _ = Omega := by rw [hleft]; exact add_comm _ _
      _ = _ := by rw [hright]; exact add_comm _ _
  have hb := common_mixture_bound p hp.le hp1.le X Y etaPlus etaMinus
    hDX hDY hPlus hMinus hcommon
  have hden : 0 < 1+t := by linarith
  have hc : (1+t) * (1-p) = 1 := by
    dsimp only [p]
    field_simp [hden.ne']
    ring
  have hpc : (1+t) * p = t := by
    dsimp only [p]
    field_simp [hden.ne']
  change |conditionalEntropy X - conditionalEntropy Y| ≤ conditionalModulus (Fintype.card A) t
  calc
    _ = (1+t) * ((1-p) * |conditionalEntropy X - conditionalEntropy Y|) := by
      rw [← mul_assoc, hc, one_mul]
    _ ≤ (1+t) * (2*p*Real.log (Fintype.card A) + Real.binEntropy p) :=
      mul_le_mul_of_nonneg_left hb hden.le
    _ = conditionalModulus (Fintype.card A) t := by
      unfold conditionalModulus
      rw [mul_add]
      congr 1
      · calc
          (1+t) * (2*p*Real.log (Fintype.card A)) =
              2*((1+t)*p)*Real.log (Fintype.card A) := by ring
          _ = _ := by rw [hpc]

/-- The exact upper-tolerance comparison on the physical distance interval. -/
theorem conditionalModulus_mono (d : ℕ) (hlog : 0 ≤ Real.log d)
    {t δ : ℝ} (ht : 0 ≤ t) (htδ : t ≤ δ) (hδ1 : δ ≤ 1) :
    conditionalModulus d t ≤ conditionalModulus d δ := by
  have hδ : 0 ≤ δ := ht.trans htδ
  have hdt : 0 < 1+t := by linarith
  have hdδ : 0 < 1+δ := by linarith
  have hqt : 0 ≤ t/(1+t) := div_nonneg ht hdt.le
  have hqδ : 0 ≤ δ/(1+δ) := div_nonneg hδ hdδ.le
  have hqle : t/(1+t) ≤ δ/(1+δ) := by
    apply (div_le_div_iff₀ hdt hdδ).mpr
    nlinarith only [htδ]
  have hqhalf : δ/(1+δ) ≤ (2 : ℝ)⁻¹ := by
    apply (div_le_iff₀ hdδ).mpr
    norm_num
    linarith
  have hentropy := Real.binEntropy_strictMonoOn.monotoneOn
    (show t/(1+t) ∈ Icc 0 (2 : ℝ)⁻¹ from ⟨hqt, hqle.trans hqhalf⟩)
    (show δ/(1+δ) ∈ Icc 0 (2 : ℝ)⁻¹ from ⟨hqδ, hqhalf⟩) hqle
  have hnonneg : 0 ≤ Real.binEntropy (δ/(1+δ)) :=
    Real.binEntropy_nonneg hqδ (hqhalf.trans (by norm_num))
  have hprod : (1+t) * Real.binEntropy (t/(1+t)) ≤
      (1+δ) * Real.binEntropy (δ/(1+δ)) := by
    calc
      _ ≤ (1+t) * Real.binEntropy (δ/(1+δ)) :=
        mul_le_mul_of_nonneg_left hentropy hdt.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hnonneg
  have hlinear : 2*t*Real.log d ≤ 2*δ*Real.log d :=
    mul_le_mul_of_nonneg_right (by linarith) hlog
  exact add_le_add hlinear hprod

/-- Actual norm <= delta <= 1 gives precisely the source modulus. -/
theorem conditionalEntropy_traceNorm_le_tolerance
    (X Y : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : Matrix.trace X = 1) (htY : Matrix.trace Y = 1)
    (δ : ℝ) (hδ : traceNorm (X - Y) / 2 ≤ δ) (hδ1 : δ ≤ 1) :
    |conditionalEntropy X - conditionalEntropy Y| ≤
      2*δ*Real.log (Fintype.card A) +
        (1+δ)*Real.binEntropy (δ/(1+δ)) := by
  exact (conditionalEntropy_traceNorm X Y hX hY htX htY).trans
    (conditionalModulus_mono (Fintype.card A) (log_target_card_nonneg X htX)
      (div_nonneg (traceNorm_nonneg _) (by norm_num)) hδ hδ1)

/-- Only scalar continuity at zero is required for the later physical limit. -/
theorem conditionalModulus_continuousAt_zero (d : ℕ) :
    ContinuousAt (conditionalModulus d) (0 : ℝ) := by
  have hq : ContinuousAt (fun t : ℝ => t/(1+t)) 0 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have hlin : ContinuousAt (fun t : ℝ => 2*t*Real.log d) 0 := by fun_prop
  have hbin : ContinuousAt (fun t : ℝ => Real.binEntropy (t/(1+t))) 0 :=
    Real.binEntropy_continuous.continuousAt.comp hq
  exact hlin.add ((continuousAt_const.add continuousAt_id).mul hbin)

theorem conditionalModulus_tendsto_zero (d : ℕ) :
    Tendsto (conditionalModulus d) (𝓝 (0 : ℝ)) (𝓝 0) := by
  simpa only [conditionalModulus_zero] using (conditionalModulus_continuousAt_zero d).tendsto


end C126QuantumConditionalAFW
