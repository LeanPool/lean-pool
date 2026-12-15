/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.WitnessEnumeration
public import LeanPool.FixedTargetFourierLimits.C153FiniteInterpolation

/-! The finite physical total-variation witness of C153 Theorem 2 and Appendix A. -/

@[expose] public section

namespace C153.FiniteTVWitness

open C153.FiniteSampleCH C153.ShiftedLaurent C153.FourierTV
open C153.NoisyTargetPMF C153.PhysicalTimeK

/-- Appendix A.1's Hermite interpolation constant, retaining the exact
multiplicity-weighted frequency separation product. -/
noncomputable def interpolationConstant (q R : ℕ) (m : ℝ) : ℝ :=
  2 * (witnessSampleCount q R : ℝ) * (q + 1) * q.factorial *
    m ^ (witnessSampleCount q R + q - 1) / C153.ConfluentFourier.separationMinimum q R

/-- The manuscript's explicit rate-independent Eq. (A2) constant. -/
noncomputable def finiteWitnessError (q R : ℕ) (D : ℝ) : ℝ :=
  let m := witnessQuotient q R D
  1 / (2 * interpolationConstant q R m * (32 * (m : ℝ) * q) ^ q * ((2 : ℝ) ^ q - 1))

private theorem coeffBand_base_eq (q R : ℕ) : coeffBand q R 0 = C153.ConfluentFourier.band q R := by
  simp [coeffBand, C153.ConfluentFourier.band, Nat.mul_comm]

private theorem sample_eq_witness {q R : ℕ} (model : Model q R) (D : ℝ) (hR : 0 < R)
    (m j : ℕ) :
    C153.ConfluentFourier.laurentSample q R m (normalizedCoeff model D) j =
      witnessValue model D (C153.QuantitativeAlias.node m j)
        ((C153.QuantitativeAlias.nodeAngle m j : ℂ) * Complex.I) := by
  have hangle : Complex.I * ((j : ℝ) * C153.ConfluentFourier.step m : ℝ) =
      (C153.QuantitativeAlias.nodeAngle m j : ℂ) * Complex.I := by
    rw [C153.QuantitativeAlias.nodeAngle, C153.ConfluentFourier.step, mul_comm]
  rw [C153.ConfluentFourier.laurentSample, hangle, ← coeffBand_base_eq,
    ← C153.QuantitativeAlias.node, witnessValue_eq_by_exponent model D hR]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem witnessQuotient_pos {q R : ℕ} (hq : 0 < q) (hR : 0 < R)
    (D : ℝ) (hD : 0 ≤ D) : (0 : ℝ) < witnessQuotient q R D := by
  have hm : ((4 * (R * q) : ℕ) : ℝ) ≤ witnessQuotient q R D := by
    exact_mod_cast four_mul_range_le_witnessQuotient (R := R) hq D hD
  have hRQ : (0 : ℝ) < ((R * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hR hq
  exact lt_of_lt_of_le (by push_cast at hRQ ⊢; positivity) hm

private theorem interpolationConstant_pos (q R : ℕ) {m : ℝ} (hm : 0 < m) :
    0 < interpolationConstant q R m := by
  have hN : (0 : ℝ) < witnessSampleCount q R := by
    unfold witnessSampleCount
    positivity
  exact div_pos (by positivity) (C153.ConfluentFourier.separationMinimum_pos q R)

/-- The explicit witness has positive size at positive phase count and jump range. -/
theorem finiteWitnessError_pos {q R : ℕ} (hq : 0 < q) (hR : 0 < R) (D : ℝ)
    (hD : 0 ≤ D) : 0 < finiteWitnessError q R D := by
  unfold finiteWitnessError
  have hm := witnessQuotient_pos hq hR D hD
  have hK := interpolationConstant_pos q R hm
  have hp : 0 < (2 : ℝ) ^ q - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hq))
  positivity

/-- The finite part of Theorem 2. Every finite marked continuous-time model,
with its actual one-time preparation and no bound on rates, has a physical
time in `1,…,q` where TV from the exact noisy-shift convolution law is at
least the explicit Eq. (A2) constant. -/
theorem finite_tv_floor {q R : ℕ} (model : Model q R) (D : ℝ)
    (hq : 0 < q) (hR : 0 < R) (hD : 0 ≤ D) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ q ∧
      finiteWitnessError q R D ≤
        tvDistance (physicalTimeLaw model n) (noisyShiftLaw D hD n) := by
  let f (n : ℕ) := tvDistance (physicalTimeLaw model n) (noisyShiftLaw D hD n)
  have hs : (Finset.Icc 1 q).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
  obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image (Finset.Icc 1 q) f hs
  have hn' := Finset.mem_Icc.mp hn
  refine ⟨n, hn'.1, hn'.2, ?_⟩
  let E := f n
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (tsum_nonneg (fun _ ↦ abs_nonneg _))
  let m := witnessQuotient q R D
  let K := interpolationConstant q R m
  let ε := (32 * (m : ℝ) * q) ^ q * ((2 : ℝ) ^ q - 1) * (2 * E)
  have hm : (0 : ℝ) < m := witnessQuotient_pos hq hR D hD
  have hm_size : ((4 * (R * q) : ℕ) : ℝ) ≤ m := by
    exact_mod_cast four_mul_range_le_witnessQuotient (R := R) hq D hD
  have hpow : 0 < (2 : ℝ) ^ q - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hq))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hsample : ∀ j < (q + 1) * (R * q + 1),
      ‖C153.ConfluentFourier.laurentSample q R m (normalizedCoeff model D) j‖ ≤ ε := by
    intro j hj
    rw [sample_eq_witness model D hR m j]
    exact witnessValue_le_of_tv model D hD hq hR hj (le_witnessQuotient q R D)
      E hE (fun k hk hk0 ↦ hnmax k (Finset.mem_Icc.mpr (by
        simp only [Finset.mem_range] at hk
        omega)))
  have hA8 := C153.ConfluentFourier.sum_norm_le_laurentSample q R hq hR m hm_size
    (normalizedCoeff model D) ε hε hsample
  rw [← coeffBand_base_eq] at hA8
  have hcoef : (∑ r ∈ coeffBand q R 0,
      ∑ s ∈ Finset.range (C153.ConfluentFourier.multiplicity q R r),
        ‖normalizedCoeff model D r s‖) = 1 := normalizedCoeff_l1_by_exponent model D hR
  rw [hcoef] at hA8
  have hnorm : 1 ≤ K * ε := hA8
  have hK : 0 < K := interpolationConstant_pos q R hm
  change 1 / (2 * K * (32 * (m : ℝ) * q) ^ q * ((2 : ℝ) ^ q - 1)) ≤ E
  apply (div_le_iff₀ (by positivity)).mpr
  convert hnorm using 1
  dsimp only [ε]
  ring

end C153.FiniteTVWitness
