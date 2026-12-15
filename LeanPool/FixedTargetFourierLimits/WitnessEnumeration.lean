/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.ShiftedLaurent
public import Mathlib.Algebra.Order.Floor.Div

/-! The same finite coefficient table enumerated by the interpolation nodes. -/

@[expose] public section

namespace C153.ShiftedLaurent

open C153.FiniteSampleCH

/-- The count of powers of the witness variable associated with exponent `r`. -/
def bandMultiplicity (q R : ℕ) (r : ℤ) : ℕ := q + 1 - (r.natAbs ⌈/⌉ R)

/-- The number of nodes in Appendix A. -/
def witnessSampleCount (q R : ℕ) : ℕ := (q + 1) * (R * q + 1)

/-- The spatial quotient size in Appendix A. -/
noncomputable def witnessQuotient (q R : ℕ) (D : ℝ) : ℕ :=
  ⌈128 * (1 + D) * (q : ℝ) * (witnessSampleCount q R : ℝ) ^ 2⌉₊

theorem le_witnessQuotient (q R : ℕ) (D : ℝ) :
    128 * (1 + D) * (q : ℝ) * (witnessSampleCount q R : ℝ) ^ 2 ≤ witnessQuotient q R D :=
  Nat.le_ceil _

theorem four_mul_range_le_witnessQuotient {q R : ℕ} (hq : 0 < q)
    (D : ℝ) (hD : 0 ≤ D) : 4 * (R * q) ≤ witnessQuotient q R D := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN1 : (1 : ℝ) ≤ witnessSampleCount q R := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos (R * q))
  have hNq : (R : ℝ) * q ≤ witnessSampleCount q R := by
    have hnat : R * q ≤ (q + 1) * (R * q + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos q))
    exact_mod_cast hnat
  have hNsq : (witnessSampleCount q R : ℝ) ≤ (witnessSampleCount q R : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN1) (show 0 ≤ (witnessSampleCount q R : ℝ)
      by positivity)]
  have hc : (4 : ℝ) * ((R : ℝ) * q) ≤ witnessQuotient q R D := by
    calc
      4 * ((R : ℝ) * q) ≤ 4 * (witnessSampleCount q R : ℝ) :=
        mul_le_mul_of_nonneg_left hNq (by positivity)
      _ ≤ 128 * 1 * 1 * (witnessSampleCount q R : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (witnessSampleCount q R : ℝ)]
      _ ≤ 128 * (1 + D) * (q : ℝ) * (witnessSampleCount q R : ℝ) ^ 2 := by
        gcongr
        linarith
      _ ≤ witnessQuotient q R D := le_witnessQuotient q R D
  exact_mod_cast hc

theorem mem_coeffBand_iff {q R s : ℕ} {r : ℤ} :
    r ∈ coeffBand q R s ↔ r.natAbs ≤ (q - s) * R := by
  rw [coeffBand, Finset.mem_Icc]
  by_cases hr : 0 ≤ r
  · have ha := Int.natAbs_of_nonneg hr
    omega
  · have ha := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hr)
    omega

theorem mem_coeffBand_iff_lt_multiplicity {q R s : ℕ} {r : ℤ}
    (hR : 0 < R) (hs : s ≤ q) :
    r ∈ coeffBand q R s ↔ s < bandMultiplicity q R r := by
  rw [mem_coeffBand_iff, bandMultiplicity]
  have h := ceilDiv_le_iff_le_mul (b := r.natAbs) (c := q - s) hR
  rw [mul_comm R] at h
  rw [← h]
  omega

theorem normalizedCoeff_eq_zero_of_not_mem {q R : ℕ} (model : Model q R)
    (D : ℝ) (hR : 1 ≤ R) {r : ℤ} {s : ℕ} (hs : s ≤ q)
    (hr : r ∉ coeffBand q R s) : normalizedCoeff model D r s = 0 := by
  have hz : witnessCoeff model D r s = 0 := by
    by_contra hnonzero
    exact hr (Finset.mem_Icc.mpr (witnessCoeff_band model D hR hs r
      (Finsupp.mem_support_iff.mpr hnonzero)))
  simp [normalizedCoeff, hz]

/-- Change from powers-first support to the exponent-first confluent blocks. -/
theorem sum_coeffBand_eq {M : Type*} [AddCommMonoid M] {q R : ℕ}
    (hR : 0 < R) (F : ℤ → ℕ → M) :
    (∑ s ∈ Finset.range (q + 1), ∑ r ∈ coeffBand q R s, F r s) =
      ∑ r ∈ coeffBand q R 0, ∑ s ∈ Finset.range (bandMultiplicity q R r), F r s := by
  apply Finset.sum_comm'
  intro s r
  simp only [Finset.mem_range]
  constructor
  · intro ⟨hs, hr⟩
    have hsub : (q - s) * R ≤ q * R := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact ⟨(mem_coeffBand_iff_lt_multiplicity hR (by omega)).mp hr,
      mem_coeffBand_iff.mpr (by
        simpa only [Nat.sub_zero] using (mem_coeffBand_iff.mp hr).trans hsub)⟩
  · intro ⟨hs, _⟩
    have hq : s < q + 1 := lt_of_lt_of_le hs (Nat.sub_le _ _)
    exact ⟨hq, (mem_coeffBand_iff_lt_multiplicity hR (by omega)).mpr hs⟩

/-- The common normalization expressed in the order used by the Hermite data. -/
theorem normalizedCoeff_l1_by_exponent {q R : ℕ} (model : Model q R)
    (D : ℝ) (hR : 0 < R) :
    (∑ r ∈ coeffBand q R 0, ∑ s ∈ Finset.range (bandMultiplicity q R r),
      ‖normalizedCoeff model D r s‖) = 1 := by
  rw [← sum_coeffBand_eq hR]
  exact normalizedCoeff_l1 model D

/-- The actual sample expressed in the exponent-first order of Appendix A.3. -/
theorem witnessValue_eq_by_exponent {q R : ℕ} (model : Model q R)
    (D : ℝ) (hR : 0 < R) (z v : ℂ) :
    witnessValue model D z v =
      ∑ r ∈ coeffBand q R 0, ∑ s ∈ Finset.range (bandMultiplicity q R r),
        normalizedCoeff model D r s * z ^ r * v ^ s := by
  exact sum_coeffBand_eq hR _

private theorem card_coeffBand (q R s : ℕ) :
    (coeffBand q R s).card = 2 * ((q - s) * R) + 1 := by
  unfold coeffBand
  rw [Int.card_Icc]
  omega

/-- The total confluent multiplicity is the exact number of Fourier samples. -/
theorem sum_bandMultiplicity {q R : ℕ} (hR : 0 < R) :
    (∑ r ∈ coeffBand q R 0, bandMultiplicity q R r) = witnessSampleCount q R := by
  calc
    (∑ r ∈ coeffBand q R 0, bandMultiplicity q R r) =
        ∑ s ∈ Finset.range (q + 1), (coeffBand q R s).card := by
      simpa using (sum_coeffBand_eq hR (fun _ _ ↦ (1 : ℕ))).symm
    _ = (∑ s ∈ Finset.range (q + 1), (q - s)) * 2 * R + (q + 1) := by
      simp only [card_coeffBand]
      simp_rw [show ∀ x : ℕ, 2 * (x * R) = x * 2 * R by intro x; ring]
      simp [Finset.sum_add_distrib, Finset.sum_mul]
    _ = witnessSampleCount q R := by
      rw [show (∑ s ∈ Finset.range (q + 1), (q - s)) =
          ∑ s ∈ Finset.range (q + 1), s by
        simpa using Finset.sum_range_reflect (fun s : ℕ ↦ s) (q + 1)]
      rw [Finset.sum_range_id_mul_two]
      simp only [witnessSampleCount, Nat.add_sub_cancel]
      ring

end C153.ShiftedLaurent
