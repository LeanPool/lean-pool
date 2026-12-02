/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Support.InverseSandwich

/-!
# Optimal upper order scales for positive semidefinite matrices

The upper projective ratio in Wolf, *Quantum Channels & Operations*,
Eqs. (8.60) and (8.76), is the operator norm of the support-normalized matrix
when the reference support contains the numerator support, and is infinite
otherwise. The proof takes congruences with the support inverse square root
and the square root, neither of which is assumed invertible.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal

namespace Matrix.PosSemidef

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A B : Matrix n n ℂ}

/-- Support-normalized order comparison, valid also for singular matrices. -/
theorem le_smul_iff_kernel_le_and_norm_supportInvSqrt
    (hA : A.PosSemidef) (hB : B.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    A ≤ r • B ↔
      (∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) ∧
        ‖hB.supportInvSqrt * A * hB.supportInvSqrt‖ ≤ r := by
  let K := hB.supportInvSqrt
  have hkernel {s : ℝ} (h : A ≤ s • B) (v : n → ℂ) (hv : B *ᵥ v = 0) : A *ᵥ v = 0 :=
    hA.mulVec_eq_zero_of_le h v (by rw [Matrix.smul_mulVec, hv, smul_zero])
  have hpos {s : ℝ} (hs : 0 < s) (hk : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) :
      A ≤ s • B ↔ ‖K * A * K‖ ≤ s := by
    calc
      A ≤ s • B ↔ s⁻¹ • A ≤ B := by
        simpa only [inv_inv] using
          (le_inv_smul_iff_of_pos (b₁ := A) (b₂ := B) (inv_pos.mpr hs))
      _ ↔ s⁻¹ * ‖K * A * K‖ ≤ 1 := by
        rw [Matrix.le_iff]
        exact hB.sub_smul_posSemidef_iff hA (inv_pos.mpr hs) hk
      _ ↔ ‖K * A * K‖ ≤ s := by rw [inv_mul_le_iff₀ hs, mul_one]
  rcases hr.lt_or_eq with hr | hr
  · exact ⟨fun h ↦ ⟨hkernel h, (hpos hr (hkernel h)).1 h⟩, fun h ↦ (hpos hr h.1).2 h.2⟩
  subst r
  constructor
  · intro h
    have hz : A = 0 := le_antisymm (by simpa only [zero_smul] using h) hA.nonneg
    simp [hz]
  · rintro ⟨hk, hn⟩
    have hKA : K * A * K = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hAB : A ≤ B := by
      simpa only [one_smul] using (hpos one_pos hk).2 (by rw [hKA, norm_zero]; exact zero_le_one)
    let S := hB.isHermitian.cfc Real.sqrt
    have hSK : S * K = hB.supportProj := hB.cfc_sqrt_mul_supportInvSqrt
    have hKS : K * S = hB.supportProj := hB.supportInvSqrt_mul_cfc_sqrt
    have hrec : S * (K * A * K) * S = A := by
      calc
        _ = (S * K) * A * (K * S) := by simp only [mul_assoc]
        _ = A := by rw [hSK, hKS, hA.supportProj_mul_eq_self_of_le hB hAB,
          hA.mul_supportProj_eq_self_of_le hB hAB]
    simp only [hKA, mul_zero, zero_mul] at hrec
    simp [← hrec]

/-- When the support condition holds, the norm is an attained least real
nonnegative scale. -/
theorem isLeast_upperScale_norm_supportInvSqrt
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) :
    IsLeast {r : ℝ | 0 ≤ r ∧ A ≤ r • B}
      ‖hB.supportInvSqrt * A * hB.supportInvSqrt‖ := by
  refine ⟨⟨norm_nonneg _, ?_⟩, ?_⟩
  · exact (hA.le_smul_iff_kernel_le_and_norm_supportInvSqrt hB (norm_nonneg _)).2
      ⟨hker, le_rfl⟩
  · intro r hr
    exact ((hA.le_smul_iff_kernel_le_and_norm_supportInvSqrt hB hr.1).1 hr.2).2

/-- The nonnegative upper order scale, with value infinity if no finite
scale dominates the numerator. -/
noncomputable def upperOrderScale (A B : Matrix n n ℂ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ A ≤ t • B ∧ r = ENNReal.ofReal t}

open Classical in
/-- Wolf (8.76), including the missing-support branch as the infimum of an
empty set of admissible scales. -/
theorem upperOrderScale_eq_norm_or_top (hA : A.PosSemidef) (hB : B.PosSemidef) :
    upperOrderScale A B =
      if ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0
      then ENNReal.ofReal ‖hB.supportInvSqrt * A * hB.supportInvSqrt‖ else ⊤ := by
  classical
  by_cases hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0
  · rw [ite_eq_left hker, upperOrderScale]
    have hmin := hA.isLeast_upperScale_norm_supportInvSqrt hB hker
    apply le_antisymm
    · exact sInf_le ⟨_, hmin.1.1, hmin.1.2, rfl⟩
    · apply le_sInf
      rintro r ⟨t, ht, hle, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hmin.2 ⟨ht, hle⟩)
  · rw [ite_eq_right hker, upperOrderScale]
    have hempty : {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ A ≤ t • B ∧ r = ENNReal.ofReal t} =
        ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨t, ht, hle, _⟩
      exact hker ((hA.le_smul_iff_kernel_le_and_norm_supportInvSqrt hB ht).1 hle).1
    rw [hempty, sInf_empty]

open Classical in
/-- Wolf (8.77): the lower scale is attained at the inverse of the reverse
support-normalized norm when the reverse support condition holds. If that
condition fails, zero is the largest admissible scale. -/
theorem isGreatest_lowerScale_inv_norm_or_zero (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hB₀ : B ≠ 0) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ r • B ≤ A}
      (if ∀ v : n → ℂ, A *ᵥ v = 0 → B *ᵥ v = 0
        then ‖hA.supportInvSqrt * B * hA.supportInvSqrt‖⁻¹ else 0) := by
  classical
  by_cases hker : ∀ v : n → ℂ, A *ᵥ v = 0 → B *ᵥ v = 0
  · rw [ite_eq_left hker]
    let q := ‖hA.supportInvSqrt * B * hA.supportInvSqrt‖
    have hmin : IsLeast {r : ℝ | 0 ≤ r ∧ B ≤ r • A} q :=
      hB.isLeast_upperScale_norm_supportInvSqrt hA hker
    have hpos : 0 < q := by
      by_contra! hn
      have hz : q = 0 := le_antisymm hn hmin.1.1
      apply hB₀
      exact le_antisymm (by simpa only [hz, zero_smul] using hmin.1.2)
        (Matrix.nonneg_iff_posSemidef.mpr hB)
    have hi := inv_pos.mpr hpos
    refine ⟨⟨hi.le, (le_inv_smul_iff_of_pos hi).1 (by simpa only [inv_inv] using hmin.1.2)⟩, ?_⟩
    rintro r ⟨hr, hle⟩
    rcases hr.lt_or_eq with hr' | hr'
    · have h := hmin.2 ⟨inv_nonneg.mpr hr, (le_inv_smul_iff_of_pos hr').2 hle⟩
      simpa only [inv_inv] using inv_anti₀ hpos h
    · simpa only [← hr'] using hi.le
  · rw [ite_eq_right hker]
    refine ⟨⟨le_rfl, by simpa only [zero_smul] using Matrix.nonneg_iff_posSemidef.mpr hA⟩, ?_⟩
    rintro r ⟨hr, hle⟩
    by_contra! h
    have hupper := (le_inv_smul_iff_of_pos h).2 hle
    exact hker ((hB.le_smul_iff_kernel_le_and_norm_supportInvSqrt hA
      (inv_nonneg.mpr hr)).1 hupper).1

end Matrix.PosSemidef
