/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.ConfluentEstimate
public import LeanPool.FixedTargetFourierLimits.ConfluentFourier
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # C153 v0.11 Appendix A.3 on the exact Fourier grid -/

@[expose] public section

open scoped BigOperators
open C153.ConfluentDual

namespace C153.ConfluentFourier

noncomputable section

/-- The finite type of exact signed frequencies. -/
abbrev Frequency (Q R : ℕ) := {r : ℤ // r ∈ band Q R}

theorem zero_mem_band (Q R : ℕ) : (0 : ℤ) ∈ band Q R := by
  simp [mem_band_iff_natAbs_le]

theorem univ_frequency_nonempty (Q R : ℕ) : (Finset.univ : Finset (Frequency Q R)).Nonempty :=
  ⟨⟨0, zero_mem_band Q R⟩, Finset.mem_univ _⟩

/-- Absolute separation of two integer frequencies in the finite band. -/
def frequencyGap {Q R : ℕ} (r s : Frequency Q R) : ℝ :=
  |(r.val : ℝ) - (s.val : ℝ)|

private theorem one_le_frequencyGap {Q R : ℕ} {r s : Frequency Q R} (hne : r ≠ s) :
    1 ≤ frequencyGap r s := by
  have hne' : r.val ≠ s.val := fun h => hne (Subtype.ext h)
  have h : (1 : ℤ) ≤ |r.val - s.val| := by
    by_cases hle : s.val ≤ r.val
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      omega
    · rw [abs_of_nonpos (sub_nonpos.mpr (by omega))]
      omega
  change 1 ≤ |(r.val : ℝ) - (s.val : ℝ)|
  exact_mod_cast h

/-- The exact minimum `W` of the multiplicity-weighted distance products in (A1). -/
def separationMinimum (Q R : ℕ) : ℝ :=
  (Finset.univ : Finset (Frequency Q R)).inf' (univ_frequency_nonempty Q R)
    (separationProduct Finset.univ (fun i => multiplicity Q R i.val) frequencyGap)

/-- The exact spacing product minimum is positive. -/
theorem separationMinimum_pos (Q R : ℕ) : 0 < separationMinimum Q R := by
  have h : 1 ≤ separationMinimum Q R := by
    unfold separationMinimum
    apply Finset.le_inf'
    intro r _
    unfold separationProduct
    apply Finset.one_le_prod₀
    intro i hi
    exact one_le_pow₀ (one_le_frequencyGap (Finset.ne_of_mem_erase hi).symm)
  linarith

/-- The original Laurent-polynomial sample `G(z_j, i j h)` in (A6)–(A8). -/
def laurentSample (Q R : ℕ) (m : ℝ) (b : ℤ → ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ r ∈ band Q R,
    (Complex.exp (Complex.I * ((j : ℝ) * step m : ℝ))) ^ r *
      ∑ n ∈ Finset.range (multiplicity Q R r), b r n * (Complex.I * ((j : ℝ) * step m : ℝ)) ^ n

private theorem powerSample_eq_laurentSample (Q R : ℕ) (m : ℝ) (b : ℤ → ℕ → ℂ) (j : ℕ) :
    powerSample (Finset.univ : Finset (Frequency Q R)) (fun i => node m i.val)
      (fun i => multiplicity Q R i.val) (fun i => b i.val) (Complex.I * (step m : ℂ)) j =
        laurentSample Q R m b j := by
  unfold powerSample laurentSample
  rw [Finset.univ_eq_attach]
  simp_rw [node_pow]
  have heq : Complex.I * (step m : ℂ) * (j : ℂ) = Complex.I * ((j : ℝ) * step m : ℝ) := by
    push_cast
    ring
  simp_rw [heq]
  exact Finset.sum_attach (band Q R) (fun r =>
    (Complex.exp (Complex.I * ((j : ℝ) * step m : ℝ))) ^ r *
      ∑ n ∈ Finset.range (multiplicity Q R r), b r n * (Complex.I * ((j : ℝ) * step m : ℝ)) ^ n)

private theorem frequencyGap_le {Q R : ℕ} (r s : Frequency Q R) :
    frequencyGap r s ≤ (2 * (R * Q) : ℕ) := by
  have hr := Finset.mem_Icc.mp r.property
  have hs := Finset.mem_Icc.mp s.property
  have h : |r.val - s.val| ≤ ((2 * (R * Q) : ℕ) : ℤ) := by
    apply abs_le.mpr
    constructor <;> omega
  change |(r.val : ℝ) - (s.val : ℝ)| ≤ (2 * (R * Q) : ℕ)
  exact_mod_cast h

private theorem positive_multiplicity {Q R : ℕ} (hR : 0 < R) (r : Frequency Q R) :
    0 < multiplicity Q R r.val := (lt_multiplicity_iff Q R hR _ 0).2
      ⟨Nat.zero_le _, by simpa only [Nat.sub_zero] using mem_band_iff_natAbs_le.mp r.property⟩

private theorem other_multiplicity_pos {Q R : ℕ} (hQ : 0 < Q) (hR : 0 < R) (r : Frequency Q R) :
    0 < ∑ i ∈ (Finset.univ : Finset (Frequency Q R)).erase r, multiplicity Q R i.val := by
  let z : Frequency Q R := ⟨0, zero_mem_band Q R⟩
  have hm : 1 ≤ R * Q := Nat.succ_le_of_lt (Nat.mul_pos hR hQ)
  let o : Frequency Q R := ⟨1, mem_band_iff_natAbs_le.mpr (by exact hm)⟩
  have hzo : z ≠ o := by
    intro heq
    have hh : (0 : ℤ) = 1 := congrArg Subtype.val heq
    omega
  have hex : ∃ i : Frequency Q R, i ≠ r := by
    by_cases hr : r = z
    · exact ⟨o, fun h => hzo (hr.symm.trans h.symm)⟩
    · exact ⟨z, Ne.symm hr⟩
  obtain ⟨i, hi⟩ := hex
  exact (positive_multiplicity hR i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (multiplicity Q R j.val))
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))

/-- Eq. (A8), preserving its exact sample count, Laurent support, spacing product and constant. -/
theorem sum_norm_le_laurentSample (Q R : ℕ) (hQ : 0 < Q) (hR : 0 < R) (m : ℝ)
    (hm : (4 * (R * Q) : ℕ) ≤ m) (b : ℤ → ℕ → ℂ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ j < (Q + 1) * (R * Q + 1), ‖laurentSample Q R m b j‖ ≤ ε) :
    (∑ r ∈ band Q R, ∑ n ∈ Finset.range (multiplicity Q R r), ‖b r n‖) ≤
      (2 * (((Q + 1) * (R * Q + 1) : ℕ) : ℝ) * (Q + 1) * Q.factorial *
        m ^ ((Q + 1) * (R * Q + 1) + Q - 1) / separationMinimum Q R) * ε := by
  let μ (r : Frequency Q R) := multiplicity Q R r.val
  let a (r : Frequency Q R) := node m r.val
  let N := (Q + 1) * (R * Q + 1)
  have hcast : (4 : ℝ) * ((R * Q : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  have hRQ : (1 : ℝ) ≤ ((R * Q : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hR hQ)
  have hm4 : 4 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hG (r s : Frequency Q R) : 4 / m * frequencyGap r s ≤ ‖a r - a s‖ := by
    apply node_separation m hm0
    have hb := frequencyGap_le r s
    change frequencyGap r s ≤ m / 2
    push_cast at hcast hb
    linarith
  have ha : Function.Injective a := by
    intro r s h
    by_contra hne
    have hgap := hG r s
    rw [h, sub_self, norm_zero] at hgap
    have hp := mul_pos (show 0 < (4 : ℝ) / m by positivity)
      ((zero_lt_one : (0 : ℝ) < 1).trans_le (one_le_frequencyGap hne))
    linarith
  have hN : ∑ r : Frequency Q R, μ r = N := by
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach _ _).trans (sum_multiplicity_band Q R hR)
  have hγ : m⁻¹ ≤ ‖Complex.I * (step m : ℂ)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < step m by unfold step; positivity), step, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hm0.le
  have hW r : separationMinimum Q R ≤ separationProduct Finset.univ μ frequencyGap r :=
    Finset.inf'_le _ (Finset.mem_univ r)
  rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
  apply sum_norm_le_powerSample Finset.univ a μ (fun r => b r.val) ha (fun r _ => norm_node m r.val)
    Q N (by dsimp [N]; positivity) hN (fun r _ => ⟨positive_multiplicity hR r, Nat.sub_le _ _⟩)
    (fun r _ => other_multiplicity_pos hQ hR r) m hm4 _ hγ frequencyGap _
    (separationMinimum_pos Q R)
    (fun r _ i hi => one_le_frequencyGap (Finset.ne_of_mem_erase hi).symm)
    (fun r _ i _ => hG r i) (fun r _ => hW r) ε hε0
  intro j hj
  rw [powerSample_eq_laurentSample]
  exact hε j hj

end

end C153.ConfluentFourier
