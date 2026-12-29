/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.KeyEstimate
public import LeanPool.SetsOfUniqueness.Multiplication
public import LeanPool.SetsOfUniqueness.LocalInverse
public import LeanPool.SetsOfUniqueness.SquareSummable

/-!
# Removability (R) (PROOF.md, 7.2)

If the partial sums of `S` are bounded on the closed set `F` and tend to `0` almost everywhere on
`F`, then no nonzero product `v • S` is supported in `F`. The proof combines the key estimate (7.1)
with cut-offs (2.4), Rajchman's theorem and localization (6.1, 6.2), local inverses (6.3) and
square-summable coefficients (6.4, 6.5). It gives the hypothesis of the push-off lemma (8.3).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- (R), step 1: a smooth cut-off under which `v` has a local inverse kills `S`: if `φ w v = φ`,
then `φ • S = 0`. -/
theorem removable_step1 (S : PF) (F : Set 𝕋) (hF : IsClosed F) (D : ℝ) (hD : 0 ≤ D)
    (key : ∀ u : Wiener, SuppIn (u • S) F → ‖pair u S‖ ≤ D * ∫ x : 𝕋, ‖ev u x‖)
    (h0 : ∀ᵐ x : 𝕋, x ∈ F → Tendsto (fun N : ℕ => partialSum S N x) atTop (𝓝 0))
    (v : Wiener) (hv : SuppIn (v • S) F) (φ w : Wiener)
    (hφ : Summable fun n : ℤ => |(n : ℝ)| * ‖coeff φ n‖) (hw : φ * (w * v) = φ) :
    φ • S = 0 := by
  have hT : φ • S = (φ * w) • (v • S) := by rw [smul_smul, mul_assoc, hw]
  have hTF : SuppIn (φ • S) F := by rw [hT]; exact hv.smul _
  refine eq_zero_of_summable_sq _ ?_ ?_
  · refine summable_sq_of_pair_le _ (D * ‖(φ : C(𝕋, ℂ))‖) fun g => ?_
    have h1 : pair g (φ • S) = pair (g * φ) S := by simp only [pair, smul_smul]
    rw [h1, mul_assoc]
    refine (key _ (by rw [← smul_smul]; exact hTF.smul g)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (integral_mul_le g φ _ fun x => (φ : C(𝕋, ℂ)).norm_coe_le_norm x) hD
  · filter_upwards [h0] with x hx
    by_cases hxF : x ∈ F
    · have h2 := (rajchman φ hφ S x).add ((hx hxF).const_mul (ev φ x))
      simpa using h2
    · exact tendsto_partialSum_of_suppIn _ F hF hTF x hxF

/-- (R), step 2: `v • S` vanishes near every point where `v` does not vanish. -/
theorem removable_step2 (S : PF) (v : Wiener) (h1 : ∀ φ w : Wiener,
      (Summable fun n : ℤ => |(n : ℝ)| * ‖coeff φ n‖) → φ * (w * v) = φ → φ • S = 0)
    (x₀ : 𝕋) (hx₀ : ev v x₀ ≠ 0) :
    ∃ η : Wiener, (∀ᶠ x in 𝓝 x₀, ev η x = 1) ∧ η • (v • S) = 0 := by
  obtain ⟨w, hw⟩ := local_inverse v x₀ hx₀
  obtain ⟨U, hUw, hU, hxU⟩ := eventually_nhds_iff.mp hw
  obtain ⟨φ, hφ, h2, h3, -⟩ := exists_cutoff {x₀} U isClosed_singleton hU
    (singleton_subset_iff.mpr hxU)
  refine ⟨φ, by simpa using h2, ?_⟩
  have : φ • S = 0 := h1 φ w hφ (ev_ext fun x => by
    by_cases hx : x ∈ U
    · rw [ev_mul, ev_mul, hUw x hx, mul_one]
    · rw [ev_mul, h3 x hx, zero_mul])
  rw [smul_comm, this, smul_zero]

/-- (R), step 3: all of `v • S` lives where `v` is small: for `ε > 0` some `χ` has `χ • (v • S) = 0`
and `|(1 - χ) v| ≤ 2 ε` on the circle. -/
theorem removable_step3 (S : PF) (v : Wiener) (h2 : ∀ x₀, ev v x₀ ≠ 0 →
      ∃ η : Wiener, (∀ᶠ x in 𝓝 x₀, ev η x = 1) ∧ η • (v • S) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : Wiener, χ • (v • S) = 0 ∧ ∀ x, ‖ev ((1 - χ) * v) x‖ ≤ 2 * ε := by
  have hcv := (continuous_ev v).norm
  obtain ⟨χ, -, k1, k2, k3⟩ := exists_cutoff {x | 2 * ε ≤ ‖ev v x‖} {x | ε < ‖ev v x‖}
    (isClosed_le continuous_const hcv) (isOpen_lt continuous_const hcv)
    (fun x (hx : 2 * ε ≤ ‖ev v x‖) => show ε < ‖ev v x‖ by linarith)
  obtain ⟨η, hη, hη1⟩ := exists_smul_eq_zero_of_isCompact (v • S) {x | ε ≤ ‖ev v x‖}
    (isClosed_le continuous_const hcv).isCompact (fun x (hx : ε ≤ ‖ev v x‖) =>
      h2 x (by intro h; rw [h, norm_zero] at hx; linarith))
  refine ⟨χ, ?_, fun x => ?_⟩
  · have : χ = χ * η := ev_ext fun x => by
      by_cases hx : ε < ‖ev v x‖
      · rw [ev_mul, hη1 x hx.le, mul_one]
      · rw [ev_mul, k2 x hx, zero_mul]
    rw [this, mul_smul, hη, smul_zero]
  · rw [ev_mul, norm_mul, ev_sub, ev_one]
    by_cases hx : 2 * ε ≤ ‖ev v x‖
    · have : ev χ x = 1 := (eventually_nhdsSet_iff_forall.mp k1 x hx).self_of_nhds
      rw [this, sub_self, norm_zero, zero_mul]; positivity
    · obtain ⟨t, ht, htx⟩ := k3 x
      have h4 : ‖(1 : ℂ) - ev χ x‖ ≤ 1 := by
        rw [htx, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_le]
        constructor <;> linarith [ht.1, ht.2]
      calc _ ≤ 1 * ‖ev v x‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ ≤ 2 * ε := by linarith

/-- (R), removability: a closed set on which the partial sums are bounded and tend to `0` almost
everywhere carries no nonzero product `v • S`. -/
theorem removable (S : PF) (F : Set 𝕋) (M : ℝ) (hF : IsClosed F)
    (hM : ∀ x ∈ F, ∀ N : ℕ, ‖partialSum S N x‖ ≤ M)
    (h0 : ∀ᵐ x : 𝕋, x ∈ F → Tendsto (fun N : ℕ => partialSum S N x) atTop (𝓝 0))
    (v : Wiener) (hv : SuppIn (v • S) F) : v • S = 0 := by
  obtain ⟨C, hC, hK⟩ := key_estimate
  have key : ∀ u : Wiener, SuppIn (u • S) F →
      ‖pair u S‖ ≤ C * max M 0 * ∫ x : 𝕋, ‖ev u x‖ :=
    fun u hu => hK S F (max M 0) u hF (le_max_right _ _)
      (fun x hx N => (hM x hx N).trans (le_max_left _ _)) hu
  have hD : 0 ≤ C * max M 0 := mul_nonneg hC.le (le_max_right _ _)
  generalize C * max M 0 = D at key hD
  have h3 := removable_step3 S v (removable_step2 S v (removable_step1 S F hF D hD key h0 v hv))
  refine eq_zero_of_pair _ fun g => ?_
  have hG : 0 ≤ ∫ x : 𝕋, ‖ev g x‖ := integral_nonneg fun x => norm_nonneg _
  have hle : ∀ ε : ℝ, 0 < ε → ‖pair g (v • S)‖ ≤ ε := by
    intro ε hε
    obtain ⟨χ, k1, k2⟩ := h3 (ε / (2 * (D * (∫ x : 𝕋, ‖ev g x‖) + 1))) (by positivity)
    have e0 : v • S = (1 - χ) • (v • S) := by rw [sub_smul, one_smul, k1, sub_zero]
    have e1 : pair g (v • S) = pair (g * ((1 - χ) * v)) S := by
      rw [e0]; simp only [pair, smul_smul]
    rw [e1]
    refine (key _ ?_).trans ?_
    · rw [← mul_assoc, ← smul_smul]; exact hv.smul _
    · refine (mul_le_mul_of_nonneg_left (integral_mul_le g _ _ k2) hD).trans ?_
      have hpos : 0 < D * (∫ x : 𝕋, ‖ev g x‖) + 1 := by positivity
      calc D * (2 * (ε / (2 * (D * (∫ x : 𝕋, ‖ev g x‖) + 1))) * ∫ x : 𝕋, ‖ev g x‖)
          = ε * (D * (∫ x : 𝕋, ‖ev g x‖) / (D * (∫ x : 𝕋, ‖ev g x‖) + 1)) := by
            field_simp
        _ ≤ ε * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            rw [div_le_one hpos]; linarith
        _ = ε := mul_one _
  exact norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => by simpa using hle ε hε)

end Uniq
