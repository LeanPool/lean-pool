/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation.Native
public import LeanPool.C19Wigner.Negativity

/-! C19 superoscillation: Intensity estimates. -/

@[expose] public section

open Complex C19Wigner C19Talbot C19SpeedLimit
open scoped ComplexConjugate

namespace Superoscillation
noncomputable section

/-- One transverse channel's total spectral intensity. The Fourier
basis uses the spatial mean, so this also equals the mean site intensity. -/
def power (N : ℕ) : ℝ := ∑ i : Fin (N + 1), ‖coefficient N i‖^2

theorem power_lower (N : ℕ) : (3 / 2 : ℝ) ^ (2 * N) ≤ power N := by
  unfold power
  let i : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have htop : ‖coefficient N i‖^2 = (3 / 2 : ℝ) ^ (2 * N) := by
    simp only [coefficient, i, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, norm_pow, ← pow_mul, Nat.mul_comm N 2]
    norm_num
  rw [← htop]
  exact Finset.single_le_sum (fun b _ => sq_nonneg ‖coefficient N b‖) (Finset.mem_univ i)

theorem power_pos (N : ℕ) : 0 < power N :=
  (show 0 < (3 / 2 : ℝ) ^ (2 * N) by positivity).trans_le (power_lower N)

/-- The replicated coordinates are distinct modulo the actual periodic grid. -/
theorem band_no_alias {L N : ℕ} (hL : 2 * N < L) :
    Function.Injective (fun i => gridLabel L (axisMode (harmonic N i))) := by
  apply gridLabel_injective_of_width
  · intro i k h
    have h0 := congrFun h 0
    change 2 * (i.val : ℤ) - (N : ℤ) = 2 * (k.val : ℤ) - (N : ℤ) at h0
    apply Fin.ext
    exact_mod_cast (show (i.val : ℤ) = (k.val : ℤ) by omega)
  · intro i k d
    have hi : i.val ≤ N := by omega
    have hk : k.val ≤ N := by omega
    by_cases hd : d = 0
    · rw [hd]
      simp only [axisMode, harmonic, Fin.isValue, gt_iff_lt]
      apply abs_lt.mpr
      omega
    · simpa [axisMode, hd] using (show 0 < L by omega)

private theorem no_alias_power {L : ℕ} [NeZero L] {N : ℕ} (hL : 2 * N < L) :
    ∑ k : Site L, ‖insertBand L (fun i => gridLabel L (axisMode (harmonic N i)))
      (coefficient N) k‖^2 = power N := by
  classical
  let e := fun i => gridLabel L (axisMode (harmonic N i))
  have he : Function.Injective e := band_no_alias hL
  have h (k : Site L) : ‖insertBand L e (coefficient N) k‖^2 =
      ∑ i, if k = e i then ‖coefficient N i‖^2 else 0 := by
    by_cases hk : ∃ i, k = e i
    · obtain ⟨i, rfl⟩ := hk
      simp [insertBand, he.eq_iff]
    · have hh (i : Fin (N + 1)) : k ≠ e i := fun hi => hk ⟨i, hi⟩
      simp [insertBand, hh]
  change ∑ k : Site L, ‖insertBand L e (coefficient N) k‖^2 = _
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [power]

/-- Parseval on the native packet shows that the normalization is the
same at every tick, for each channel, on each grid without aliasing. -/
theorem native_mean_intensity {L : ℕ} [NeZero L] {N : ℕ} (hL : 2 * N < L)
    {h : ℝ} (hs : StableBand h) (n : ℕ) (j : Fin 2) :
    let w := packet L h (gridPacket L (axisMode ∘ harmonic N) (coefficient N)) n j
    ⟪w, w⟫ₙ_[ℂ] = (power N : ℂ) := by
  dsimp only
  unfold packet
  rw [synthesis_parseval]
  have hnorm (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    change conj z * z = _
    rw [Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hnorm, C19Wigner.modeAt_norm L h hs]
  rw [← Complex.ofReal_sum]
  exact_mod_cast no_alias_power hL

/-- Intensity divided by the conserved mean of one native transverse channel. -/
def intensity (L N : ℕ) [NeZero L] (h : ℝ) (n : ℕ) (j : Fin 2) (x : ℝ) : ℝ :=
  ‖observation L N h n j x‖^2 / power N

theorem intensity_of_error {L N : ℕ} [NeZero L] {h x η : ℝ} (n : ℕ) (j : Fin 2)
    (hη : η ≤ 1)
    (he : ‖observation L N h n j x - unitPhase (2 * x)‖ ≤ η) :
    (1-η)^2 / power N ≤ intensity L N h n j x ∧
    intensity L N h n j x ≤ (1+η)^2 / power N := by
  have hb := abs_norm_sub_norm_le (observation L N h n j x) (unitPhase (2 * x))
  rw [unitPhase_norm] at hb
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hb.trans he)
  have hl : 1-η ≤ ‖observation L N h n j x‖ := by linarith
  have hu : ‖observation L N h n j x‖ ≤ 1+η := by linarith
  exact ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hl 2) (power_pos _).le,
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 2) (power_pos _).le⟩

/-- A single preparation gives a resolved lifetime and two-sided normalized
intensity bounds at every detector throughout that interval. -/
theorem native_lifetime_intensity {h : ℝ} (hs : StableBand h) (X : ℝ)
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    ∃ (N L₀ : ℕ) (T : ℝ), 0 < N ∧ 0 < T ∧ 2 * N < L₀ ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ τ ∈ Set.Icc 0 T,
        ∀ x : ℝ, |x| ≤ X → ∀ j : Fin 2,
          let n := atTick h (gridSpacing L) τ
          ‖observation L N h n j x - unitPhase (2 * x)‖ < η ∧
            (1-η)^2 / power N ≤ intensity L N h n j x ∧
            intensity L N h n j x ≤ (1+η)^2 / (3 / 2 : ℝ) ^ (2 * N) := by
  obtain ⟨N, L₀, T, hN, hT, hL₀, h⟩ := native_superoscillations hs X hη
  refine ⟨N, L₀, T, hN, hT, hL₀, fun L _ hL τ hτ x hx j => ?_⟩
  have ha := h L hL τ hτ x hx j
  obtain ⟨hb, hc⟩ := intensity_of_error _ j hη₁.le ha.le
  exact ⟨ha, hb, hc.trans (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (power_lower N))⟩

end
end Superoscillation
