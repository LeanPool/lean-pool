/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation.GeneralNative

/-! C19 superoscillation: GeneralIntensity estimates. -/

@[expose] public section

open Complex C19Wigner C19Talbot C19SpeedLimit
open scoped ComplexConjugate

namespace Superoscillation
noncomputable section

theorem general_power_pos {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    0 < generalPower a N := by
  have hp : 0 < ((1 + a) / 2)^(2 * N) := by positivity
  exact hp.trans_le (general_power_lower ha N)

/-- Normalize the generalized detector response by its conserved native
mean intensity, rather than by its unusually large local amplitude. -/
def generalIntensity (a : ℝ) (L N : ℕ) [NeZero L]
    (h : ℝ) (n : ℕ) (j : Fin 2) (x : ℝ) : ℝ :=
  ‖generalObservation a L N h n j x‖^2 / generalPower a N

/-- A uniform complex-amplitude error gives a two-sided detector intensity
bound at every sampled point, with the full preparation cost retained. -/
theorem general_intensity_of_error {a : ℝ} (ha : 1 ≤ a)
    {L N : ℕ} [NeZero L] {h x η : ℝ} (n : ℕ) (j : Fin 2)
    (hη : η ≤ 1)
    (he : ‖generalObservation a L N h n j x - unitPhase (a * x)‖ ≤ η) :
    (1-η)^2 / generalPower a N ≤ generalIntensity a L N h n j x ∧
    generalIntensity a L N h n j x ≤
      (1+η)^2 / generalPower a N := by
  have hb := abs_norm_sub_norm_le (generalObservation a L N h n j x)
    (unitPhase (a * x))
  rw [unitPhase_norm] at hb
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hb.trans he)
  have hl : 1-η ≤ ‖generalObservation a L N h n j x‖ := by linarith
  have hu : ‖generalObservation a L N h n j x‖ ≤ 1+η := by linarith
  exact ⟨div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) hl 2) (general_power_pos ha N).le,
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hu 2) (general_power_pos ha N).le⟩

/-- Native no-alias Parseval for the generalized preparation. Every
coefficient contributes to the same actual transverse channel norm. -/
private theorem general_no_alias_power {L : ℕ} [NeZero L]
    {a : ℝ} {N : ℕ} (hL : 2 * N < L) :
    ∑ k : Site L, ‖insertBand L
      (fun i => gridLabel L (axisMode (harmonic N i)))
      (generalCoefficient a N) k‖^2 = generalPower a N := by
  classical
  let e := fun i => gridLabel L (axisMode (harmonic N i))
  have he : Function.Injective e := band_no_alias hL
  have h (k : Site L) : ‖insertBand L e (generalCoefficient a N) k‖^2 =
      ∑ i, if k = e i then ‖generalCoefficient a N i‖^2 else 0 := by
    by_cases hk : ∃ i, k = e i
    · obtain ⟨i, rfl⟩ := hk
      simp [insertBand, he.eq_iff]
    · have hh (i : Fin (N + 1)) : k ≠ e i := fun hi => hk ⟨i, hi⟩
      simp [insertBand, hh]
  change ∑ k : Site L, ‖insertBand L e (generalCoefficient a N) k‖^2 = _
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [generalPower]

/-- The generalized packet retains precisely its original spectral
intensity at every committed tick on every alias-free periodic grid. -/
theorem general_native_mean_intensity {L : ℕ} [NeZero L]
    {a : ℝ} {N : ℕ} (hL : 2 * N < L)
    {h : ℝ} (hs : StableBand h) (n : ℕ) (j : Fin 2) :
    let w := packet L h
      (gridPacket L (axisMode ∘ harmonic N) (generalCoefficient a N)) n j
    ⟪w, w⟫ₙ_[ℂ] = (generalPower a N : ℂ) := by
  dsimp only
  unfold packet
  rw [synthesis_parseval]
  have hnorm (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    change conj z * z = _
    rw [Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hnorm, C19Wigner.modeAt_norm L h hs]
  rw [← Complex.ofReal_sum]
  exact_mod_cast general_no_alias_power hL

/-- The generalized native packet has a resolved local high-frequency
window and a certified intensity cost at every sampled detector throughout
one positive duration. Neither the target frequency nor its normalized
intensity is supplied as a native Fourier mode. -/
theorem general_native_lifetime_intensity {h : ℝ} (hs : StableBand h)
    {a : ℝ} (ha : 1 ≤ a) (X : ℝ) (hX : 0 ≤ X)
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    ∃ (N L₀ : ℕ) (T : ℝ), 0 < N ∧ 0 < T ∧ 2 * N < L₀ ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ τ ∈ Set.Icc 0 T,
        ∀ x : ℝ, |x| ≤ X → ∀ j : Fin 2,
          let n := atTick h (gridSpacing L) τ
          ‖generalObservation a L N h n j x - unitPhase (a * x)‖ < η ∧
            (1-η)^2 / a^(2 * N) ≤ generalIntensity a L N h n j x ∧
            generalIntensity a L N h n j x ≤
              (1+η)^2 / ((1+a)/2)^(2 * N) := by
  obtain ⟨N, L₀, T, hN, hT, hL₀, hread⟩ :=
    general_native_superoscillations hs a X hX hη
  refine ⟨N, L₀, T, hN, hT, hL₀,
    fun L _ hL τ hτ x hx j => ?_⟩
  have hobs := hread L hL τ hτ x hx j
  obtain ⟨hl, hu⟩ :=
    general_intensity_of_error ha _ j hη₁.le hobs.le
  have hlo : (1-η)^2 / a^(2 * N) ≤
      (1-η)^2 / generalPower a N :=
    div_le_div_of_nonneg_left (sq_nonneg _)
      (general_power_pos ha N) (general_power_upper ha N)
  have hhi : (1+η)^2 / generalPower a N ≤
      (1+η)^2 / ((1+a)/2)^(2 * N) :=
    div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity) (general_power_lower ha N)
  exact ⟨hobs, hlo.trans hl, hu.trans hhi⟩

end
end Superoscillation
