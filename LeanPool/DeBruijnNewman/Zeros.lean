/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.DeBruijn
public import LeanPool.DeBruijnNewman.Hurwitz
public import LeanPool.DeBruijnNewman.RiemannMellin
public import LeanPool.DeBruijnNewman.Xi

/-! # Zeros of the de Bruijn–Newman heat family and the Riemann hypothesis -/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DBN

/-- A4. RH implies that `H_0` has only real zeros. -/
theorem onlyRealZeros_H_zero (hRH : RiemannHypothesis) : OnlyRealZeros (H 0) := by
  intro z hz
  rw [H_zero_eq_riemannXi] at hz
  have hxi : riemannXi ((1 + I * z) / 2) = 0 := by
    simpa using hz
  obtain ⟨h1, h2, h3⟩ := riemannZeta_eq_zero_of_riemannXi_eq_zero hxi
  have hre := hRH _ h1 h2 h3
  have : ((1 + I * z) / 2).re = 1 / 2 - z.im / 2 := by
    simp [Complex.add_re, Complex.mul_re]
    ring
  linarith [this ▸ hre]

/-- `H_{1/(n+1)} → H_0` locally uniformly. -/
theorem tendstoLocallyUniformly_H_inv_succ :
    TendstoLocallyUniformly (fun n : ℕ ↦ H (1 / ((n : ℝ) + 1))) (H 0) atTop := by
  have hle : ∀ (s : ℝ) (u : ℝ), 0 ≤ s → s ≤ 1 → 0 < u →
      |Real.exp (s * u ^ 2) * Φ u| ≤ |Real.exp (1 * u ^ 2) * Φ u| := by
    intro s u hs0 hs1 hu
    have hΦ := Φ_pos hu.le
    rw [abs_of_pos (mul_pos (Real.exp_pos _) hΦ), abs_of_pos (mul_pos (Real.exp_pos _) hΦ)]
    gcongr
  have hm : ∀ s : ℝ, Measurable (fun u ↦ Real.exp (s * u ^ 2) * Φ u) :=
    fun s ↦ (admissible_expSq_Φ s).1
  simp only [H_eq_cosT]
  refine tendstoLocallyUniformly_cosT (admissible_expSq_Φ 1) (fun n ↦ hm _) (hm 0)
    (fun n u hu ↦ hle _ u (by positivity) ?_ hu) (fun u hu ↦ hle 0 u le_rfl zero_le_one hu) ?_
  · rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  · intro u _
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ((h1.mul_const (u ^ 2)).rexp).mul_const (Φ u)
    simpa using h2

/-- Nontrivial zeros of `ζ` are zeros of `ξ` (the converse of A4). -/
theorem riemannXi_eq_zero_of_riemannZeta_eq_zero {s : ℂ} (hζ : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) : riemannXi s = 0 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hζ
    norm_num at hζ
  have hΓ : Gammaℝ s ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    rcases n with _ | n
    · exact h0 (by simpa using hn)
    · exact htriv ⟨n, by rw [hn]; push_cast; ring⟩
  have hΛ : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero h0, div_eq_zero_iff] at hζ
    exact hζ.resolve_right hΓ
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hΛ, mul_zero]

/-- If `H_0` has only real zeros, then RH holds. -/
theorem riemannHypothesis_of_onlyRealZeros_H_zero (h : OnlyRealZeros (H 0)) :
    RiemannHypothesis := by
  intro s hζ htriv h1
  have hxi := riemannXi_eq_zero_of_riemannZeta_eq_zero hζ htriv h1
  set z : ℂ := -I * (2 * s - 1) with hz
  have hs : (1 + I * z) / 2 = s := by
    rw [hz]
    ring_nf
    rw [I_sq]
    ring
  have hH : H 0 z = 0 := by
    rw [H_zero_eq_riemannXi, hs, hxi, zero_div]
  have him := h z hH
  have : z.im = 1 - 2 * s.re := by
    rw [hz]
    simp [Complex.mul_im, Complex.sub_re, Complex.mul_re]
  linarith

/-- **RH ↔ `H_0` has only real zeros.** -/
theorem riemannHypothesis_iff_onlyRealZeros_H_zero : RiemannHypothesis ↔ OnlyRealZeros (H 0) :=
  ⟨onlyRealZeros_H_zero, riemannHypothesis_of_onlyRealZeros_H_zero⟩


/-- If every positive-time heat deformation has only real zeros, the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_onlyRealZeros_H_pos
    (h : ∀ t : ℝ, 0 < t → OnlyRealZeros (H t)) : RiemannHypothesis := by
  apply riemannHypothesis_of_onlyRealZeros_H_zero
  exact onlyRealZeros_of_tendstoLocallyUniformly (fun n ↦ differentiable_H _)
    (fun n ↦ h _ (by positivity)) tendstoLocallyUniformly_H_inv_succ (H_zero_ne_zero 0)

end DBN
