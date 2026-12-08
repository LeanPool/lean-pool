/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Hurwitz
public import LeanPool.DeBruijnNewman.RiemannMellin
public import LeanPool.DeBruijnNewman.Xi
import Mathlib.Topology.Order.LiminfLimsup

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

/-- Convergent sequences of real heat times give locally uniform convergence of the transforms. -/
theorem tendstoLocallyUniformly_H {times : ℕ → ℝ} {t : ℝ}
    (htimes : Tendsto times atTop (𝓝 t)) :
    TendstoLocallyUniformly (fun n ↦ H (times n)) (H t) atTop := by
  obtain ⟨bound, hbound⟩ := htimes.bddAbove_range
  have hle (n : ℕ) : times n ≤ bound := hbound (mem_range_self n)
  have ht : t ≤ bound := le_of_tendsto' htimes hle
  have hkernel (s : ℝ) (hs : s ≤ bound) (u : ℝ) (hu : 0 < u) :
      |Real.exp (s * u ^ 2) * Φ u| ≤ |Real.exp (bound * u ^ 2) * Φ u| := by
    have hΦ := Φ_pos hu.le
    rw [abs_of_pos (mul_pos (Real.exp_pos _) hΦ), abs_of_pos (mul_pos (Real.exp_pos _) hΦ)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (sq_nonneg u))) hΦ.le
  have measurableKernel (s : ℝ) :
      Measurable (fun u ↦ Real.exp (s * u ^ 2) * Φ u) := (admissible_expSq_Φ s).1
  simp only [H_eq_cosT]
  refine tendstoLocallyUniformly_cosT (admissible_expSq_Φ bound)
    (fun n ↦ measurableKernel (times n)) (measurableKernel t)
    (fun n ↦ hkernel _ (hle n)) (hkernel _ ht) ?_
  intro u _
  exact ((htimes.mul_const (u ^ 2)).rexp).mul_const (Φ u)

/-- The times at which the heat deformation has only real zeros form a closed set. -/
theorem isClosed_onlyRealZeros_H : IsClosed {t : ℝ | OnlyRealZeros (H t)} :=
  IsSeqClosed.isClosed fun times t hzeros htimes ↦
    onlyRealZeros_of_tendstoLocallyUniformly (fun n ↦ differentiable_H (times n))
      hzeros (tendstoLocallyUniformly_H htimes) (H_zero_ne_zero t)

/-- The positive times `1/(n+1)` give locally uniform convergence to `H 0`. -/
theorem tendstoLocallyUniformly_H_inv_succ :
    TendstoLocallyUniformly (fun n : ℕ ↦ H (1 / ((n : ℝ) + 1))) (H 0) atTop :=
  tendstoLocallyUniformly_H tendsto_one_div_add_atTop_nhds_zero_nat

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
