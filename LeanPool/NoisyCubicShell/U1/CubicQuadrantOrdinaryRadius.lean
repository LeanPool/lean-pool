/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicQuadrantPadicRisk

/-! # Cubic Quadrant Ordinary Radius -/

@[expose] public section

namespace U1.N5

open Filter
open scoped Topology PadicInt
noncomputable section

variable (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)

/-- Full submask decision on the literal finite quadrant of side 2R. -/
def quadrantFullDecision (R : ℕ) : ℝ :=
  punctureDecision (quadrantSites (2 * R)) u hu hs δ (truncatedDiagonalLabel (2 * R + 1) R)
    (truncatedDiagonalLabel (2 * R + 1) (2 * R))

private theorem quadrantDigitDecision_uniform (s : ℕ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    TendstoUniformly (fun n a => quadrantDigitDecision s a u hu hs δ n)
      (fun a => quadrantDigitLimit s a u hu hs δ) atTop :=
  by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => eventually_all.mpr fun a => ?_
  filter_upwards [Metric.tendsto_nhds.mp
      (quadrantDigitDecision_tendsto s a u hu hs δ hδ₀.le hδ₁) ε hε] with
    n hn
  rwa [dist_comm]

private theorem tendsto_quadrantWindowIndex (L : ℕ) :
    Tendsto (fun R : ℕ => 2 * R - L) atTop atTop :=
  by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (n + L)] with R hR
  omega

/-- The moving full quadrant decision approaches the constructed profile along
all ordinary radii. For fixed digits the comparison uses exactly the same finite window. -/
theorem quadrantFullDecision_sub_padicDecision_tendsto_zero
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Tendsto (fun R : ℕ =>
      quadrantFullDecision u hu hs δ R - quadrantPadicDecision u hu hs δ (R : ℤ_[2]))
      atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := quadrantFiniteCutoffs_polynomial u hu hs δ hδ₀ hδ₁ 0
  obtain ⟨D,_,hD⟩ := quadrantPadicDecision_cutoff_error u hu hs δ hδ₀ hδ₁ 0
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : 0 < ε/3 := by linarith
  obtain ⟨s, hsC, hsD⟩ := (((tendsto_quadrantDyadicError C 0).eventually
    (gt_mem_nhds hsmall)).and ((tendsto_quadrantDyadicError D 0).eventually
    (gt_mem_nhds hsmall))).exists
  have hwindow : ∀ᶠ R : ℕ in atTop, ∀ a : ZMod (2^s),
      dist (quadrantDigitLimit s a u hu hs δ)
        (quadrantDigitDecision s a u hu hs δ (2*R-2^s)) < ε/3 :=
    (tendsto_quadrantWindowIndex (2^s)).eventually
      (Metric.tendstoUniformly_iff.mp (quadrantDigitDecision_uniform u hu hs δ s hδ₀ hδ₁)
        (ε/3) hsmall)
  filter_upwards [hwindow, eventually_ge_atTop (2^s)] with R hR hlarge
  let a : ZMod (2^s) := R
  let F := quadrantFullDecision u hu hs δ R
  let W := quadrantDigitDecision s a u hu hs δ (2*R-2^s)
  let L := quadrantPadicCutoff u hu hs δ s (R : ℤ_[2])
  let P := quadrantPadicDecision u hu hs δ (R : ℤ_[2])
  have hW : W = punctureDecision (quadrantSites (2*R)) u hu hs δ
      (truncatedDiagonalLabel (2^s) R) (truncatedDiagonalLabel (2^s) (2*R)) := by
    dsimp only [W, a]
    rw [quadrantDigitDecision_natCast, quadrantCutoffDecision,
      show 2^s + (2*R-2^s) = 2*R by omega]
  have hFW : |F-W| < ε/3 := by
    rw [hW]
    exact (hC (2^s) (2*R+1) (2*R) R (2*R) (by positivity) (by omega) le_rfl).trans_lt
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsC)
  have hWL : |W-L| < ε/3 := by
    have he : L = quadrantDigitLimit s a u hu hs δ := by
      dsimp only [L, quadrantPadicCutoff, a]
      rw [map_natCast]
    rw [he, abs_sub_comm]
    exact Real.dist_eq _ _ ▸ hR a
  have hLP : |L-P| < ε/3 := by
    rw [abs_sub_comm]
    exact (hD s (R : ℤ_[2])).trans_lt hsD
  rw [Real.dist_eq, sub_zero]
  change |F-P| < ε
  calc
    |F-P| = |(F-W)+(W-L)+(L-P)| := by ring_nf
    _ ≤ |F-W|+|W-L|+|L-P| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- The risk obtained by applying the native center magnetization to the
full finite quadrant score. The separate panel comparison identifies this
with physical Bayes risk up to the vanishing panel-transfer error. -/
def quadrantFullRisk (R : ℕ) : ℝ :=
  (1 - U1.Chi.selectedMagnetization u hu hs * quadrantFullDecision u hu hs δ R) / 2

theorem quadrantFullRisk_sub_padicRisk_tendsto_zero (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Tendsto
      (fun R : ℕ => quadrantFullRisk u hu hs δ R - quadrantPadicRisk u hu hs δ (R : ℤ_[2]))
      atTop (𝓝 0) :=
  by
  have h :=
    (quadrantFullDecision_sub_padicDecision_tendsto_zero u hu hs δ hδ₀ hδ₁).const_mul
      (-(U1.Chi.selectedMagnetization u hu hs) / 2)
  rw [mul_zero] at h
  refine h.congr fun R => ?_
  unfold quadrantFullRisk quadrantPadicRisk
  ring

end
end U1.N5
