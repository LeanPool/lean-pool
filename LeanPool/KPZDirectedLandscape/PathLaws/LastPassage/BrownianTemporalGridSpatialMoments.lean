/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridInterpolation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTerminalSpaceMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicSpatialReversal

/-! # Brownian temporal grid spatial moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PathLaws.DL

/-- Both spatial coordinates of a guarded grid readout satisfy the local
moment bound from `brownian_public_terminal_space_grid_increment_memLp` and
`brownian_public_grid_start_spatial_reversal`. -/
theorem brownian_public_grid_spatial_increment_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (n x x' y y' t s : ℝ) (ℓ k : ℤ) (hn : 1 ≤ n)
      (_ht : |t| ≤ b) (_hs : |s| ≤ b) (hgap : 1 / b ≤ s - t)
      (hu : s - t ≤ 2 * b) (hx : |x| ≤ b) (hx' : |x'| ≤ b)
      (hy : |y| ≤ b) (hy' : |y'| ≤ b) (_hdx : |x-x'| ≤ 1) (_hdy : |y-y'| ≤ 1)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ),
    let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
    let Y := brownianPublicGridReadout B b n x' y' t s ℓ k hb hn hgap hu hx' hy' hscale hℓ hk
    MemLp (fun ω => X ω - Y ω) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun ω => X ω - Y ω) (ENNReal.ofReal p) μ ≤
        C * ENNReal.ofReal (Real.sqrt |x-x'| + Real.sqrt |y-y'|) := by
  obtain ⟨C, hC, hterminal⟩ := brownian_public_terminal_space_grid_increment_memLp b hb p hp
  refine ⟨C, hC, ?_⟩
  intro n x x' y y' t s ℓ k hn ht hs hgap hu hx hx' hy hy' hdx hdy hscale hℓ hk Ω _ μ _ B hB hind
  -- Reflect the same Brownian environment to turn the start move into a terminal move.
  let R := fun i ω => reversedIncrementPath 0 (B (-i) ω)
  have hR := brownian_signed_reversed_rows μ B hB hind
  have hstart := hterminal n (-y) (-x) (-x') (-s) (-t) (-k) (-ℓ) hn
    (by simpa only [abs_neg] using hs) (by simpa only [abs_neg] using ht)
    (by linarith) (by simpa only [abs_neg] using hy)
    (by simpa only [abs_neg] using hx) (by simpa only [abs_neg] using hx')
    (by simpa only [neg_sub_neg, abs_sub_comm] using hdx) hscale
    (by push_cast; linarith) (by push_cast; linarith) μ R hR.1 hR.2
  let A := fun ω => brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk ω -
    brownianPublicGridReadout B b n x' y t s ℓ k hb hn hgap hu hx' hy hscale hℓ hk ω
  have hA : MemLp A (ENNReal.ofReal p) μ ∧
      eLpNorm A (ENNReal.ofReal p) μ ≤ C * ENNReal.ofReal (Real.sqrt |x-x'|) := by
    have heq : A = _ := funext (brownian_public_grid_start_spatial_reversal B b n x x' y t s ℓ k hb
      hn hgap hu hx hx' hy hscale hℓ hk)
    rw [heq]
    simpa only [neg_sub_neg, abs_sub_comm] using hstart
  -- Change the terminal coordinate at the intermediate pair (x', y).
  have hY := hterminal n x' y y' t s ℓ k hn ht hs hgap hx' hy hy' hdy hscale hℓ hk μ B hB hind
  let D := fun ω => brownianPublicGridReadout B b n x' y t s ℓ k hb hn hgap hu hx' hy hscale hℓ hk ω
    -
    brownianPublicGridReadout B b n x' y' t s ℓ k hb hn hgap hu hx' hy' hscale hℓ hk ω
  have hD : MemLp D (ENNReal.ofReal p) μ ∧
      eLpNorm D (ENNReal.ofReal p) μ ≤ C * ENNReal.ofReal (Real.sqrt |y-y'|) := hY
  have heq : (fun ω => brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
    ω -
      brownianPublicGridReadout B b n x' y' t s ℓ k hb hn hgap hu hx' hy' hscale hℓ hk ω) = A + D
        := by
    funext ω
    dsimp [A, D, Pi.add_apply]
    ring
  dsimp only
  rw [heq]
  refine ⟨hA.1.add hD.1, ?_⟩
  calc
    eLpNorm (A + D) (ENNReal.ofReal p) μ ≤ eLpNorm A (ENNReal.ofReal p) μ + eLpNorm D
      (ENNReal.ofReal p) μ :=
      eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp)
    _ ≤ C * ENNReal.ofReal (Real.sqrt |x-x'|) + C * ENNReal.ofReal (Real.sqrt |y-y'|) := add_le_add
      hA.2 hD.2
    _ = C * ENNReal.ofReal (Real.sqrt |x-x'| + Real.sqrt |y-y'|) := by
      rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), mul_add]


private theorem spatial_bilinear_four_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ f₁ f₂ f₃ : Ω → ℝ) (u v K : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h₀ : MemLp f₀ p μ) (h₁ : MemLp f₁ p μ) (h₂ : MemLp f₂ p μ) (h₃ : MemLp f₃ p μ)
    (b₀ : eLpNorm f₀ p μ ≤ ENNReal.ofReal K) (b₁ : eLpNorm f₁ p μ ≤ ENNReal.ofReal K)
    (b₂ : eLpNorm f₂ p μ ≤ ENNReal.ofReal K) (b₃ : eLpNorm f₃ p μ ≤ ENNReal.ofReal K)
    (hK : 0 ≤ K) :
    MemLp (fun ω => temporalGridBilinear (f₀ ω) (f₁ ω) (f₂ ω) (f₃ ω) u v) p μ ∧
    eLpNorm (fun ω => temporalGridBilinear (f₀ ω) (f₁ ω) (f₂ ω) (f₃ ω) u v) p μ ≤ ENNReal.ofReal K
      := by
  -- Lift each increment to Lp and transfer the four norm estimates.
  let a := h₀.toLp f₀
  let b := h₁.toLp f₁
  let c := h₂.toLp f₂
  let d := h₃.toLp f₃
  have ha : ‖a‖ ≤ K := by
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_ofReal hK] using ENNReal.toReal_mono ENNReal.ofReal_ne_top b₀
  have hb : ‖b‖ ≤ K := by
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_ofReal hK] using ENNReal.toReal_mono ENNReal.ofReal_ne_top b₁
  have hc : ‖c‖ ≤ K := by
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_ofReal hK] using ENNReal.toReal_mono ENNReal.ofReal_ne_top b₂
  have hd : ‖d‖ ≤ K := by
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_ofReal hK] using ENNReal.toReal_mono ENNReal.ofReal_ne_top b₃
  let W := temporalGridAffine (temporalGridAffine a b u) (temporalGridAffine c d u) v
  have hleft : ‖temporalGridAffine a b u‖ ≤ K := by
    simpa only [sub_zero, temporalGridAffine, smul_zero, add_zero] using
      norm_temporalGridAffine_difference_le a b 0 0 u K hu0 hu1 (by simpa using ha) (by simpa using
        hb)
  have hright : ‖temporalGridAffine c d u‖ ≤ K := by
    simpa only [sub_zero, temporalGridAffine, smul_zero, add_zero] using
      norm_temporalGridAffine_difference_le c d 0 0 u K hu0 hu1 (by simpa using hc) (by simpa using
        hd)
  have hnorm : ‖W‖ ≤ K := by
    simpa only [W, sub_zero, temporalGridAffine, smul_zero, add_zero] using
      norm_temporalGridAffine_difference_le (temporalGridAffine a b u) (temporalGridAffine c d u)
        0 0 v K hv0 hv1 (by simpa using hleft) (by simpa using hright)
  -- The Lp representative is the literal scalar bilinear interpolation.
  have hW := temporalGridBilinear_coe_ae a b c d f₀ f₁ f₂ f₃
    h₀.coeFn_toLp h₁.coeFn_toLp h₂.coeFn_toLp h₃.coeFn_toLp u v
  have hbound : eLpNorm (fun ω => temporalGridBilinear (f₀ ω) (f₁ ω) (f₂ ω) (f₃ ω) u v) p μ
    ≤ ENNReal.ofReal K := by
    rw [← eLpNorm_congr_ae hW, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp).2 (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩


/-- The literal temporal grid interpolant has uniform local spatial moments,
by `brownian_public_grid_spatial_increment_memLp` and `temporalGridBilinear_weights`. -/
theorem brownian_temporal_grid_bilinear_spatial_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n x x' y y' t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ)
      (hn : 1 ≤ n) (hx : |x| ≤ b) (hx' : |x'| ≤ b) (hy : |y| ≤ b) (hy' : |y'| ≤ b)
      (_hdx : |x-x'| ≤ 1) (_hdy : |y-y'| ≤ 1)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+1), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+1), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+1), ∀ j : Fin (M+1),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+1), ∀ j : Fin (M+1),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+1), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) = -n * (t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+1), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) = -n * (s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (i k : ℕ) (hi : i+1 ≤ N) (hk' : k+1 ≤ M)
      (u v : ℝ) (_hu0 : 0 ≤ u) (_hu1 : u ≤ 1) (_hv0 : 0 ≤ v) (_hv1 : v ≤ 1),
    let F := brownianTemporalRectangleGrid B b n x y t₀ s₀ ℓ₀ k₀ N M hb hn hx hy hscale hgap hupper
      hℓ hk
    let G := brownianTemporalRectangleGrid B b n x' y' t₀ s₀ ℓ₀ k₀ N M hb hn hx' hy' hscale hgap
      hupper hℓ hk
    let Z := fun ω => temporalGridBilinear (F ⟨i, by omega⟩ ⟨k, by omega⟩ ω)
        (F ⟨i+1, by omega⟩ ⟨k, by omega⟩ ω) (F ⟨i, by omega⟩ ⟨k+1, by omega⟩ ω)
        (F ⟨i+1, by omega⟩ ⟨k+1, by omega⟩ ω) u v -
      temporalGridBilinear (G ⟨i, by omega⟩ ⟨k, by omega⟩ ω)
        (G ⟨i+1, by omega⟩ ⟨k, by omega⟩ ω) (G ⟨i, by omega⟩ ⟨k+1, by omega⟩ ω)
        (G ⟨i+1, by omega⟩ ⟨k+1, by omega⟩ ω) u v
    MemLp Z (ENNReal.ofReal p) μ ∧ eLpNorm Z (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * (Real.sqrt |x-x'| + Real.sqrt |y-y'|)) := by
  obtain ⟨C, hC, hcorner⟩ := brownian_public_grid_spatial_increment_memLp b hb p hp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n x x' y y' t₀ s₀ ℓ₀ k₀ N M hn hx hx' hy hy' hdx hdy hscale ht hs hgap hupper hℓ hk Ω _ μ _
    B hB hind i k hi hk' u v hu0 hu1 hv0 hv1
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let F := brownianTemporalRectangleGrid B b n x y t₀ s₀ ℓ₀ k₀ N M hb hn hx hy hscale hgap hupper hℓ
    hk
  let G := brownianTemporalRectangleGrid B b n x' y' t₀ s₀ ℓ₀ k₀ N M hb hn hx' hy' hscale hgap
    hupper hℓ hk
  let H := fun a c ω => F a c ω - G a c ω
  let K := C.toReal * (Real.sqrt |x-x'| + Real.sqrt |y-y'|)
  have hK : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg (add_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))
  -- Apply the two-coordinate grid estimate independently at every corner.
  have hH (a : Fin (N+1)) (c : Fin (M+1)) :
      MemLp (H a c) (ENNReal.ofReal p) μ ∧ eLpNorm (H a c) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K
        := by
    have h := hcorner n x x' y y' (t₀ + (a.val : ℝ)/n) (s₀ + (c.val : ℝ)/n)
      (ℓ₀ - (a.val : ℤ)) (k₀ - (c.val : ℤ)) hn (ht a) (hs c) (hgap a c) (hupper a c)
      hx hx' hy hy' hdx hdy hscale (hℓ a) (hk c) μ B hB hind
    have he : ENNReal.ofReal K = C * ENNReal.ofReal (Real.sqrt |x-x'| + Real.sqrt |y-y'|) := by
      dsimp only [K]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]
    rw [he]
    exact h
  let a : Fin (N+1) := ⟨i, by omega⟩
  let a' : Fin (N+1) := ⟨i+1, by omega⟩
  let c : Fin (M+1) := ⟨k, by omega⟩
  let c' : Fin (M+1) := ⟨k+1, by omega⟩
  have h := spatial_bilinear_four_memLp μ (ENNReal.ofReal p) (H a c) (H a' c) (H a c') (H a' c') u v
    K
    hu0 hu1 hv0 hv1 (hH a c).1 (hH a' c).1 (hH a c').1 (hH a' c').1
    (hH a c).2 (hH a' c).2 (hH a c').2 (hH a' c').2 hK
  -- Equal weights distribute the scalar difference over the four corners.
  have heq : (fun ω => temporalGridBilinear (H a c ω) (H a' c ω) (H a c' ω) (H a' c' ω) u v) =
      (fun ω => temporalGridBilinear (F a c ω) (F a' c ω) (F a c' ω) (F a' c' ω) u v -
        temporalGridBilinear (G a c ω) (G a' c ω) (G a c' ω) (G a' c' ω) u v) := by
    funext ω
    simp only [H, temporalGridBilinear]
    ring
  rw [heq] at h
  exact h

end PathLaws.DL
