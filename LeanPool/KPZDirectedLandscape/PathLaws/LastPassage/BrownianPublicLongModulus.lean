/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicLongModulusEstimates

/-! # Brownian public long modulus -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The physical long prefix has a local modulus, by
`brownian_public_long_reference_oscillation`, `brownian_slice_marginal_event`, and
`lastPassage_prefix_readout`; see `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_slice_local_modulus (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n H x y : ℝ) (p : ℕ+),
    1 ≤ n → 1 / b ≤ H → H ≤ 2 * b → |x| ≤ b → |y| ≤ b →
    2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b) →
    (p.val : ℝ) = n * H + 1 →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
    (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ (ℓ : ℤ) (A : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel p.val)) [IsProbabilityMeasure P],
    (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
    iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
    ∀ ε u : ℝ, 0 < ε → ε ≤ 1 → 0 < u →
    ∃ E : Set Ω, NullMeasurableSet E μ ∧
      μ.real E ≤ K * Real.exp (-c * u ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 4)) ∧
      ∀ ω ∉ E, ∀ w : ℝ, |w - y| ≤ ε →
        |n ^ ((1 : ℝ) / 6) * (prefixSliceValue B p ℓ A
          (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)).toNNReal ω -
          Real.sqrt n * (H + (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)))) -
         n ^ ((1 : ℝ) / 6) * (prefixSliceValue B p ℓ A
          (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)).toNNReal ω -
          Real.sqrt n * (H + (H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3))))| ≤ u := by
  -- Choose the reference constants before the slice and window parameters.
  obtain ⟨K, c, hK, hc, href⟩ := brownian_public_long_reference_oscillation b hb
  refine ⟨K, c * (2 : ℝ) ^ (-(3 : ℝ) / 4), hK, by positivity, ?_⟩
  intro n H x y p hn hH hH₂ hx hy hscale hp Ω _ μ _ B hB hind ℓ A P _ hP hPi ε u hε hε₁ hu
  let extra : ℤ := ℓ + 1
  let j : ℤ := extra + 1
  have hpre : ∀ i : Fin p.val, extra ≠ ℓ - (i.val : ℤ) := by
    intro i
    have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
    dsimp [extra]; omega
  have hsuf : ∀ i : Fin p.val, extra ≠ j + (i.val : ℤ) := by
    intro i
    have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
    dsimp [j]; omega
  let F := fun s : ℝ => fun g : Fin (p.val + 1) → C(ℝ≥0, ℝ) =>
    (n ^ ((1 : ℝ) / 6) * (shortExitBulkValue p 0
      (H + 2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3)).toNNReal
      zero_le g - Real.sqrt n * (H + (H +
        2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3))))) / Real.sqrt (2 * ε)
  let D := {g | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    u / Real.sqrt (2 * ε) < |F s g - F t g|}
  let input := fun ω i => forwardIncrementHalfPath A
    (B (@Fin.cons p.val (fun _ => ℤ) extra (fun i : Fin p.val => ℓ - (i.val : ℤ)) i) ω)
  have hsqrt : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.2 (by positivity)
  have htail := href n H x y ε p hn hH hH₂ hx hy hε hε₁ hscale hp P hP hPi
    (u / Real.sqrt (2 * ε)) (div_pos hu hsqrt)
  change MeasurableSet D ∧ (rectangleBrownianInputLaw p P).real D ≤ _ at htail
  refine ⟨input ⁻¹' D, ?_, ?_, ?_⟩
  · exact (brownian_prefix_block_laws μ B hB hind p ℓ extra hpre A P hP
    hPi).1.nullMeasurableSet_preimage htail.1
  · -- Transfer the measurable reference event and rescale its exponent.
    rw [(brownian_slice_marginal_event μ B hB hind p ℓ j extra hpre hsuf A 0 P hP hPi D htail.1).1]
    have hexp : (u / Real.sqrt (2 * ε)) ^ ((3 : ℝ) / 2) =
        (2 : ℝ) ^ (-(3 : ℝ) / 4) * u ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 4) := by
      rw [Real.div_rpow hu.le hsqrt.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ)
        ≤ 2 * ε), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.le]
      norm_num only [show (1 : ℝ) / 2 * (3 / 2) = 3 / 4 by norm_num]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hε.le]
      ring
    rw [hexp] at htail
    convert htail.2 using 1; congr 2; ring
  · intro ω hω w hw
    -- Parameterize both spatial points and use the all-pairs complement.
    obtain ⟨s, hs, hsw⟩ := (brownian_public_long_window_parameter y ε w hε).1 hw
    obtain ⟨t, ht, hty⟩ := (brownian_public_long_window_parameter y ε y hε).1 (by simp [hε.le])
    have hgood : |F s (input ω) - F t (input ω)| ≤ u / Real.sqrt (2 * ε) := by
      apply le_of_not_gt
      intro hh
      exact hω ⟨s, hs, t, ht, hh⟩
    have hread (v : ℝ≥0) : prefixSliceValue B p ℓ A v ω = shortExitBulkValue p 0 v zero_le (input ω)
      := by
      have h := lastPassage_prefix_readout p (fun i => B i ω) ℓ extra A (A + v)
        (le_add_of_nonneg_right v.coe_nonneg)
      have he : (⟨A + (v : ℝ) - A, sub_nonneg.mpr (le_add_of_nonneg_right v.coe_nonneg)⟩ : ℝ≥0) =
          v :=
        NNReal.eq (add_sub_cancel_left A (v : ℝ))
      rw [he] at h
      exact h
    dsimp [F] at hgood
    rw [← hsw, ← hty, ← hread, ← hread, ← sub_div, abs_div, abs_of_pos hsqrt] at hgood
    exact (div_le_div_iff_of_pos_right hsqrt).1 hgood

end PathLaws.DL
end
