/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import LeanPool.TwoHarmonicPrice.NativeParametricPhysicalResponse
public import LeanPool.TwoHarmonicPrice.NativePlanarMomentSteering

/-! Uniform persistence of exact steering under a small positive selector speed. -/
@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace C201.AppendixB.Selector

/-- A strict margin needs to be checked only at speed zero. -/
theorem steer_from_frozen (F : ℝ × Plane → Plane) (hF : Continuous F) (A : Plane ≃L[ℝ] Plane)
    (w₀ target : Plane) {R : ℝ} (hR : 0 < R)
    (h :
      ∀ w ∈ closedBall (w₀ + A.symm target) R,
        ‖(Complex.equivRealProdCLM.trans A).symm.toContinuousLinearMap‖ *
            ‖F (0, w) - A (w - w₀)‖ <
          R) :
    ∀ᶠ γ in 𝓝 (0 : ℝ), ∃ w ∈ closedBall (w₀ + A.symm target) R, F (γ, w) = target := by
  let B := Complex.equivRealProdCLM.trans A
  let error (z : ℝ × Plane) := F z - A (z.2 - w₀)
  have he : Continuous error :=
    hF.sub (A.continuous.comp (continuous_snd.sub continuous_const))
  have op : IsOpen {z | ‖B.symm.toContinuousLinearMap‖ * ‖error z‖ < R} :=
    isOpen_lt (continuous_const.mul he.norm) continuous_const
  obtain ⟨u, v, hu, _, h0, hv, hs⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_closedBall (w₀ + A.symm target) R) op
      (by rintro ⟨x, y⟩ ⟨hx, hy⟩; obtain rfl := mem_singleton_iff.mp hx; exact h y hy)
  filter_upwards [hu.mem_nhds (h0 (mem_singleton 0))] with γ hγ
  obtain ⟨w, hw, hit⟩ :=
    exists_affine_two_moment_eq_of_continuous_error A w₀ target (fun w => error (γ, w)) hR
      (he.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun w hw => hs (show (γ, w) ∈ u ×ˢ v from ⟨hγ, hv hw⟩))
  exact ⟨w, hw, by simpa only [error, add_sub_cancel] using hit⟩

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  (φ : ℝ × Plane → Flow ℝ≥0 Ω) (ρ : (ℝ × Plane) × Ω →ᵇ ℝ) {lo : ℝ} (hl : 0 < lo)
  (hb : ∀ z, lo ≤ ρ z) (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℝ × Plane → ℝ≥0 → Ω → ℝ)

/-- Pairs the first and second harmonic deficits, each divided by the prescribed scale. -/
def momentPair (m : ℝ) (z : ℝ × Plane) : Plane :=
  ((1 - physicalResponse φ ρ hl hb μ Z 1 z) / m, (1 - physicalResponse φ ρ hl hb μ Z 2 z) / m)

/-- The target consists of the actual two correlations. There is no premise
about response continuity, convergence, or error at a positive speed. -/
theorem physical_moments_exact
    (hc : Continuous (fun z : ℝ≥0 × (ℝ × Plane) × Ω => φ z.2.1 z.1 z.2.2))
    (hZ : Continuous (fun z : ℝ≥0 × (ℝ × Plane) × Ω => Z z.2.1 z.1 z.2.2))
    (A : Plane ≃L[ℝ] Plane) (w₀ target : Plane) {R m : ℝ} (hR : 0 < R) (hm : 0 < m)
    (h :
      ∀ w ∈ closedBall (w₀ + A.symm ((1 - target.1) / m, (1 - target.2) / m)) R,
        ‖(Complex.equivRealProdCLM.trans A).symm.toContinuousLinearMap‖ *
            ‖momentPair φ ρ hl hb μ Z m (0, w) - A (w - w₀)‖ <
          R) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∃ w ∈ closedBall (w₀ + A.symm ((1 - target.1) / m, (1 - target.2) / m)) R,
        physicalResponse φ ρ hl hb μ Z 1 (γ, w) = target.1 ∧
          physicalResponse φ ρ hl hb μ Z 2 (γ, w) = target.2 := by
  have hn := physicalResponse_continuous φ hc ρ hl hb μ Z hZ
  have hF : Continuous (momentPair φ ρ hl hb μ Z m) :=
    ((continuous_const.sub (hn 1)).div_const m).prodMk
      ((continuous_const.sub (hn 2)).div_const m)
  filter_upwards [(steer_from_frozen _ hF A w₀ _ hR h).filter_mono nhdsWithin_le_nhds] with γ
    hγ
  obtain ⟨w, hw, he⟩ := hγ
  have h1 := (div_left_inj₀ hm.ne').mp (congrArg Prod.fst he)
  have h2 := (div_left_inj₀ hm.ne').mp (congrArg Prod.snd he)
  exact ⟨w, hw, sub_right_inj.mp h1, sub_right_inj.mp h2⟩

end C201.AppendixB.Selector
