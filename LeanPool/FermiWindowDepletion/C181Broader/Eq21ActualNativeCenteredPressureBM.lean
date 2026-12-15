/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualNativeRoofRootLimit
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualNegativePressure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eq21 Actual Native Centered Pressure BM -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology

namespace C181Broader

/-- One common positive approach to zero, seated inside all the
fixed-body physical small-scale admissibility intervals. -/
theorem eq21_actual_common_scale_sequence {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo 0 ε) ∧ Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
  let s (n : ℕ) := (ε / 2) * (1 / ((n : ℝ) + 1))
  have h (n : ℕ) : s n ∈ Ioo 0 ε := by
    refine ⟨by dsimp [s]; positivity, ?_⟩
    have he : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      (by simpa only [one_mul] using le_add_of_nonneg_left (Nat.cast_nonneg n))
    exact (mul_le_mul_of_nonneg_left he (half_pos hε).le).trans_lt
      (by rw [mul_one]; exact half_lt_self hε)
  have h0 : Tendsto s atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (ε / 2)
  exact ⟨s, h, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s h0
    (Eventually.of_forall (fun n => (h n).1))⟩

/-- Choose actual physical directional roots, not interpolated profiles,
along the one common admissible sequence. Convert the exact upstream
normalized 2∫g law to the genuine vertically stretched Haar area. -/
theorem eq21_actual_roof_sample_pressure {d : ℕ} (A F : Set (PhysicalSpace d)) {u p ε : ℝ}
    (hE : ∀ s ∈ Ioo 0 ε, ∃ g, Cor3PhysicalRoof A F s u g)
    (hP : ∀ g : ℝ → (Fin d → ℝ) → ℝ,
      (∀ s ∈ Ioo 0 ε, Cor3PhysicalRoof A F s u (g s)) →
      Tendsto (fun s ↦ 2 * (∫ x, g s x ∂volume) / s^(d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 p))
    (s : ℕ → ℝ) (hS : ∀ n, s n ∈ Ioo 0 ε) (h0 : Tendsto s atTop (𝓝[>] (0 : ℝ))) :
    ∃ g : ℕ → (Fin d → ℝ) → ℝ, (∀ n, Cor3PhysicalRoof A F (s n) u (g n)) ∧
      Tendsto (fun n => (∫ x, g n x) / (s n)^(d + 1)) atTop (𝓝 (p / 2)) := by
  classical
  let G (a : ℝ) : (Fin d → ℝ) → ℝ :=
    if h : a ∈ Ioo 0 ε then (hE a h).choose else 0
  have hG (a : ℝ) (ha : a ∈ Ioo 0 ε) : Cor3PhysicalRoof A F a u (G a) := by
    rw [show G a = (hE a ha).choose from dite_eq_left ha]
    exact (hE a ha).choose_spec
  have t := ((hP G hG).comp h0).div_const (2 : ℝ)
  refine ⟨G ∘ s, fun n => hG (s n) (hS n), ?_⟩
  refine t.congr' (Eventually.of_forall (fun n => ?_))
  change (2 * (∫ x, G (s n) x) / (s n)^(d + 1)) / 2 = (∫ x, G (s n) x) / (s n)^(d + 1)
  ring

/-- Eq. (21) for centered native bodies. Every pressure in this statement
is the canonical real-radius log determinant of the original law.
The common sequence, the actual three roofs, and the positive roots
are all produced from the printed bodies and fields. -/
theorem eq21_actual_native_centered_pressure_bm {d : ℕ} (hd : 0 < d)
    (A F G : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) (hG : IsCompact G) (cG : Convex ℝ G)
    (iG : (interior G).Nonempty) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (bF : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F)
    (bG : Metric.closedBall (0 : PhysicalSpace d) σ ⊆ G)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let e := ((d : ℝ) + 1)⁻¹
    ((cor3ActualPressure A F u)^e + (cor3ActualPressure A G v)^e ≤ (cor3ActualPressure A (F + G)
      (u + v))^e) ∧
    ((¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ G = (fun x => b • x + t) '' F) →
      (cor3ActualPressure A F u)^e + (cor3ActualPressure A G v)^e < (cor3ActualPressure A (F + G)
        (u + v))^e) := by
  have hMi : (interior (F + G)).Nonempty := by
    obtain ⟨x, hx⟩ := iF
    obtain ⟨y, hy⟩ := iG
    exact ⟨x + y, subset_interior_add_left (add_mem_add hx (interior_subset hy))⟩
  have bM : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F + G := by
    intro x hx
    have hz : (0 : PhysicalSpace d) ∈ G := bG (Metric.mem_closedBall_self hσ.le)
    simpa only [add_zero] using add_mem_add (bF hx) hz
  obtain ⟨hp, s₁, t₁, f₁, p₁⟩ := cor3_actual_roof_decompactifies_centered hd A F
    hA cA iA hF cF iF hρ bF hu
  obtain ⟨hq, s₂, t₂, f₂, p₂⟩ := cor3_actual_roof_decompactifies_centered hd A G
    hA cA iA hG cG iG hσ bG hv
  obtain ⟨hr, s₃, t₃, f₃, p₃⟩ := cor3_actual_roof_decompactifies_centered hd A (F + G)
    hA cA iA (hF.add hG) (cF.add cG) hMi hρ bM (add_pos hu hv)
  obtain ⟨s, hs, ht⟩ := eq21_actual_common_scale_sequence (lt_min t₁ (lt_min t₂ t₃))
  obtain ⟨f, hf, tf⟩ := eq21_actual_roof_sample_pressure A F f₁ p₁ s
    (fun n => ⟨(hs n).1, (hs n).2.trans_le (min_le_left _ _)⟩) ht
  obtain ⟨g, hg, tg⟩ := eq21_actual_roof_sample_pressure A G f₂ p₂ s
    (fun n => ⟨(hs n).1, (hs n).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩) ht
  obtain ⟨h, hh, th⟩ := eq21_actual_roof_sample_pressure A (F + G) f₃ p₃ s
    (fun n => ⟨(hs n).1, (hs n).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩) ht
  exact eq21_actual_native_pressure_roots_of_common_scales A F G hF cF iF hG cG iG
    hu hv hp hq hr s (fun n => (hs n).1) f g h hf hg hh tf tg th

end C181Broader
