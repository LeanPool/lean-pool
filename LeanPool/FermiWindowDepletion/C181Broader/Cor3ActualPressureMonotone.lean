/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualApertureExchange
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Positivity

/-! # Native aperture and strength monotonicity of the canonical negative pressure -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology
namespace C181Broader

private theorem cor3_actual_roof_mono_body {d : ℕ} {A F G : Set (PhysicalSpace d)}
    (inc : F ⊆ G) {s u : ℝ}
    {f g : (Fin d → ℝ) → ℝ} (hf : Cor3PhysicalRoof A F s u f) (hg : Cor3PhysicalRoof A G s u g) :
    (∫ x, f x ∂volume) ≤ ∫ x, g x ∂volume := by
  have sub : cor3AngularBody F ⊆ cor3AngularBody G := image_mono inc
  apply integral_mono hf.2.2.1 hg.2.2.1
  intro x
  by_cases hx : x ∈ interior (cor3AngularBody F)
  · obtain ⟨k, hk, ht⟩ := cor3_interior_grade_rounding hx
    have incl (n : ℕ) :
        fixedCellLaurentGrade (cor3AngularBody F) n ⊆ fixedCellLaurentGrade (cor3AngularBody G) n
          :=
      fun _ h ↦ smul_set_mono sub h
    have hk' := hk.mono (fun n hn ↦ incl n hn)
    have gx := hg.2.2.2 _ (interior_mono sub hx) k hk' ht
    apply le_of_tendsto_of_tendsto (hf.2.2.2 _ hx k hk ht) gx
    filter_upwards [hk] with n hn
    have h := cor3_negative_monic_log_mono_grade_exponent (cor3PhysicalClosedExterior s A) s u u hn
      (incl n) le_rfl
    exact div_le_div_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg n)
  · rw [hf.2.1 _ hx]
    exact (hg.1 x).1

private theorem cor3_actual_pressure_mono_momentum_centered {d : ℕ} (hd : 0 < d)
    (A F G : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) (hG : IsCompact G) (cG : Convex ℝ G)
    {ρ : ℝ} (hρ : 0 < ρ) (insideF : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F)
    (inc : F ⊆ G) {u : ℝ} (hu : 0 < u) :
    cor3ActualPressure A F u ≤ cor3ActualPressure A G u := by
  classical
  obtain ⟨_, s₀, hs₀, Froof, Flim⟩ :=
    cor3_actual_roof_decompactifies_centered hd A F hA cA iA hF cF iF hρ insideF hu
  obtain ⟨_, s₁, hs₁, Groof, Glim⟩ :=
    cor3_actual_roof_decompactifies_centered hd A G hA cA iA hG cG
      (iF.mono (interior_mono inc)) hρ (insideF.trans inc) hu
  let f (s : ℝ) := if h : s ∈ Ioo 0 s₀ then (Froof s h).choose else 0
  let g (s : ℝ) := if h : s ∈ Ioo 0 s₁ then (Groof s h).choose else 0
  have hf (s : ℝ) (hs : s ∈ Ioo 0 s₀) : Cor3PhysicalRoof A F s u (f s) := by
    simpa only [f, dite_eq_left hs] using (Froof s hs).choose_spec
  have hg (s : ℝ) (hs : s ∈ Ioo 0 s₁) : Cor3PhysicalRoof A G s u (g s) := by
    simpa only [g, dite_eq_left hs] using (Groof s hs).choose_spec
  apply le_of_tendsto_of_tendsto (Flim f hf) (Glim g hg)
  have p : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have sm₀ : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < s₀ := nhdsWithin_le_nhds (Iio_mem_nhds hs₀)
  have sm₁ : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < s₁ := nhdsWithin_le_nhds (Iio_mem_nhds hs₁)
  filter_upwards [p, sm₀, sm₁] with s hsp hsm₀ hsm₁
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cor3_actual_roof_mono_body inc (hf s ⟨hsp, hsm₀⟩)
      (hg s ⟨hsp, hsm₁⟩)) (by norm_num)) (pow_nonneg hsp.le _)

/-- Inclusion in the actual momentum body increases the original
negative pressure. This uses the native monic grade on the same
exterior and its already verified small-s convergence. -/
theorem cor3_actual_pressure_mono_momentum {d : ℕ} (hd : 0 < d)
    (A F G : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) (hG : IsCompact G) (cG : Convex ℝ G)
    (inc : F ⊆ G) {u : ℝ} (hu : 0 < u) :
    cor3ActualPressure A F u ≤ cor3ActualPressure A G u := by
  obtain ⟨x, hx⟩ := iF
  obtain ⟨F₀c, F₀v, F₀i, ρ, hρ, hball⟩ := cor3_actual_centered_body hF cF hx
  obtain ⟨G₀c, G₀v, _⟩ := cor3_actual_centered_body hG cG (interior_mono inc hx)
  have sub : physicalTranslate (-x) F ⊆ physicalTranslate (-x) G := image_mono inc
  have H := cor3_actual_pressure_mono_momentum_centered hd A _ _ hA cA iA F₀c F₀v ⟨0, F₀i⟩
    G₀c G₀v hρ hball sub hu
  simpa only [cor3_actual_pressure_center_momentum] using H

/-- Inclusion in the actual spatial aperture increases the original
canonical negative pressure at any fixed positive field. -/
theorem cor3_actual_pressure_mono_aperture {d : ℕ} (hd : 0 < d)
    (A B F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hB : IsCompact B) (cB : Convex ℝ B)
    (hF : IsCompact F) (cF : Convex ℝ F) (iF : (interior F).Nonempty)
    (inc : A ⊆ B) {u : ℝ} (hu : 0 < u) :
    cor3ActualPressure A F u ≤ cor3ActualPressure B F u := by
  rw [cor3_actual_pressure_exchange A F hA hF u, cor3_actual_pressure_exchange B F hB hF u]
  exact cor3_actual_pressure_mono_momentum hd F A B hF cF iF hA cA iA hB cB inc hu

/-- The genuine negative pressure increases with the actual field.
The same native nonnegative profile is used on both sides. -/
theorem cor3_actual_pressure_mono_field {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    cor3ActualPressure A F u ≤ cor3ActualPressure A F v := by
  obtain ⟨_, h, _, _, _, hh, hpos, _, _, _, _, hP, _, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA hF cA cF iA iF
  rw [(hP u hu).2, (hP v (hu.trans huv)).2]
  unfold eq16NativeNegativePressure
  exact setIntegral_mono_set (hh.intervalIntegrable (a:=0) (b:=v)).1
    (Eventually.of_forall fun t ↦ (hpos t).1)
    (Eventually.of_forall fun _ ht ↦ ⟨ht.1, ht.2.trans huv⟩)

end C181Broader
