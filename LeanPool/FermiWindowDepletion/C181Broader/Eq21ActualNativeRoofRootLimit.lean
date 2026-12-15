/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualNativeScaledRoof
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofBMReadback
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofPlane
import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofMix
import Mathlib.Tactic.Positivity

/-! # Eq21 Actual Native Roof Root Limit -/

public section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Pointwise Topology

namespace C181Broader

/-- The exact Fourier coordinate chart commutes with the native Minkowski sum. -/
theorem eq21_actual_native_angular_body_add {d : ℕ} (F G : Set (PhysicalSpace d)) :
    cor3AngularBody (F + G) = cor3AngularBody F + cor3AngularBody G := by
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  change e '' (F + G) = (e '' F) + (e '' G)
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (e.map_add a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, add_mem_add ha hb, e.map_add a b⟩

/-- Positive homothety in the genuine grade chart descends to the same
positive ratio in the physical momentum coordinates. -/
theorem eq21_actual_native_chart_homothety {d : ℕ} (F G : Set (PhysicalSpace d))
    (t : Fin d → ℝ) {b : ℝ} (hb : 0 < b)
    (he : cor3AngularBody G = (fun x => b • x + t) '' cor3AngularBody F) :
    ∃ (v : PhysicalSpace d) (a : ℝ), 0 < a ∧ G = (fun x => a • x + v) '' F := by
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  change e '' G = (fun x => b • x + t) '' (e '' F) at he
  refine ⟨e.symm t, b, hb, ?_⟩
  have h := congrArg (fun T : Set (Fin d → ℝ) => e.symm '' T) he
  simpa only [image_image, e.symm.map_add, e.symm.map_smul, e.symm_apply_apply, image_id'] using h

/-- Finish Appendix A.4 given one genuine positive sequence of scales
and its three same-aperture physical directional roots. The limit
equalities refer to the real integrated roof at each scale, not a
substituted statistic or a separately chosen reference action. -/
theorem eq21_actual_native_pressure_roots_of_common_scales {d : ℕ}
    (A F G : Set (PhysicalSpace d)) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) (hG : IsCompact G) (cG : Convex ℝ G)
    (iG : (interior G).Nonempty) {u v p q r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (f g h : ℕ → (Fin d → ℝ) → ℝ)
    (hf : ∀ n, Cor3PhysicalRoof A F (s n) u (f n))
    (hg : ∀ n, Cor3PhysicalRoof A G (s n) v (g n))
    (hh : ∀ n, Cor3PhysicalRoof A (F + G) (s n) (u + v) (h n))
    (htf : Tendsto (fun n => (∫ x, f n x) / (s n) ^ (d + 1)) atTop (𝓝 (p / 2)))
    (htg : Tendsto (fun n => (∫ x, g n x) / (s n) ^ (d + 1)) atTop (𝓝 (q / 2)))
    (hth : Tendsto (fun n => (∫ x, h n x) / (s n) ^ (d + 1)) atTop (𝓝 (r / 2))) :
    let e := ((d : ℝ) + 1)⁻¹
    (p^e + q^e ≤ r^e) ∧
      ((¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ G = (fun x => b • x + t) '' F) → p^e + q^e <
        r^e)
        := by
  obtain ⟨x, hx⟩ := iF
  obtain ⟨y, hy⟩ := iG
  have hFi : (interior F).Nonempty := ⟨x, hx⟩
  have hGi : (interior G).Nonempty := ⟨y, hy⟩
  have hMi : (interior (F + G)).Nonempty :=
    ⟨x + y, subset_interior_add_left (add_mem_add hx (interior_subset hy))⟩
  choose K hK hKv hKF hKf hKp hVK using fun n =>
    eq21_actual_native_scaled_roof_compact A F hF cF hFi (hs n) hu.le (f n) (hf n)
  choose L hL hLv hLF hLf hLp hVL using fun n =>
    eq21_actual_native_scaled_roof_compact A G hG cG hGi (hs n) hv.le (g n) (hg n)
  choose W hW hWv hWF hWf hWp hVW using fun n =>
    eq21_actual_native_scaled_roof_compact A (F + G) (hF.add hG) (cF.add cG) hMi
      (hs n) (add_nonneg hu.le hv.le) (h n) (hh n)
  have kt : Tendsto (fun n => volume.real (K n : Set ((Fin d → ℝ) × ℝ))) atTop (𝓝 (p / 2)) := by
    simpa only [hVK] using htf
  have lt : Tendsto (fun n => volume.real (L n : Set ((Fin d → ℝ) × ℝ))) atTop (𝓝 (q / 2)) := by
    simpa only [hVL] using htg
  have wt : Tendsto (fun n => volume.real (W n : Set ((Fin d → ℝ) × ℝ))) atTop (𝓝 (r / 2)) := by
    simpa only [hVW] using hth
  obtain ⟨c₁, _, _, v₁⟩ := eq21_actual_native_angular_base_geometry F hF cF hFi
  obtain ⟨c₂, _, _, v₂⟩ := eq21_actual_native_angular_base_geometry G hG cG hGi
  obtain ⟨c₃, _, _, v₃⟩ := eq21_actual_native_angular_base_geometry (F + G) (hF.add hG) (cF.add
    cG) hMi
  obtain ⟨D, hD, kD⟩ := eq21_actual_roof_common_compact_of_convergent_volume _ c₁ v₁
    K hKv hKF hKf hKp (p / 2) kt
  obtain ⟨E, hE, lE⟩ := eq21_actual_roof_common_compact_of_convergent_volume _ c₂ v₂
    L hLv hLF hLf hLp (q / 2) lt
  obtain ⟨T, hT, wT⟩ := eq21_actual_roof_common_compact_of_convergent_volume _ c₃ v₃
    W hWv hWF hWf hWp (r / 2) wt
  have add (n : ℕ) : (K n : Set ((Fin d → ℝ) × ℝ)) + (L n : Set ((Fin d → ℝ) × ℝ))
      ⊆ (W n : Set ((Fin d → ℝ) × ℝ)) := by
    rw [hK n, hL n, hW n]
    apply eq21_actual_vertical_stretch_add_subset
    have hf' := (hf n).2.2.2
    have hg' := (hg n).2.2.2
    have hh' := (hh n).2.2.2
    rw [eq21_actual_native_angular_body_add] at hh' ⊢
    exact cor3_negative_actual_closed_roof_add hf' hg' hh'
  obtain ⟨K', L', W', _, _, _, _, _, kv, lv, _, pk, pl, _, inc, VK, VL, VW⟩ :=
    eq21_actual_roofs_decompactify (cor3AngularBody F) (cor3AngularBody G) K L W
      (D∪E∪T) ((hD.union hE).union hT)
      (fun n x hx => Or.inl (Or.inl (kD n hx)))
      (fun n x hx => Or.inl (Or.inr (lE n hx)))
      (fun n x hx => Or.inr (wT n hx))
      hKv hLv hWv hKF hLF (fun n => (hWF n).trans (eq21_actual_native_angular_body_add F G))
      add (p / 2) (q / 2) (r / 2) kt lt wt
  have B := eq21_actual_pressure_roof_roots_of_limits _ _ _ _ _
    K'.isCompact L'.isCompact W'.isCompact kv lv pk pl inc p q r hp hq hr VK VL VW
  exact ⟨B.1, fun H => B.2.2 (fun ⟨t, b, hb, he⟩ => H (eq21_actual_native_chart_homothety F G t hb
    he))⟩

end C181Broader
