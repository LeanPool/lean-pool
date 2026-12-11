/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeFixedCellLimit
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeRoofPhaseScale
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeFieldGridCaps
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeAngularAction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Native small-cell pressure convergence for the actual negative roof -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Pointwise Topology
namespace C181Broader

/-- The momentum-body coordinate chart used by the native Fourier grade. -/
def cor3AngularBody {d : ℕ} (F : Set (PhysicalSpace d)) : Set (Fin d → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' F

/-- Exact compatibility of the Fourier grade chart with a body dilate. -/
theorem cor3_angular_body_smul {d : ℕ} (b : ℝ) (F : Set (PhysicalSpace d)) :
    cor3AngularBody (b • F) = b • cor3AngularBody F := by
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  change e '' ((fun x : PhysicalSpace d ↦ b • x) '' F) =
    (fun x : Fin d → ℝ ↦ b • x) '' (e '' F)
  rw [image_image, image_image]
  exact congrArg (fun f => f '' F) (funext (fun x => e.map_smul b x))

/-- A fixed-cell physical negative roof seats both the exterior directions
and the original plane/tori comparison through its literal grade chart. -/
def Cor3PhysicalRoof {d : ℕ} (A F : Set (PhysicalSpace d)) (s u : ℝ)
    (g : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ x, 0 ≤ g x ∧ g x ≤ u * s / 2) ∧
  (∀ x ∉ interior (cor3AngularBody F), g x = 0) ∧
  Integrable g volume ∧
  Cor3HasDirectionalRoof (cor3AngularBody F) (cor3PhysicalClosedExterior s A) s u g

/-- Higher negative-field strength increases the exact directional roof,
with the same exterior and original grade. -/
theorem cor3_negative_directional_monotone {d : ℕ} {F : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} {s u v : ℝ} (hs : 0 ≤ s) (huv : u ≤ v)
    {f g : (Fin d → ℝ) → ℝ}
    (hf : Cor3HasDirectionalRoof F E s u f) (hg : Cor3HasDirectionalRoof F E s v g)
    {x : Fin d → ℝ} (hx : x ∈ interior F) : f x ≤ g x := by
  obtain ⟨k, hk, ht⟩ := cor3_interior_grade_rounding hx
  apply le_of_tendsto_of_tendsto (hf _ hx k hk ht) (hg _ hx k hk ht)
  filter_upwards [hk] with n hn
  have h := cor3_negative_monic_log_mono_grade_exponent E s u v hn Subset.rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huv hs) (Nat.cast_nonneg n))
  exact div_le_div_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg n)

/-- Fixed-cell roof existence, complete native grade, and exact determinant
normalization in the public physical-body chart. -/
theorem cor3_negative_fixed_cell_in_physical_chart {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (hF : IsCompact F) (cF : Convex ℝ F) {M s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u)
    (body : ∀ x ∈ A, ‖x‖ ≤ M) (small : s * M ≤ Real.pi / 4) :
    ∃ (g : (Fin d → ℝ) → ℝ) (K : ℕ → Finset (LaurentModes d)) (act : ℕ → ℝ),
      Cor3PhysicalRoof A F s u g ∧
      (∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade (cor3AngularBody F) n) ∧
      (∀ (n : ℕ), 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
        (iA : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
          IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (K n) ((s * (n : ℝ)) • A) iA)
            (Real.exp (-(u * (s * (n : ℝ))))) (act n)) ∧
      Tendsto (fun n ↦ act n / (s * (n : ℝ))^(d + 1)) atTop
        (𝓝 ((2 : ℝ) * (∫ x, g x ∂volume) / s^(d + 1))) := by
  have hFc : IsCompact (cor3AngularBody F) :=
    hF.image (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).continuous
  have hFv : Convex ℝ (cor3AngularBody F) := cF.linear_image
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  obtain ⟨D, hD⟩ := hFc.isBounded.subset_closedBall (0 : Fin d → ℝ)
  have box (x : Fin d → ℝ) (hx : x ∈ cor3AngularBody F) (i : Fin d) : |x i| ≤ max 0 D := by
    have hNorm : ‖x‖ ≤ D := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hD hx
    exact ((norm_le_pi_norm x i).trans hNorm).trans (le_max_right _ _)
  obtain ⟨K, g, a, hK, g₁, g₂, g₃, g₄, hAct, hLim⟩ :=
    cor3_negative_fixed_cell_torus_limit hd _ hFc hFv A hA cA hs hu (le_max_left 0 D)
      body small box
  exact ⟨g, K, a, ⟨g₁, g₂, g₃, g₄⟩, hK, hAct, hLim⟩

private theorem cor3_negative_volume_monotone {d : ℕ} {A F : Set (PhysicalSpace d)}
    {s u v : ℝ} (hs : 0 ≤ s) (huv : u ≤ v)
    {f g : (Fin d → ℝ) → ℝ} (hf : Cor3PhysicalRoof A F s u f) (hg : Cor3PhysicalRoof A F s v g) :
    (∫ x, f x ∂volume) ≤ ∫ x, g x ∂volume := by
  apply integral_mono hf.2.2.1 hg.2.2.1
  intro x
  by_cases hx : x ∈ interior (cor3AngularBody F)
  · exact cor3_negative_directional_monotone hs huv hf.2.2.2 hg.2.2.2 hx
  · rw [hf.2.1 _ hx, hg.2.1 _ hx]

/-- Physical field and momentum scaling at fixed cell:
the eroded roof is at least its dimensional factor times the original
one, and the expanded roof is at most that factor. This is the part of
Eq. (41) used in (46); it applies to any actual witnesses. -/
theorem cor3_negative_physical_roof_dilate_bounds {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (hF : IsCompact F) (cF : Convex ℝ F) (h₀ : 0 ∈ F)
    {M s u b : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (hb : 0 < b)
    (body : ∀ x ∈ A, ‖x‖ ≤ M) (small : s * M ≤ Real.pi / 4)
    {f g : (Fin d → ℝ) → ℝ} (hf : Cor3PhysicalRoof A F s u f) (hg : Cor3PhysicalRoof A (b • F) s
      u g) :
    (b ≤ 1 → b^(d + 1) * (∫ x, f x ∂volume) ≤ ∫ x, g x ∂volume) ∧
    (1 ≤ b → (∫ x, g x ∂volume) ≤ b^(d + 1) * (∫ x, f x ∂volume)) := by
  obtain ⟨j, _, _, hj, _⟩ := cor3_negative_fixed_cell_in_physical_chart hd A F hA cA hF cF hs
    (div_nonneg hu hb.le) body small
  have hFv : Convex ℝ (cor3AngularBody F) := cF.linear_image
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  have hz : 0 ∈ cor3AngularBody F := ⟨0, h₀, map_zero _⟩
  have g₁ := hg.2.1
  have g₂ := hg.2.2.2
  rw [cor3_angular_body_smul] at g₁ g₂
  rw [cor3_negative_integrated_roof_phase_scale hFv hz hs.le hu hb hj.2.2.2 g₂ hj.2.1 g₁]
  constructor
  · intro hb₁
    have he : u ≤ u / b := (le_div_iff₀ hb).2 (by nlinarith only [mul_nonneg hu (sub_nonneg.mpr
      hb₁)])
    exact mul_le_mul_of_nonneg_left (cor3_negative_volume_monotone hs.le he hf hj) (pow_nonneg
      hb.le _)
  · intro hb₁
    have he : u / b ≤ u := (div_le_iff₀ hb).2 (by nlinarith only [mul_nonneg hu (sub_nonneg.mpr
      hb₁)])
    exact mul_le_mul_of_nonneg_left (cor3_negative_volume_monotone hs.le he hj hf) (pow_nonneg
      hb.le _)

end C181Broader
