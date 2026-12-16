/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Localization.Measurable
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Localization.LocalSteps

/-! # Deterministic estimates for a near-optimal curve and its extension -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Strip FPPFluctuations.Cells

namespace FPPFluctuations.Tube

universe u

theorem tube_exists_chord_frame (p q : Pt 1) :
    ∃ g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1, g (pt 0 0) = p ∧ g (pt (dist p q) 0) = q := by
  obtain ⟨g, _, h₁, h₂⟩ := Profiles.exists_properRigidMotion (m := 1) le_rfl p q
  have he (r : ℝ) : r • (e₁ : Pt 1) = pt r 0 := by
    apply Profiles.pt_ext
    · simp
    · ext i
      fin_cases i
      simp [pt, e₁, Pt.tr, Pt.mk]
  have hz : pt 0 0 = 0 := (he 0).symm.trans (zero_smul _ _)
  exact ⟨g, by rw [hz, h₁], he _ ▸ h₂⟩

theorem tube_cell_center_dist {x y W : ℝ} {v : Pt 1} (hv : v ∈ vseg x y W) :
    dist v (pt x y) ≤ W / 2 := by
  simpa only [tube_lon_pt, tube_trv_pt, hv.1, sub_self, abs_zero, zero_add] using
    (tube_dist_bounds v (pt x y)).2.2.trans (show
      |Pt.lon v - Pt.lon (pt x y)| + |trv v - trv (pt x y)| ≤ W / 2 by
      simpa only [tube_lon_pt, tube_trv_pt, hv.1, sub_self, abs_zero, zero_add] using hv.2)

theorem tube_center_dist_bounds {s t₀ y₀ y₁ : ℝ} (hs : 0 ≤ s) (hy : |y₁ - y₀| ≤ s) :
    s ≤ dist (pt t₀ y₀) (pt (t₀ + s) y₁) ∧ dist (pt t₀ y₀) (pt (t₀ + s) y₁) ≤ 2 * s := by
  have h := tube_dist_bounds (pt t₀ y₀) (pt (t₀ + s) y₁)
  simp only [tube_lon_pt, tube_trv_pt, show t₀ - (t₀ + s) = -s by ring, abs_neg,
    abs_of_nonneg hs, abs_sub_comm y₀ y₁] at h
  exact ⟨h.1, h.2.2.trans (by linarith only [hy])⟩

theorem tube_passTime_eq_restricted_univ (X : Setting.{u} 1) (ω : X.Ω) (v w : Pt 1) :
    restrictedPassageTime (X.ρ ω) univ v w = X.passTime ω v w := by
  simp [restrictedPassageTime, Setting.passTime, IsotropicVariance.passageTime]

theorem tube_curve_ball (X : Setting.{u} 1) {m M s W t₀ y₀ y₁ R : ℝ} (hm : 0 < m)
    (hM : 0 ≤ M) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hs : 1 ≤ s) (hW : W ≤ s) (hy : |y₁ - y₀| ≤ s)
    (hR : 1 + (3 * M + 1) / m ≤ R) {v w : Pt 1} (hv : v ∈ vseg t₀ y₀ W)
    (hw : w ∈ vseg (t₀ + s) y₁ W) {ω : X.Ω} {γ : RectifiableCurve (Pt 1)}
    (hγ : IsOneOptimal (X.ρ ω) univ v w γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ.toFun t) (pt t₀ y₀) ≤ R * s := by
  have h₁ := tube_cell_center_dist hv
  have h₂ := tube_cell_center_dist hw
  have h₃ := (tube_center_dist_bounds (t₀ := t₀) (zero_le_one.trans hs) hy).2
  have hd : dist v w ≤ 3 * s := by
    have := dist_triangle4 v (pt t₀ y₀) (pt (t₀ + s) y₁) w
    rw [dist_comm (pt (t₀ + s) y₁) w] at this
    linarith only [this, h₁, h₂, h₃, hW]
  have hcost := Profiles.passTime_le_mul_dist (fun ω x => (hρ ω x).2) hM ω v w
  have hb := Localization.dist_le_of_isOneOptimal hγ hm (fun x => (hρ ω x).1) ht
  rw [tube_passTime_eq_restricted_univ] at hb
  have hcurve : dist (γ.toFun t) v ≤ ((3 * M + 1) / m) * s := by
    have hh := (le_div_iff₀ hm).mp hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith only [hh, hcost, mul_le_mul_of_nonneg_left hd hM, hs]
  calc
    _ ≤ dist (γ.toFun t) v + dist v (pt t₀ y₀) := dist_triangle _ _ _
    _ ≤ (1 + (3 * M + 1) / m) * s := by linarith only [hcurve, h₁, hW, hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (zero_le_one.trans hs)

theorem tube_cut_cost (X : Setting.{u} 1) {M : ℝ} (hM : ∀ ω x, X.ρ ω x ≤ M)
    (ω : X.Ω) {v w : Pt 1} {γ : RectifiableCurve (Pt 1)}
    (hγ : IsOneOptimal (X.ρ ω) univ v w γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a b : Pt 1) :
    X.passTime ω a (γ.toFun t) + X.passTime ω (γ.toFun t) b ≤
      X.passTime ω a v + (X.passTime ω v w + 1) + X.passTime ω w b := by
  simpa only [tube_passTime_eq_restricted_univ] using
    Localization.step1_point X hM ω (fun _ => le_rfl) hγ ht a b

private theorem tube_chord_excess {p q : Pt 1} {s W Q : ℝ} (hs : 0 < s)
    (hQ : W ^ 2 = s * Q) (hl : s / 2 ≤ Pt.lon q - Pt.lon p) (ht : |trv q - trv p| ≤ W) :
    dist p q ≤ Pt.lon q - Pt.lon p + Q := by
  have h := tube_dist_sub_lon_le (p := p) (q := q) (by linarith)
  have hh : (trv q - trv p) ^ 2 / (2 * (Pt.lon q - Pt.lon p)) ≤ Q := by
    have hQ₀ : 0 ≤ Q := nonneg_of_mul_nonneg_right (hQ ▸ sq_nonneg W) hs
    rw [div_le_iff₀ (by linarith : 0 < 2 * (Pt.lon q - Pt.lon p))]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hsq
    nlinarith only [hsq, hQ, mul_le_mul_of_nonneg_left hl hQ₀]
  linarith only [h, hh]

/-- At the joins, endpoint displacements of order `W` cost only order `Q`
after telescoping the longitudinal projections. -/
theorem tube_extended_euclidean {s W Q r a b : ℝ} {v w : Pt 1}
    (hs : 0 < s) (hW : 0 ≤ W) (hWs : W ≤ s / 2) (hQ : W ^ 2 = s * Q) (hr : s ≤ r)
    (ha : a ≤ -s) (hb : r + s ≤ b)
    (hv : dist v (pt 0 0) ≤ W / 2) (hw : dist w (pt r 0) ≤ W / 2) :
    dist (pt a 0) v + dist v w + dist w (pt b 0) ≤ b - a + 3 * Q := by
  have ⟨hv₁, hv₂, _⟩ := tube_dist_bounds v (pt 0 0)
  have ⟨hw₁, hw₂, _⟩ := tube_dist_bounds w (pt r 0)
  simp only [tube_lon_pt, tube_trv_pt, sub_zero] at hv₁ hv₂ hw₁ hw₂
  have hvl := abs_le.mp (hv₁.trans hv)
  have hwl := abs_le.mp (hw₁.trans hw)
  have hvt := hv₂.trans hv
  have hwt := hw₂.trans hw
  have h₁ := tube_chord_excess (p := pt a 0) (q := v) hs hQ
    (by simp only [tube_lon_pt]; linarith only [hvl.1, ha, hWs, hs])
    (by simp only [tube_trv_pt, sub_zero]; linarith only [hvt, hW])
  have h₂ := tube_chord_excess (p := v) (q := w) hs hQ
    (by linarith only [hvl.2, hwl.1, hWs, hr])
    ((abs_sub _ _).trans (by linarith only [hvt, hwt]))
  have h₃ := tube_chord_excess (p := w) (q := pt b 0) hs hQ
    (by simp only [tube_lon_pt]; linarith only [hwl.2, hb, hWs, hs])
    (by simpa only [tube_trv_pt, zero_sub, abs_neg] using (show |trv w| ≤ W by linarith))
  simp only [tube_lon_pt] at h₁ h₃
  linarith only [h₁, h₂, h₃]

/-- A point between the extended ends incurs a quadratic excess in its transverse coordinate. -/
theorem tube_detour_lower {s D a b : ℝ} {z : Pt 1}
    (ha : a < Pt.lon z) (hd : dist (pt a 0) z ≤ D * s) :
    b - a + trv z ^ 2 / (2 * (D * s)) ≤ dist (pt a 0) z + dist z (pt b 0) := by
  have h₁ := tube_lon_add_le_dist (p := pt a 0) (q := z)
    (by simpa only [tube_lon_pt, sub_pos] using ha) hd
  have h₂ := (le_abs_self (b - Pt.lon z)).trans <|
    (abs_sub_comm _ _).le.trans ((tube_dist_bounds z (pt b 0)).1)
  simp only [tube_lon_pt, tube_trv_pt, sub_zero] at h₁ h₂
  linarith only [h₁, h₂]

end FPPFluctuations.Tube
