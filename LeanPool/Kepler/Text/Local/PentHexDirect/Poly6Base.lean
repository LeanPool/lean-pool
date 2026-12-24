/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.Poly5Base
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Poly6Base

Kepler.Text.Local.PentHexDirect.Poly6Base

  Compact finite-dimensional feasible manifold `Poly6 d_min ⊆ (Fin 6 → V3)`,
  exact angle-sum / ear-slicing / main-diag / 6T1 triangulation identities,
  antipodal-vertex exclusion (`tau6 < 0.72` ⇒ all 15 pairs non-collinear),
  continuity of `tau6`, and existence of a lexicographic minimizer `(tau6 v, bbIndex6 v)`.

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/

@[expose] public section

open Kepler.Geom Kepler.Text

namespace Kepler.Text.Local.PentHexDirect

private lemma dihTri_add_le_pi_of_lt_two_pi {a p q r : V3}
    (ha : 0 < ‖a‖) (hp : 0 < ‖cross3 a p‖) (hq : 0 < ‖cross3 a q‖) (hr : 0 < ‖cross3 a r‖)
    (h1 : 0 ≤ det3 a p q) (h2 : 0 ≤ det3 a q r) (h3 : 0 ≤ det3 a p r)
    (hlt2 : dihTri a p q + dihTri a q r < 2 * Real.pi) :
    dihTri a p q + dihTri a q r ≤ Real.pi := by
  by_contra hgt; push Not at hgt
  have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < dihTri a p q + dihTri a q r - Real.pi by
    linarith) (by linarith)
  have hsh := Real.sin_add_pi (dihTri a p q + dihTri a q r - Real.pi); rw [sub_add_cancel] at hsh
  have hnn : 0 ≤ Real.sin (dihTri a p q + dihTri a q r) := by
    rw [(cos_sin_dihTri_add2 ha hp hq hr h1 h2).2]
    positivity
  linarith

/-! ## 1. `Fin 6` Index Helpers & Compact Manifold `Poly6` -/

lemma f6_11 (k : Fin 6) : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
lemma f6_12 (k : Fin 6) : k + 1 + 2 = k + 3 := by fin_cases k <;> decide
lemma f6_13 (k : Fin 6) : k + 1 + 3 = k + 4 := by fin_cases k <;> decide
lemma f6_14 (k : Fin 6) : k + 1 + 4 = k + 5 := by fin_cases k <;> decide
lemma f6_15 (k : Fin 6) : k + 1 + 5 = k := by fin_cases k <;> decide
lemma f6_21 (k : Fin 6) : k + 2 + 1 = k + 3 := by fin_cases k <;> decide
lemma f6_22 (k : Fin 6) : k + 2 + 2 = k + 4 := by fin_cases k <;> decide
lemma f6_23 (k : Fin 6) : k + 2 + 3 = k + 5 := by fin_cases k <;> decide
lemma f6_24 (k : Fin 6) : k + 2 + 4 = k := by fin_cases k <;> decide
lemma f6_25 (k : Fin 6) : k + 2 + 5 = k + 1 := by fin_cases k <;> decide
lemma f6_31 (k : Fin 6) : k + 3 + 1 = k + 4 := by fin_cases k <;> decide
lemma f6_32 (k : Fin 6) : k + 3 + 2 = k + 5 := by fin_cases k <;> decide
lemma f6_33 (k : Fin 6) : k + 3 + 3 = k := by fin_cases k <;> decide
lemma f6_34 (k : Fin 6) : k + 3 + 4 = k + 1 := by fin_cases k <;> decide
lemma f6_35 (k : Fin 6) : k + 3 + 5 = k + 2 := by fin_cases k <;> decide
lemma f6_41 (k : Fin 6) : k + 4 + 1 = k + 5 := by fin_cases k <;> decide
lemma f6_42 (k : Fin 6) : k + 4 + 2 = k := by fin_cases k <;> decide
lemma f6_43 (k : Fin 6) : k + 4 + 3 = k + 1 := by fin_cases k <;> decide
lemma f6_44 (k : Fin 6) : k + 4 + 4 = k + 2 := by fin_cases k <;> decide
lemma f6_45 (k : Fin 6) : k + 4 + 5 = k + 3 := by fin_cases k <;> decide
lemma f6_51 (k : Fin 6) : k + 5 + 1 = k := by fin_cases k <;> decide
lemma f6_52 (k : Fin 6) : k + 5 + 2 = k + 1 := by fin_cases k <;> decide
lemma f6_53 (k : Fin 6) : k + 5 + 3 = k + 2 := by fin_cases k <;> decide
lemma f6_54 (k : Fin 6) : k + 5 + 4 = k + 3 := by fin_cases k <;> decide
lemma f6_55 (k : Fin 6) : k + 5 + 5 = k + 4 := by fin_cases k <;> decide

/-- Three distinct hexagon indices occur in that cyclic order. -/
def IsCyclic6 (a b c : Fin 6) : Prop := 0 < (b - a).val ∧ (b - a).val < (c - a).val

lemma isCyclic6_shift (i a b : Fin 6) (h : 0 < a.val ∧ a.val < b.val) : IsCyclic6 i (i + a) (i + b)
  := by
  unfold IsCyclic6; simpa [add_sub_cancel_left] using h

lemma f6_cyc_rot (a b c : Fin 6) (h : IsCyclic6 a b c) : IsCyclic6 b c a := by
  unfold IsCyclic6 at h ⊢
  have h1 : (b - a).val = 6 - (a - b).val := by
    have : a ≠ b := fun he => by subst he; simp at h
    have := Fin.val_add_eq_ite (a - b) (b - a); simp at this; omega
  have h2 : (c - b).val = (c - a).val - (b - a).val := by
    have := Fin.val_add_eq_ite (b - a) (c - b)
    simp at this
    omega
  have h3 : (a - c).val = 6 - (c - a).val := by
    have : a ≠ c := fun he => by subst he; simp at h
    have := Fin.val_add_eq_ite (c - a) (a - c); simp at this; omega
  omega

lemma f6_cyc_ne (a b c : Fin 6) (h : IsCyclic6 a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  unfold IsCyclic6 at h; refine ⟨?_, ?_, ?_⟩ <;> intro he <;> subst he <;> simp at h

/-- Three-sector angle sum at vertex `i` of a 6-gon using ONLY 1-step & 2-step rays. -/
noncomputable def poly6Angle (v : Fin 6 → V3) (i : Fin 6) : ℝ :=
  dihTri (v i) (v (i + 1)) (v (i + 2)) +
  dihTri (v i) (v (i + 2)) (v (i + 4)) +
  dihTri (v i) (v (i + 4)) (v (i + 5))

/-- Compact feasible manifold of convex 6-gons in `ballAnnulus`. -/
def Poly6 (d_min : ℝ) : Set (Fin 6 → V3) :=
  { v | (∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) ∧
        (∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52) ∧
        (∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 2))) ∧
        (∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 3))) ∧
        (∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v a) (v b) (v c)) ∧
        (∀ i : Fin 6, poly6Angle v i ≤ Real.pi) }

/-- Objective functional `tau6 v = ∑ i, rhoV ‖v i‖ * poly6Angle v i - 4 * (π + sol0V)`. -/
noncomputable def tau6 (v : Fin 6 → V3) : ℝ :=
  (∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i) - 4 * (Real.pi + sol0V)

/-- Number of active `= 2` perimeter edges on `Fin 6`. -/
noncomputable def bbIndex6 (v : Fin 6 → V3) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin 6 => dist (v i) (v (i + 1)) = 2)).card

/-! ## 2. 1-Step & 2-Step Non-Collinearity and `poly6Angle = dihTri` -/

lemma cross3_pos_step1_6 {v : Fin 6 → V3} (hnorm : ∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52) (i : Fin 6) :
      0 < ‖cross3 (v i) (v (i + 1))‖ := by
  have hups := upsX_pos_of_edge (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2 (hedge
    i).1 (hedge i).2
  have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 1)); nlinarith [norm_nonneg (cross3 (v i) (v
    (i + 1)))]

lemma cross3_pos_step2_6 {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hnorm : ∀ i : Fin 6, 2 ≤ ‖v
  i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52)
    (hdiag2 : ∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 2))) (i : Fin 6) : 0 < ‖cross3 (v i) (v (i +
      2))‖ := by
  have h12 : dist (v (i + 1)) (v (i + 2)) ≤ 2.52 := by have := (hedge (i + 1)).2; rwa [f6_11] at
    this
  have hups := upsX_pos_of_two_step (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2
    (hnorm (i + 2)).1 (hnorm (i + 2)).2 (hedge i).2 h12 (le_trans hd (hdiag2 i))
  have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 2)); nlinarith [norm_nonneg (cross3 (v i) (v
    (i + 2)))]

lemma cross3_pos_step12_6 {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hnorm : ∀ i : Fin 6, 2 ≤ ‖v
  i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52) (hdiag2 : ∀ i
      : Fin 6, d_min ≤ dist (v i) (v (i + 2))) (i : Fin 6) :
    0 < ‖cross3 (v i) (v (i + 1))‖ ∧ 0 < ‖cross3 (v i) (v (i + 2))‖ ∧ 0 < ‖cross3 (v i) (v (i + 4))‖
      ∧ 0 < ‖cross3 (v i) (v (i + 5))‖ := by
  refine ⟨cross3_pos_step1_6 hnorm hedge i, cross3_pos_step2_6 hd hnorm hedge hdiag2 i, ?_, ?_⟩
  · have h := cross3_pos_step2_6 hd hnorm hedge hdiag2 (i + 4); rwa [f6_42, cross3_anticomm,
    norm_neg] at h
  · have h := cross3_pos_step1_6 hnorm hedge (i + 5); rwa [f6_51, cross3_anticomm, norm_neg] at h

lemma poly6_cross3_step12 {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) (i :
  Fin 6) :
    0 < ‖cross3 (v i) (v (i + 1))‖ ∧ 0 < ‖cross3 (v i) (v (i + 2))‖ ∧ 0 < ‖cross3 (v i) (v (i + 4))‖
      ∧ 0 < ‖cross3 (v i) (v (i + 5))‖ :=
  cross3_pos_step12_6 hd hv.1 hv.2.1 hv.2.2.1 i

/-- On `Poly6`, `poly6Angle v i = dihTri (v i) (v (i + 1)) (v (i + 5))`! -/
theorem poly6Angle_eq_dihTri_adj {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hv : v ∈ Poly6
  d_min) (i : Fin 6) :
    poly6Angle v i = dihTri (v i) (v (i + 1)) (v (i + 5)) := by
  have ha : 0 < ‖v i‖ := by linarith [(hv.1 i).1]
  obtain ⟨h1, h2, h4, h5⟩ := poly6_cross3_step12 hd hv i; have hle := hv.2.2.2.2.2 i
  have h45_nn : 0 ≤ dihTri (v i) (v (i + 4)) (v (i + 5)) := by
    rw [dihTri_eq_arccos h4 h5]
    exact Real.arccos_nonneg _
  have h124 := dihTri_add_of_det3_nonneg ha h1 h2 h4 (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 2 (by
    decide))) (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 2 4 (by decide))) (by
    unfold poly6Angle at hle
    linarith)
  have h145 := dihTri_add_of_det3_nonneg ha h1 h4 h5 (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 4 (by
    decide))) (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 4 5 (by decide))) (by
    unfold poly6Angle at hle
    linarith)
  unfold poly6Angle; linarith

/-! ## 3. Exact 6-gon Decompositions: Short-Diag, Main-Diag, `6T1` -/

/-- **Exact Ear-Slicing Identity on `Poly6`**. -/
theorem tau6_eq_ear_add_rest {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) (k
  : Fin 6) :
    tau6 v = tauTri (v k) (v (k + 1)) (v (k + 5)) +
      (rhoV ‖v (k + 1)‖ * dihTri (v (k + 1)) (v (k + 2)) (v (k + 5)) + rhoV ‖v (k + 2)‖ * dihTri (v
        (k + 2)) (v (k + 3)) (v (k + 1)) +
       rhoV ‖v (k + 3)‖ * dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) + rhoV ‖v (k + 4)‖ * dihTri (v
         (k + 4)) (v (k + 5)) (v (k + 3)) +
       rhoV ‖v (k + 5)‖ * dihTri (v (k + 5)) (v (k + 1)) (v (k + 4)) - 3 * (Real.pi + sol0V)) := by
  have hsum : (∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i) = rhoV ‖v k‖ * poly6Angle v k + rhoV ‖v (k
    + 1)‖ * poly6Angle v (k + 1) +
      rhoV ‖v (k + 2)‖ * poly6Angle v (k + 2) + rhoV ‖v (k + 3)‖ * poly6Angle v (k + 3) + rhoV ‖v (k
        + 4)‖ * poly6Angle v (k + 4) + rhoV ‖v (k + 5)‖ * poly6Angle v (k + 5) := by
    rw [← Equiv.sum_comp (Equiv.addLeft k), Fin.sum_univ_six]; simp only [Equiv.coe_addLeft,
      add_zero]
  have ha0 := poly6Angle_eq_dihTri_adj hd hv k
  have ha2 : poly6Angle v (k + 2) = dihTri (v (k + 2)) (v (k + 3)) (v (k + 1)) := by rw
    [poly6Angle_eq_dihTri_adj hd hv (k + 2), f6_21, f6_25]
  have ha3 : poly6Angle v (k + 3) = dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) := by rw
    [poly6Angle_eq_dihTri_adj hd hv (k + 3), f6_31, f6_35]
  have ha4 : poly6Angle v (k + 4) = dihTri (v (k + 4)) (v (k + 5)) (v (k + 3)) := by rw
    [poly6Angle_eq_dihTri_adj hd hv (k + 4), f6_41, f6_45]
  have h12_nn : ∀ {a b c : Fin 6}, 0 < ‖cross3 (v a) (v b)‖ → 0 < ‖cross3 (v a) (v c)‖ → 0 ≤ dihTri
    (v a) (v b) (v c) := fun h1 h2 => by rw [dihTri_eq_arccos h1 h2]; exact Real.arccos_nonneg _
  have ha1 : poly6Angle v (k + 1) = dihTri (v (k + 1)) (v (k + 2)) (v (k + 5)) + dihTri (v (k + 1))
    (v (k + 5)) (v k) := by
    obtain ⟨hc1, hc2, hc4, hc5⟩ := poly6_cross3_step12 hd hv (k + 1)
    have hadd := dihTri_add_of_det3_nonneg (by linarith [(hv.1 (k + 1)).1]) hc1 hc2 hc4
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 1) 1 2 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 1) 2 4 (by decide))) (by
        have := hv.2.2.2.2.2 (k + 1)
        unfold poly6Angle at this
        linarith [h12_nn hc4 hc5])
    unfold poly6Angle; rw [← hadd, f6_11, f6_14, f6_15]
  have ha5 : poly6Angle v (k + 5) = dihTri (v (k + 5)) (v k) (v (k + 1)) + dihTri (v (k + 5)) (v (k
    + 1)) (v (k + 4)) := by
    obtain ⟨hc1, hc2, hc4, hc5⟩ := poly6_cross3_step12 hd hv (k + 5)
    have hadd := dihTri_add_of_det3_nonneg (by linarith [(hv.1 (k + 5)).1]) hc2 hc4 hc5
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 5) 2 4 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 5) 4 5 (by decide))) (by
        have := hv.2.2.2.2.2 (k + 5)
        unfold poly6Angle at this
        linarith [h12_nn hc1 hc2])
    unfold poly6Angle; rw [add_assoc, ← hadd, f6_51, f6_52, f6_55]
  unfold tau6; rw [hsum, ha0, ha1, ha2, ha3, ha4, ha5, tauTri_eq_rho_sum]; ring

/-- Drop vertex `k` from a 6-gon to form a 5-gon. -/
def dropVert6 (v : Fin 6 → V3) (k : Fin 6) : Fin 5 → V3 :=
  ![v (k + 5), v (k + 1), v (k + 2), v (k + 3), v (k + 4)]

private lemma dihTri_pi_dot_eq {a b c : V3} (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) (hpi
  : dihTri a b c = Real.pi) :
    ‖a‖ ^ 2 * dot3 b c = dot3 a b * dot3 a c - ‖cross3 a b‖ * ‖cross3 a c‖ := by
  have hcos : Real.cos (dihTri a b c) = -1 := by rw [hpi, Real.cos_pi]
  have hpos := mul_pos hcab hcac
  have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2)
    (dist a b ^ 2)
  rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ←
    four_norm_cross3_sq_eq_upsX] at hid
  have hdot_cr : dot3 (cross3 a b) (cross3 a c) = -(‖cross3 a b‖ * ‖cross3 a c‖) := by
    have hsq : dot3 (cross3 a b) (cross3 a c) ^ 2 ≤ (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 := by
      have hdet : 0 ≤ 4 * ‖a‖ ^ 2 * (4 * det3 a b c ^ 2) := by positivity
      linarith only [hid, hdet]
    rw [dihTri_eq_arccos hcab hcac, Real.cos_arccos (by rw [le_div_iff₀ hpos]; nlinarith only [hsq,
      hpos])
      (by rw [div_le_iff₀ hpos]; nlinarith only [hsq, hpos])] at hcos
    linarith [(div_eq_iff hpos.ne').mp hcos]
  have hlag := dot3_cross3_cross3 a b a c; rw [dot3_self, dot3_comm b a] at hlag; linarith

private lemma dot3_le_07 {a b : V3} (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤
  2.52) (hab1 : 2 ≤ dist a b) : dot3 a b ≤ 0.7 * (‖a‖ * ‖b‖) := by
  have h := dist_sq_eq_dot3 a b; have hsq : 4 ≤ dist a b ^ 2 := by nlinarith only [hab1]
  nlinarith only [h, hsq, mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr ha1), mul_nonneg
    (sub_nonneg.mpr hb2) (sub_nonneg.mpr hb1), mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2)]

private lemma dot3_le_05 {a c : V3} (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖ ≤
  2.52) (hac1 : 2.52 ≤ dist a c) : dot3 a c ≤ 0.5 * (‖a‖ * ‖c‖) := by
  have h := dist_sq_eq_dot3 a c; have hsq : 6.3504 ≤ dist a c ^ 2 := by nlinarith only [hac1]
  nlinarith only [h, hsq, ha1, ha2, hc1, hc2, mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr ha1),
    mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hc1), mul_nonneg (sub_nonneg.mpr ha2)
    (sub_nonneg.mpr hc2)]

private lemma dot3_ge_0205 {b c : V3} (hb1 : 2 ≤ ‖b‖) (_hb2 : ‖b‖ ≤ 2.52) (hc1 : 2 ≤ ‖c‖) (_hc2 :
  ‖c‖ ≤ 2.52) (hbc2 : dist b c ≤ 2.52) : 0.205 * (‖b‖ * ‖c‖) ≤ dot3 b c := by
  have h := dist_sq_eq_dot3 b c
  have hsq : dist b c ^ 2 ≤ 6.3504 := by
    nlinarith only [hbc2, dist_nonneg (x := b) (y := c)]
  nlinarith only [h, hsq, sq_nonneg (‖b‖ - ‖c‖), show (4 : ℝ) ≤ ‖b‖ * ‖c‖ by nlinarith only [hb1,
    hc1]]

private lemma dot3_ge_neg014 {a b : V3} (ha1 : 2 ≤ ‖a‖) (hb1 : 2 ≤ ‖b‖) (hab2 : dist a b ≤ 3.01) :
  -0.14 * (‖a‖ * ‖b‖) ≤ dot3 a b := by
  have h := dist_sq_eq_dot3 a b
  have hsq : dist a b ^ 2 ≤ 9.0601 := by
    nlinarith only [hab2, dist_nonneg (x := a) (y := b)]
  nlinarith only [h, hsq, sq_nonneg (‖a‖ - ‖b‖), show (4 : ℝ) ≤ ‖a‖ * ‖b‖ by nlinarith only [ha1,
    hb1]]

private lemma cross3_sq_eq_dot3 (a b : V3) : ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - dot3 a b ^ 2 :=
  by
  rw [← dot3_self (cross3 a b), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm b a]; ring

lemma dihTri_lt_pi_caseA {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52) (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖
      ≤ 2.52)
    (hab1 : 2 ≤ dist a b) (hab2 : dist a b ≤ 3.01) (hbc2 : dist b c ≤ 2.52) (hac1 : 2.52 ≤ dist a c)
    (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) : dihTri a b c < Real.pi := by
  apply lt_of_le_of_ne (by rw [dihTri_eq_arccos hcab hcac]; exact Real.arccos_le_pi _); intro hpi
  have hcr_prod := dihTri_pi_dot_eq hcab hcac hpi
  have hbc_ge := dot3_ge_0205 hb1 hb2 hc1 hc2 hbc2
  have hab_lo := dot3_ge_neg014 ha1 hb1 hab2; have hab_hi := dot3_le_07 ha1 ha2 hb1 hb2 hab1
  have hac_hi := dot3_le_05 ha1 ha2 hc1 hc2 hac1
  have hcab_sq := cross3_sq_eq_dot3 a b; have hcac_sq := cross3_sq_eq_dot3 a c
  have hac_lo : -(‖a‖ * ‖c‖) ≤ dot3 a c := by
    have hsq : dot3 a c ^ 2 ≤ (‖a‖ * ‖c‖) ^ 2 := by
      rw [mul_pow]
      nlinarith only [sq_nonneg ‖cross3 a c‖, hcac_sq]
    nlinarith only [hsq, mul_nonneg (norm_nonneg a) (norm_nonneg c)]
  have hbc_lhs : 0.205 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) ≤ ‖a‖ ^ 2 * dot3 b c := by
    have := mul_le_mul_of_nonneg_left hbc_ge (sq_nonneg ‖a‖)
    linarith
  have habc_pos : 0 < ‖a‖ ^ 2 * (‖b‖ * ‖c‖) := by positivity
  rcases le_or_gt (dot3 a b) 0 with hab_le | hab_pos <;> rcases le_or_gt (dot3 a c) 0 with hac_le |
    hac_pos
  · have hm := mul_le_mul (show -dot3 a b ≤ 0.14 * (‖a‖ * ‖b‖) by linarith) (show -dot3 a c ≤ ‖a‖ *
    ‖c‖ by linarith) (by linarith) (by positivity)
    nlinarith only [hm, mul_pos hcab hcac, hcr_prod, hbc_lhs, habc_pos]
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hab_le hac_pos.le, mul_pos hcab hcac, hcr_prod,
    hbc_lhs, habc_pos]
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hab_pos.le hac_le, mul_pos hcab hcac, hcr_prod,
    hbc_lhs, habc_pos]
  · have ha4 : 0 < ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2 := by positivity
    have h5 : (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 - (dot3 a b * dot3 a c) ^ 2 =
        ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2 - ‖a‖ ^ 2 * ‖c‖ ^ 2 * dot3 a b ^ 2 - ‖a‖ ^ 2 * ‖b‖ ^ 2 * dot3 a
          c ^ 2 := by rw [mul_pow, hcab_sq, hcac_sq]; ring
    have hdab : dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
      nlinarith only [hab_hi, hab_pos, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
    have hdac : dot3 a c ^ 2 ≤ 0.25 * (‖a‖ ^ 2 * ‖c‖ ^ 2) := by
      nlinarith only [hac_hi, hac_pos, mul_nonneg (norm_nonneg a) (norm_nonneg c)]
    have h3 : ‖a‖ ^ 2 * ‖c‖ ^ 2 * dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2) := by
      nlinarith only [hdab, show 0 ≤ ‖a‖ ^ 2 * ‖c‖ ^ 2 by positivity]
    have h4 : ‖a‖ ^ 2 * ‖b‖ ^ 2 * dot3 a c ^ 2 ≤ 0.25 * (‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2) := by
      nlinarith only [hdac, show 0 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 by positivity]
    nlinarith only [show 0 < (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 - (dot3 a b * dot3 a c) ^ 2 by
      linarith,
      show dot3 a b * dot3 a c - ‖cross3 a b‖ * ‖cross3 a c‖ ≥ 0.205 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) by
        linarith, mul_pos hcab hcac, mul_pos hab_pos hac_pos, habc_pos]

private lemma cross3_ge_071 {a x : V3} (hcx : 0 < ‖cross3 a x‖) (h1 : dot3 a x ^ 2 ≤ 0.49 * (‖a‖ ^ 2
  * ‖x‖ ^ 2)) :
    0.71 * (‖a‖ * ‖x‖) ≤ ‖cross3 a x‖ := by
  have h2 : (0.71 * (‖a‖ * ‖x‖)) ^ 2 ≤ ‖cross3 a x‖ ^ 2 := by
    rw [cross3_sq_eq_dot3]
    nlinarith only [h1, show 0 ≤ ‖a‖ ^ 2 * ‖x‖ ^ 2 by positivity]
  nlinarith only [h2, hcx, show 0 ≤ 0.71 * (‖a‖ * ‖x‖) by positivity]

lemma dihTri_lt_pi_caseB {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52) (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖
      ≤ 2.52)
    (hab1 : 2 ≤ dist a b) (hab2 : dist a b ≤ 2.52) (hbc2 : dist b c ≤ 3.01) (hac1 : 2.52 ≤ dist a c)
    (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) : dihTri a b c < Real.pi := by
  apply lt_of_le_of_ne (by rw [dihTri_eq_arccos hcab hcac]; exact Real.arccos_le_pi _)
  intro hpi
  have hcr_prod := dihTri_pi_dot_eq hcab hcac hpi
  have hab_lo := dot3_ge_0205 ha1 ha2 hb1 hb2 hab2; have hab_hi := dot3_le_07 ha1 ha2 hb1 hb2 hab1
  have hac_hi := dot3_le_05 ha1 ha2 hc1 hc2 hac1; have hbc_lo := dot3_ge_neg014 hb1 hc1 hbc2
  have hP : 0 < ‖a‖ ^ 2 * (‖b‖ * ‖c‖) := by positivity
  have hbc_lhs : -0.14 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) ≤ ‖a‖ ^ 2 * dot3 b c := by
    have := mul_le_mul_of_nonneg_left hbc_lo (sq_nonneg ‖a‖); linarith
  have hab_nn : 0 ≤ dot3 a b := by nlinarith only [hab_lo, show 0 < ‖a‖ * ‖b‖ by positivity]
  have hcab_ge : 0.71 * (‖a‖ * ‖b‖) ≤ ‖cross3 a b‖ := cross3_ge_071 hcab (by
    nlinarith only [hab_hi, hab_nn, show 0 ≤ ‖a‖ * ‖b‖ by positivity])
  by_cases hac_neg : dot3 a c ≤ -0.7 * (‖a‖ * ‖c‖)
  · have hm :=
      mul_le_mul hab_lo (show 0.7 * (‖a‖ * ‖c‖) ≤ -dot3 a c by linarith) (by positivity) hab_nn
    nlinarith only [hm, mul_pos hcab hcac, hcr_prod, hbc_lhs, hP]
  · push Not at hac_neg
    have hcac_ge : 0.71 * (‖a‖ * ‖c‖) ≤ ‖cross3 a c‖ := cross3_ge_071 hcac (by
      have : dot3 a c ≤ 0.7 * (‖a‖ * ‖c‖) := by
        nlinarith only [hac_hi, show 0 ≤ ‖a‖ * ‖c‖ by positivity]
      nlinarith only [this, hac_neg, show 0 ≤ ‖a‖ * ‖c‖ by positivity])
    have hcr_ge : 0.5041 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) ≤ ‖cross3 a b‖ * ‖cross3 a c‖ := by
      nlinarith only [mul_le_mul hcab_ge hcac_ge (by positivity) hcab.le]
    have hdot_le : dot3 a b * dot3 a c ≤ 0.35 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) := by
      rcases le_or_gt (dot3 a c) 0 with hc0 | hc0
      · have := mul_nonpos_of_nonneg_of_nonpos hab_nn hc0; linarith
      · have := mul_le_mul hab_hi hac_hi hc0.le (by positivity); linarith
    linarith

private lemma dihTri_lt_pi_adj5 {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52) (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖
      ≤ 2.52)
    (hab1 : 2 ≤ dist a b) (hab2 : dist a b ≤ 3.01) (hbc2 : dist b c ≤ 3.01) (hsplit : dist a b ≤
      2.52 ∨ dist b c ≤ 2.52)
    (hac1 : 2.52 ≤ dist a c) (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) : dihTri a b c <
      Real.pi :=
  hsplit.elim (fun h => dihTri_lt_pi_caseB ha1 ha2 hb1 hb2 hc1 hc2 hab1 h hbc2 hac1 hcab hcac)
    (fun h => dihTri_lt_pi_caseA ha1 ha2 hb1 hb2 hc1 hc2 hab1 hab2 h hac1 hcab hcac)

/-- **Short-Diagonal Reduction (`std6` → `1AEar + Poly5Pro`)**. -/
theorem poly6_short_diag_split {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) (k : Fin 6)
    (hshort : dist (v (k + 5)) (v (k + 1)) ≤ 3.01) :
    dropVert6 v k ∈ Poly5Pro ∧
    2.52 ≤ dist (dropVert6 v k 0) (dropVert6 v k 1) ∧
    tau6 v = tauTri (v k) (v (k + 1)) (v (k + 5)) + tau5 (dropVert6 v k) := by
  let w := dropVert6 v k
  have hnorm : ∀ i : Fin 5, 2 ≤ ‖w i‖ ∧ ‖w i‖ ≤ 2.52 := fun i => by fin_cases i <;> exact hv.1 _
  have h01_lo : 2.52 ≤ dist (v (k + 5)) (v (k + 1)) := by have := hv.2.2.1 (k + 5); rwa [f6_52] at
    this
  have hedge : ∀ i : Fin 5, 2 ≤ dist (w i) (w (i + 1)) ∧ dist (w i) (w (i + 1)) ≤ edgeHi5 3.01 i :=
    fun i => by
    fin_cases i
    · exact ⟨by change 2 ≤ dist (v (k + 5)) (v (k + 1)); linarith, hshort⟩
    · have h := hv.2.1 (k + 1); rwa [f6_11] at h
    · have h := hv.2.1 (k + 2); rwa [f6_21] at h
    · have h := hv.2.1 (k + 3); rwa [f6_31] at h
    · have h := hv.2.1 (k + 4); rwa [f6_41] at h
  have hdiag : ∀ i : Fin 5, 2.52 ≤ dist (w i) (w (i + 2)) := fun i => by
    fin_cases i
    · have := hv.2.2.2.1 (k + 5); rwa [f6_53] at this
    · have := hv.2.2.1 (k + 1); rwa [f6_12] at this
    · have := hv.2.2.1 (k + 2); rwa [f6_22] at this
    · have := hv.2.2.1 (k + 3); rwa [f6_32] at this
    · have := hv.2.2.2.1 (k + 4); rwa [f6_43] at this
  have hidx_cyc : ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (w a) (w b) (w c) := fun a b c hcyc =>
    by
    let off : Fin 5 → Fin 6 := ![5, 1, 2, 3, 4]
    have hweq : ∀ j : Fin 5, w j = v (k + off j) := fun j => by fin_cases j <;> rfl
    rw [hweq a, hweq b, hweq c]; apply hv.2.2.2.2.1
    have hc : IsCyclic6 (off a) (off b) (off c) := (by unfold IsCyclic5 IsCyclic6; decide :
      ∀ x y z : Fin 5, IsCyclic5 x y z → IsCyclic6 (off x) (off y) (off z)) a b c hcyc
    unfold IsCyclic6 at hc ⊢; simpa [add_sub_add_left_eq_sub] using hc
  have hcr := fun {x y : Fin 5} (hxy : x ≠ y) =>
    cross3_pos_of_bounds_G (e0_hi := 3.01) (le_refl 3.01) (by norm_num) hnorm hedge hdiag hxy
  have h5ang_eq : ∀ j : Fin 5, poly5Angle w j ≤ Real.pi ∧
      poly5Angle w j = dihTri (w j) (w (j + 1)) (w (j + 4)) := fun j => by
    have ha : 0 < ‖w j‖ := by linarith [(hnorm j).1]
    have hc1 := hcr (fin5_ne_add j (by decide : (1 : Fin 5) ≠ 0)); have hc2 := hcr (fin5_ne_add j
      (by decide : (2 : Fin 5) ≠ 0))
    have hc3 := hcr (fin5_ne_add j (by decide : (3 : Fin 5) ≠ 0)); have hc4 := hcr (fin5_ne_add j
      (by decide : (4 : Fin 5) ≠ 0))
    have hd12 := hidx_cyc _ _ _ (isCyclic5_shift j 1 2 (by decide)); have hd23 := hidx_cyc _ _ _
      (isCyclic5_shift j 2 3 (by decide))
    have hd34 := hidx_cyc _ _ _ (isCyclic5_shift j 3 4 (by decide)); have hd13 := hidx_cyc _ _ _
      (isCyclic5_shift j 1 3 (by decide))
    have hd14 := hidx_cyc _ _ _ (isCyclic5_shift j 1 4 (by decide))
    have hedge_adj : ∀ m : Fin 5, edgeHi5 3.01 m ≤ 2.52 ∨ edgeHi5 3.01 (m + 1) ≤ 2.52 := fun m => by
      unfold edgeHi5; fin_cases m <;> simp
    have hlt12 : dihTri (w j) (w (j + 1)) (w (j + 2)) < Real.pi := by
      have h' := (hedge (j + 1)).2; rw [add_assoc] at h'
      exact dihTri_lt_pi_adj5 (hnorm j).1 (hnorm j).2 (hnorm (j + 1)).1 (hnorm (j + 1)).2 (hnorm (j
        + 2)).1 (hnorm (j + 2)).2
        (hedge j).1 (le_trans (hedge j).2 (edgeHi5_le le_rfl _)) (le_trans h' (edgeHi5_le le_rfl _))
        ((hedge_adj j).elim (fun h => Or.inl (le_trans (hedge j).2 h)) (fun h => Or.inr (le_trans h'
          h))) (hdiag j) hc1 hc2
    have hlt34 : dihTri (w j) (w (j + 3)) (w (j + 4)) < Real.pi := by
      rw [dihTri_sym]
      have h41 : j + 4 + 1 = j := by fin_cases j <;> decide
      have h31 : j + 3 + 1 = j + 4 := by fin_cases j <;> decide
      have h4' := (hedge (j + 4)).2; rw [h41] at h4'; have h3' := (hedge (j + 3)).2; rw [h31] at h3'
      exact dihTri_lt_pi_adj5 (hnorm j).1 (hnorm j).2 (hnorm (j + 4)).1 (hnorm (j + 4)).2 (hnorm (j
        + 3)).1 (hnorm (j + 3)).2
        (by rw [dist_comm]; have h := (hedge (j + 4)).1; rwa [h41] at h)
        (by rw [dist_comm]; exact le_trans h4' (edgeHi5_le le_rfl _)) (by
          rw [dist_comm]
          exact le_trans h3' (edgeHi5_le le_rfl _))
        ((hedge_adj (j + 3)).elim (fun h => Or.inr (by rw [dist_comm]; exact le_trans h3' h))
          (fun h => Or.inl (by rw [dist_comm]; rw [h31] at h; exact le_trans h4' h)))
        (by rw [dist_comm]; have h := hdiag (j + 3); rwa [show j + 3 + 2 = j by fin_cases j <;>
          decide] at h) hc4 hc3
    have h23_le : dihTri (w j) (w (j + 2)) (w (j + 3)) ≤ Real.pi := by
      rw [dihTri_eq_arccos hc2 hc3]
      exact Real.arccos_le_pi _
    have h123_le := dihTri_add_le_pi_of_lt_two_pi ha hc1 hc2 hc3 hd12 hd23 hd13 (by linarith)
    have hle : poly5Angle w j ≤ Real.pi := angle_sum3_le_pi_of_lt_two_pi ha hc1 hc2 hc3 hc4 hd12
      hd23 hd34 hd14 (by linarith)
    have h123 := dihTri_add_of_det3_nonneg ha hc1 hc2 hc3 hd12 hd23 h123_le
    have h134 := dihTri_add_of_det3_nonneg ha hc1 hc3 hc4 hd13 hd34 (by
      unfold poly5Angle at hle
      linarith)
    exact ⟨hle, by unfold poly5Angle; linarith⟩
  refine ⟨⟨hnorm, hedge, hdiag, hidx_cyc, fun j => (h5ang_eq j).1⟩, h01_lo, ?_⟩
  rw [tau6_eq_ear_add_rest (by norm_num) hv k]; unfold tau5
  rw [Fin.sum_univ_five, (h5ang_eq 0).2, (h5ang_eq 1).2, (h5ang_eq 2).2, (h5ang_eq 3).2, (h5ang_eq
    4).2]
  simp only [w, dropVert6, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
               Matrix.tail_cons]
  ring

/-- **Exact `6T1` Triangulation Identity on `Poly6`**. -/
theorem poly6_6T1_split {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) :
    tau6 v = tauTri (v 1) (v 0) (v 2) + tauTri (v 3) (v 2) (v 4) +
      tauTri (v 5) (v 4) (v 0) + tauTri (v 0) (v 2) (v 4) := by
  have h1 := poly6Angle_eq_dihTri_adj hd hv 1
  have h3 := poly6Angle_eq_dihTri_adj hd hv 3
  have h5 := poly6Angle_eq_dihTri_adj hd hv 5
  unfold tau6; rw [Fin.sum_univ_six, h1, h3, h5]; unfold poly6Angle; simp only [Fin.isValue,
    Fin.reduceAdd]
  rw [tauTri_eq_rho_sum (v 1), tauTri_eq_rho_sum (v 3), tauTri_eq_rho_sum (v 5), tauTri_eq_rho_sum
    (v 0),
      dihTri_sym (v 1) (v 0) (v 2), dihTri_sym (v 0) (v 2) (v 1), dihTri_sym (v 2) (v 1) (v 0),
      dihTri_sym (v 3) (v 2) (v 4), dihTri_sym (v 2) (v 4) (v 3), dihTri_sym (v 4) (v 3) (v 2),
      dihTri_sym (v 5) (v 4) (v 0), dihTri_sym (v 4) (v 0) (v 5), dihTri_sym (v 0) (v 5) (v 4)]
  ring

/-- Exact 4-gon tau along main diagonal. -/
noncomputable def quadTau (a b c d : V3) : ℝ :=
  rhoV ‖a‖ * dihTri a b d + rhoV ‖b‖ * dihTri b c a +
  rhoV ‖c‖ * dihTri c d b + rhoV ‖d‖ * dihTri d a c - 2 * (Real.pi + sol0V)

private lemma poly6_split_at_main {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) (j : Fin 6)
    (hmain : dist (v j) (v (j + 3)) ≤ 3.01) (hc03 : 0 < ‖cross3 (v j) (v (j + 3))‖) :
    poly6Angle v j = dihTri (v j) (v (j + 1)) (v (j + 3)) + dihTri (v j) (v (j + 3)) (v (j + 5)) :=
      by
  have hnp : 0 < ‖v j‖ := by linarith [(hv.1 j).1]
  obtain ⟨hc1, hc2, hc4, hc5⟩ := poly6_cross3_step12 (by norm_num) hv j
  have hcyc : ∀ {a b : Fin 6}, (0 < a.val ∧ a.val < b.val) → 0 ≤ det3 (v j) (v (j + a)) (v (j + b))
    :=
    fun h => hv.2.2.2.2.1 _ _ _ (isCyclic6_shift j _ _ h)
  have h23_lt : dihTri (v j) (v (j + 2)) (v (j + 3)) < Real.pi := by
    rw [dihTri_sym]
    exact dihTri_lt_pi_caseA (hv.1 j).1 (hv.1 j).2 (hv.1 (j + 3)).1 (hv.1 (j + 3)).2 (hv.1 (j +
      2)).1 (hv.1 (j + 2)).2
      (by linarith [hv.2.2.2.1 j]) hmain (by rw [dist_comm]; have := (hv.2.1 (j + 2)).2; rwa [f6_21]
        at this)
      (hv.2.2.1 j) hc03 hc2
  have h34_lt : dihTri (v j) (v (j + 3)) (v (j + 4)) < Real.pi :=
    dihTri_lt_pi_caseA (hv.1 j).1 (hv.1 j).2 (hv.1 (j + 3)).1 (hv.1 (j + 3)).2 (hv.1 (j + 4)).1
      (hv.1 (j + 4)).2
      (by linarith [hv.2.2.2.1 j]) hmain (by have := (hv.2.1 (j + 3)).2; rwa [f6_31] at this)
      (by rw [dist_comm]; have := hv.2.2.1 (j + 4); rwa [f6_42] at this) hc03 hc4
  have h234_eq := dihTri_add_of_det3_nonneg hnp hc2 hc03 hc4 (hcyc (by decide)) (hcyc (by decide))
    (dihTri_add_le_pi_of_lt_two_pi hnp hc2 hc03 hc4 (hcyc (by decide)) (hcyc (by decide)) (hcyc (by
      decide)) (by linarith))
  have hle := hv.2.2.2.2.2 j; unfold poly6Angle at hle
  have hnn : ∀ {a b : Fin 6}, 0 < ‖cross3 (v j) (v a)‖ → 0 < ‖cross3 (v j) (v b)‖ → 0 ≤ dihTri (v j)
    (v a) (v b) :=
    fun h1 h2 => by rw [dihTri_eq_arccos h1 h2]; exact Real.arccos_nonneg _
  have h123 := dihTri_add_of_det3_nonneg hnp hc1 hc2 hc03 (hcyc (by decide)) (hcyc (by decide)) (by
    linarith [hnn hc03 hc4, hnn hc4 hc5])
  have h345 := dihTri_add_of_det3_nonneg hnp hc03 hc4 hc5 (hcyc (by decide)) (hcyc (by decide)) (by
    linarith [hnn hc1 hc2, hnn hc2 hc03])
  rw [poly6Angle_eq_dihTri_adj (by norm_num) hv j]
  exact dihTri_add_of_det3_nonneg hnp hc1 hc03 hc5 (hcyc (by decide)) (hcyc (by decide)) (by
    linarith)

private lemma poly6_quad_dih_split {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) (a d1 d2 d3 : Fin 6)
    (hlt : dihTri (v a) (v (a + d1)) (v (a + d2)) < Real.pi ∨ dihTri (v a) (v (a + d2)) (v (a + d3))
      < Real.pi)
    (hca1 : 0 < ‖cross3 (v a) (v (a + d1))‖) (hca2 : 0 < ‖cross3 (v a) (v (a + d2))‖) (hca3 : 0 <
      ‖cross3 (v a) (v (a + d3))‖)
    (hd12 : 0 ≤ det3 (v a) (v (a + d1)) (v (a + d2))) (hd23 : 0 ≤ det3 (v a) (v (a + d2)) (v (a +
      d3)))
    (hd13 : 0 ≤ det3 (v a) (v (a + d1)) (v (a + d3))) :
    dihTri (v a) (v (a + d1)) (v (a + d3)) = dihTri (v a) (v (a + d1)) (v (a + d2)) + dihTri (v a)
      (v (a + d2)) (v (a + d3)) := by
  have hsum_lt : dihTri (v a) (v (a + d1)) (v (a + d2)) + dihTri (v a) (v (a + d2)) (v (a + d3)) < 2
    * Real.pi := hlt.elim
    (fun h => by
      have hle : dihTri (v a) (v (a + d2)) (v (a + d3)) ≤ Real.pi := by
        rw [dihTri_eq_arccos hca2 hca3]
        exact Real.arccos_le_pi _
      linarith)
    (fun h => by
      have hle : dihTri (v a) (v (a + d1)) (v (a + d2)) ≤ Real.pi := by
        rw [dihTri_eq_arccos hca1 hca2]
        exact Real.arccos_le_pi _
      linarith)
  exact dihTri_add_of_det3_nonneg (by linarith [(hv.1 a).1]) hca1 hca2 hca3 hd12 hd23
    (dihTri_add_le_pi_of_lt_two_pi (by linarith [(hv.1 a).1]) hca1 hca2 hca3 hd12 hd23 hd13 hsum_lt)

theorem poly6_main_diag_split {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) (i : Fin 6)
    (hmain : dist (v i) (v (i + 3)) ≤ 3.01) :
    tau6 v = quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) +
             quadTau (v (i + 3)) (v (i + 4)) (v (i + 5)) (v i) ∧
    (quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) =
      tauTri (v (i + 1)) (v i) (v (i + 2)) + tauTri (v (i + 3)) (v i) (v (i + 2))) ∧
    (quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) =
      tauTri (v (i + 2)) (v (i + 1)) (v (i + 3)) + tauTri (v i) (v (i + 1)) (v (i + 3))) ∧
    (∀ cDih r1 : ℝ,
      let Q (a b c : V3) : ℝ :=
        (1 / 2) * tauTri a b c + cDih * (dihTri a b c - dihTri b c a - dihTri c a b) + r1 * (2 * ‖a‖
          - ‖b‖ - ‖c‖)
      quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) =
        Q (v (i + 1)) (v (i + 2)) (v i) + Q (v (i + 3)) (v i) (v (i + 2)) +
        Q (v (i + 2)) (v (i + 3)) (v (i + 1)) + Q (v i) (v (i + 1)) (v (i + 3))) := by
  have hc03 : 0 < ‖cross3 (v i) (v (i + 3))‖ := by
    have hups := upsX_pos_of_edge_301 (hv.1 i).1 (hv.1 i).2 (hv.1 (i + 3)).1 (hv.1 (i + 3)).2 (by
      linarith [hv.2.2.2.1 i]) hmain
    have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 3))
    have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
    simp only [hsq] at hups; nlinarith [norm_nonneg (cross3 (v i) (v (i + 3)))]
  have hc30 : 0 < ‖cross3 (v (i + 3)) (v i)‖ := by rwa [cross3_anticomm, norm_neg]
  obtain ⟨hc01, hc02, _, _⟩ := poly6_cross3_step12 (by norm_num) hv i
  obtain ⟨hc12, hc13, _, hc10⟩ := poly6_cross3_step12 (by norm_num) hv (i + 1); rw [f6_11] at hc12;
    rw [f6_12] at hc13; rw [f6_15] at hc10
  obtain ⟨hc23, _, hc20, hc21⟩ := poly6_cross3_step12 (by norm_num) hv (i + 2); rw [f6_21] at hc23;
    rw [f6_24] at hc20; rw [f6_25] at hc21
  obtain ⟨_, _, hc31, hc32⟩ := poly6_cross3_step12 (by norm_num) hv (i + 3); rw [f6_34] at hc31; rw
    [f6_35] at hc32
  have hsplit_0 := poly6_split_at_main hv i hmain hc03
  have hsplit_3 := poly6_split_at_main hv (i + 3) (by rw [f6_33, dist_comm]; exact hmain) (by rwa
    [f6_33])
  rw [f6_31, f6_33, f6_35] at hsplit_3
  have hlt_adj : ∀ m : Fin 6, dihTri (v m) (v (m + 1)) (v (m + 2)) < Real.pi := fun m => by
    obtain ⟨hm1, hm2, _, _⟩ := poly6_cross3_step12 (by norm_num) hv m
    exact dihTri_lt_pi_caseA (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 1)).1 (hv.1 (m + 1)).2 (hv.1 (m +
      2)).1 (hv.1 (m + 2)).2
      (hv.2.1 m).1 (by linarith [(hv.2.1 m).2]) (by have h := (hv.2.1 (m + 1)).2; rwa [f6_11] at h)
        (hv.2.2.1 m) hm1 hm2
  have hlt_rev : dihTri (v (i + 2)) (v (i + 1)) (v i) < Real.pi :=
    dihTri_lt_pi_caseA (hv.1 (i + 2)).1 (hv.1 (i + 2)).2 (hv.1 (i + 1)).1 (hv.1 (i + 1)).2 (hv.1
      i).1 (hv.1 i).2
      (by have h := (hv.2.1 (i + 1)).1; rwa [f6_11, dist_comm] at h)
      (by have h := (hv.2.1 (i + 1)).2; rw [f6_11, dist_comm] at h; linarith)
      (by rw [dist_comm]; exact (hv.2.1 i).2) (by rw [dist_comm]; exact hv.2.2.1 i)
      (by rw [cross3_anticomm, norm_neg]; exact hc12) (by rw [cross3_anticomm, norm_neg]; exact
        hc02)
  have hlt_301 : dihTri (v (i + 3)) (v i) (v (i + 1)) < Real.pi :=
    dihTri_lt_pi_caseA (hv.1 (i + 3)).1 (hv.1 (i + 3)).2 (hv.1 i).1 (hv.1 i).2 (hv.1 (i + 1)).1
      (hv.1 (i + 1)).2
      (by rw [dist_comm]; exact le_trans (by norm_num) (hv.2.2.2.1 i)) (by rw [dist_comm]; exact
        hmain)
      (hv.2.1 i).2 (by have h := hv.2.2.1 (i + 1); rwa [f6_12, dist_comm] at h) hc30 hc31
  have hq_d0 : dihTri (v i) (v (i + 1)) (v (i + 3)) = dihTri (v i) (v (i + 1)) (v (i + 2)) + dihTri
    (v i) (v (i + 2)) (v (i + 3)) :=
    poly6_quad_dih_split hv i 1 2 3 (Or.inl (hlt_adj i)) hc01 hc02 hc03
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 2 (by decide))) (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift
        i 2 3 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 3 (by decide)))
  have hq_d1 : dihTri (v (i + 1)) (v (i + 2)) (v i) = dihTri (v (i + 1)) (v (i + 2)) (v (i + 3)) +
    dihTri (v (i + 1)) (v (i + 3)) (v i) := by
    have h := poly6_quad_dih_split hv (i + 1) 1 2 5
      (Or.inl (hlt_adj (i + 1))) (by rw [f6_11]; exact hc12) (by rw [f6_12]; exact hc13) (by
        rw [f6_15]
        exact hc10)
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 1 2 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 2 5 (by decide))) (hv.2.2.2.2.1 _ _ _
        (isCyclic6_shift (i + 1) 1 5 (by decide)))
    rwa [f6_11, f6_12, f6_15] at h
  have hq_d2 : dihTri (v (i + 2)) (v (i + 3)) (v (i + 1)) = dihTri (v (i + 2)) (v (i + 3)) (v i) +
    dihTri (v (i + 2)) (v i) (v (i + 1)) := by
    have h := poly6_quad_dih_split hv (i + 2) 1 4 5
      (Or.inr (by rw [f6_24, f6_25, dihTri_sym]; exact hlt_rev)) (by rw [f6_21]; exact hc23) (by
        rw [f6_24]
        exact hc20) (by rw [f6_25]; exact hc21)
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 2) 1 4 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 2) 4 5 (by decide))) (hv.2.2.2.2.1 _ _ _
        (isCyclic6_shift (i + 2) 1 5 (by decide)))
    rwa [f6_21, f6_24, f6_25] at h
  have hq_d3 : dihTri (v (i + 3)) (v i) (v (i + 2)) = dihTri (v (i + 3)) (v i) (v (i + 1)) + dihTri
    (v (i + 3)) (v (i + 1)) (v (i + 2)) := by
    have h := poly6_quad_dih_split hv (i + 3) 3 4 5
      (Or.inl (by rw [f6_33, f6_34]; exact hlt_301)) (by rw [f6_33]; exact hc30) (by
        rw [f6_34]
        exact hc31) (by rw [f6_35]; exact hc32)
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 3 4 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 4 5 (by decide))) (hv.2.2.2.2.1 _ _ _
        (isCyclic6_shift (i + 3) 3 5 (by decide)))
    rwa [f6_33, f6_34, f6_35] at h
  have htri1 : quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) = tauTri (v (i + 1)) (v i) (v (i +
    2)) + tauTri (v (i + 3)) (v i) (v (i + 2)) := by
    unfold quadTau; rw [hq_d0, hq_d2, tauTri_eq_rho_sum (v (i + 1)), tauTri_eq_rho_sum (v (i + 3)),
      dihTri_sym (v (i + 1)) (v i) (v (i + 2)), dihTri_sym (v i) (v (i + 2)) (v (i + 1)), dihTri_sym
        (v (i + 2)) (v (i + 1)) (v i)]; ring
  have htri2 : quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) = tauTri (v (i + 2)) (v (i + 1)) (v
    (i + 3)) + tauTri (v i) (v (i + 1)) (v (i + 3)) := by
    unfold quadTau; rw [hq_d1, hq_d3, tauTri_eq_rho_sum (v (i + 2)), tauTri_eq_rho_sum (v i),
      dihTri_sym (v (i + 2)) (v (i + 1)) (v (i + 3)), dihTri_sym (v (i + 1)) (v (i + 3)) (v (i +
        2)), dihTri_sym (v (i + 3)) (v (i + 2)) (v (i + 1))]; ring
  refine ⟨?_, htri1, htri2, fun cDih r1 => ?_⟩
  · have hsum : (∑ m : Fin 6, rhoV ‖v m‖ * poly6Angle v m) =
        rhoV ‖v i‖ * poly6Angle v i + rhoV ‖v (i + 1)‖ * poly6Angle v (i + 1) + rhoV ‖v (i + 2)‖ *
          poly6Angle v (i + 2) +
        rhoV ‖v (i + 3)‖ * poly6Angle v (i + 3) + rhoV ‖v (i + 4)‖ * poly6Angle v (i + 4) + rhoV ‖v
          (i + 5)‖ * poly6Angle v (i + 5) := by
      rw [← Equiv.sum_comp (Equiv.addLeft i), Fin.sum_univ_six]; simp only [Equiv.coe_addLeft,
        add_zero]
    have ha1 := poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 1); rw [f6_11, f6_15] at ha1
    have ha2 := poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 2); rw [f6_21, f6_25] at ha2
    have ha4 := poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 4); rw [f6_41, f6_45] at ha4
    have ha5 := poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 5); rw [f6_51, f6_55] at ha5
    unfold tau6 quadTau; rw [hsum, hsplit_0, ha1, ha2, hsplit_3, ha4, ha5]; ring
  · have hswap : ∀ a b c : V3, tauTri a b c = tauTri a c b := fun a b c => by
      rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a
        b]; ring
    dsimp only; rw [hswap (v (i + 1)) (v (i + 2)) (v i), hswap (v (i + 2)) (v (i + 3)) (v (i + 1))]
    linear_combination (1 / 2) * htri1 + (1 / 2) * htri2 - cDih * hq_d0 - cDih * hq_d1 - cDih *
      hq_d2 - cDih * hq_d3

private lemma sol0V_bounds6 : (0.55 : ℝ) < sol0V ∧ sol0V < 0.552 := by
  unfold sol0V solY dihY dihXf
  rw [show deltaX (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 128 by unfold deltaX; norm_num,
      show deltaX4 (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 16 by unfold deltaX4; norm_num,
      show (4 : ℝ) * (2 * 2) * 128 = 2048 by norm_num]
  have h1 : |-16| < Real.sqrt 2048 := by
    rw [abs_neg, abs_of_pos (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrt : atn2 (Real.sqrt 2048) (-16) = -Real.arctan (1 / Real.sqrt 8) := by
    unfold atn2; simp only [h1, ↓reduceIte]
    rw [show Real.sqrt 2048 = 16 * Real.sqrt 8 by rw [show (2048 : ℝ) = 16 ^ 2 * 8 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)],
        show (-16 : ℝ) / (16 * Real.sqrt 8) = -(1 / Real.sqrt 8) by
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 8)], Real.arctan_neg]
  have h1s8_lo : (0.3535 : ℝ) ≤ 1 / Real.sqrt 8 := (le_div_iff₀ (Real.sqrt_pos.mpr (by
    norm_num))).mpr <| by
    have hsq : (0.3535 * Real.sqrt 8) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 8]
  have h1s8_hi : 1 / Real.sqrt 8 ≤ (0.3536 : ℝ) := (div_le_iff₀ (Real.sqrt_pos.mpr (by
    norm_num))).mpr <| by
    have hsq : (1 : ℝ) ^ 2 ≤ (0.3536 * Real.sqrt 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 8]
  have hat_lb : (0.33975 : ℝ) ≤ Real.arctan 0.3535 := by
    have := arctan_ge_poly7 (by norm_num : (0 : ℝ) ≤ 0.3535)
    norm_num at this
    linarith
  have hat_ub : Real.arctan 0.3536 < 0.3401 := by
    let g : ℝ → ℝ := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t
    have hdg : ∀ t : ℝ, HasDerivAt g (t ^ 6 / (1 + t ^ 2)) t := fun t =>
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add ((hasDerivAt_pow 5
        t).div_const 5)).sub
        (Real.hasDerivAt_arctan t)).congr_deriv (by
          field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
          ring)
    have hle := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_iff_continuousAt.mpr fun t =>
      (hdg t).continuousAt).continuousOn
      (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) (fun t _ => by
        rw [(hdg t).deriv]
        positivity))
      Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ 0.3536) (by norm_num)
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_div,
      add_zero, Real.arctan_zero] at hle
    norm_num at hle; linarith
  rw [hrt]; have := le_trans hat_lb (Real.arctan_le_arctan_iff.mpr h1s8_lo); have := lt_of_le_of_lt
    (Real.arctan_le_arctan_iff.mpr h1s8_hi) hat_ub
  have := Real.pi_gt_d4; have := Real.pi_lt_d4; constructor <;> linarith

private lemma poly6_flat_of_det0 {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (hshort : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (m : Fin 6) (hdm0 : det3 (v m) (v (m + 1)) (v (m + 5)) = 0) :
    poly6Angle v m = Real.pi := by
  rw [poly6Angle_eq_dihTri_adj hd hv m]
  have hm_pos : 0 < dihTri (v m) (v (m + 1)) (v (m + 5)) :=
    dihY_pos_of_diag_ge_301 (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 1)).1 (hv.1 (m + 1)).2 (hv.1 (m + 5)).1
      (hv.1 (m + 5)).2
      (by have h := (hshort (m + 5)).le; rw [f6_52, dist_comm] at h; exact h)
      (by have h := (hv.2.1 (m + 5)).1; rw [f6_51, dist_comm] at h; exact h)
      (by have h := (hv.2.1 (m + 5)).2; rw [f6_51, dist_comm] at h; exact h) (hv.2.1 m).1 (hv.2.1
        m).2
  obtain ⟨hm1, _, _, hm5⟩ := poly6_cross3_step12 hd hv m
  have hs := (cos_sin_dihTri (by linarith [(hv.1 m).1]) hm1 hm5 (by rw [hdm0])).2
  rw [hdm0, mul_zero, zero_div] at hs
  have hle_pi : dihTri (v m) (v (m + 1)) (v (m + 5)) ≤ Real.pi := by
    rw [dihTri_eq_arccos hm1 hm5]; exact Real.arccos_le_pi _
  by_contra hne_pi
  linarith [Real.sin_pos_of_pos_of_lt_pi hm_pos (lt_of_le_of_ne hle_pi hne_pi)]

private lemma poly6_pole_bound {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (hshort : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2))) (m : Fin 6) :
    (1.47 : ℝ) ≤ rhoV ‖v m‖ * poly6Angle v m + (rhoV ‖v (m + 1)‖ - 1) * Real.pi + (rhoV ‖v (m + 5)‖
      - 1) * Real.pi := by
  have hsol_bounds := sol0V_bounds6
  have hrho_ge_one : ∀ y : ℝ, 2 ≤ y → 1 ≤ rhoV y := fun y hy => by
    unfold rhoV const1
    have : 0 ≤ (solY 2 2 2 2 2 2 / Real.pi) * (y - 2) / (2.52 - 2) :=
      div_nonneg (mul_nonneg (div_pos (by change (0 : ℝ) < sol0V; linarith [hsol_bounds.1])
        Real.pi_pos).le (by linarith)) (by norm_num)
    linarith
  have hr0 := hrho_ge_one _ (hv.1 m).1
  have hr1 := hrho_ge_one _ (hv.1 (m + 1)).1
  have hr5 := hrho_ge_one _ (hv.1 (m + 5)).1
  have hang_nn : 0 ≤ poly6Angle v m := by
    rw [poly6Angle_eq_dihTri_adj hd hv m]; obtain ⟨hm1, _, _, hm5⟩ := poly6_cross3_step12 hd hv m
    rw [dihTri_eq_arccos hm1 hm5]; exact Real.arccos_nonneg _
  have h301 : 3.01 ≤ dist (v (m + 1)) (v (m + 5)) := by
    have := (hshort (m + 5)).le
    rw [f6_52, dist_comm] at this
    exact this
  have he5 : 2 ≤ dist (v m) (v (m + 5)) ∧ dist (v m) (v (m + 5)) ≤ 2.52 := by
    have := hv.2.1 (m + 5)
    rw [f6_51, dist_comm] at this
    exact this
  have he1 := hv.2.1 m
  set x1 := ‖v m‖ * ‖v m‖; set x2 := ‖v (m + 1)‖ * ‖v (m + 1)‖; set x3 := ‖v (m + 5)‖ * ‖v (m + 5)‖
  set x4 := dist (v (m + 1)) (v (m + 5)) * dist (v (m + 1)) (v (m + 5))
  set x5 := dist (v m) (v (m + 5)) * dist (v m) (v (m + 5)); set x6 := dist (v m) (v (m + 1)) * dist
    (v m) (v (m + 1))
  by_cases hsmall : ‖v (m + 1)‖ ≤ 2.20 ∧ ‖v (m + 5)‖ ≤ 2.20
  · have hd4_neg : deltaX4 x1 x2 x3 x4 x5 x6 < 0 := by
      unfold deltaX4
      have hx1 : (4 : ℝ) ≤ x1 ∧ x1 ≤ 6.3504 := ⟨by nlinarith only [(hv.1 m).1], by nlinarith only
        [(hv.1 m).1, (hv.1 m).2]⟩
      have hx2b : x2 ≤ 4.84 := by nlinarith only [(hv.1 (m + 1)).1, hsmall.1]
      have hx3b : x3 ≤ 4.84 := by nlinarith only [(hv.1 (m + 5)).1, hsmall.2]
      have hx4a : (9.0601 : ℝ) ≤ x4 := by nlinarith only [h301]
      have hx5b : x5 ≤ 6.3504 := by nlinarith only [he5.1, he5.2]
      have hx6b : x6 ≤ 6.3504 := by nlinarith only [he1.1, he1.2]
      have h1 : -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - x4 + x5 +
        x6) ≤
          -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - 18.1202 + x5 + x6) := by
            nlinarith only [hx1.1, hx4a]
      have hx2a : (4 : ℝ) ≤ x2 := by nlinarith only [(hv.1 (m + 1)).1]
      have hx3a : (4 : ℝ) ≤ x3 := by nlinarith only [(hv.1 (m + 5)).1]
      have h2 : x2 * x5 + x3 * x6 - x5 * x6 + x1 * (x5 + x6) ≤ x2 * 6.3504 + x3 * 6.3504 - 6.3504 *
        6.3504 + x1 * (6.3504 + 6.3504) := by
        nlinarith only [mul_nonneg (show 0 ≤ x1 + x2 - x6 by linarith only [hx1.1, hx2a, hx6b])
          (show 0 ≤ 6.3504 - x5 by linarith only [hx5b]),
          mul_nonneg (show 0 ≤ x1 + x3 - 6.3504 by linarith only [hx1.1, hx3a]) (show 0 ≤ 6.3504 -
            x6 by linarith only [hx6b])]
      have h3 : -x2 * x3 + (x1 + 6.3504) * (x2 + x3) ≤ -4.84 * 4.84 + (x1 + 6.3504) * (4.84 + 4.84)
        := by
        nlinarith only [mul_nonneg (show 0 ≤ x1 + 6.3504 - x3 by linarith only [hx1.1, hx3b]) (show
          0 ≤ 4.84 - x2 by linarith only [hx2b]),
          mul_nonneg (show 0 ≤ x1 + 6.3504 - 4.84 by linarith only [hx1.1]) (show 0 ≤ 4.84 - x3 by
            linarith only [hx3b])]
      nlinarith only [h1, h2, h3, sq_nonneg (x1 - 4), hx1.1, hx1.2]
    have hgt_pi2 : Real.pi / 2 < poly6Angle v m := by
      rw [poly6Angle_eq_dihTri_adj hd hv m]
      exact dihY_gt_pi_div_two_of_deltaX4_neg hd4_neg
    have hpi_gt := Real.pi_gt_d4
    nlinarith only [hr0, hr1, hr5, hang_nn, hgt_pi2, hpi_gt]
  · have hbig : 2.20 ≤ ‖v (m + 1)‖ ∨ 2.20 ≤ ‖v (m + 5)‖ := by
      by_contra h
      push Not at h
      exact hsmall ⟨h.1.le, h.2.le⟩
    have hsol_gt := hsol_bounds.1
    have hrho_eq : ∀ y : ℝ, (rhoV y - 1) * Real.pi = sol0V * (y - 2) / 0.52 := fun y => by
      unfold rhoV const1 sol0V
      field_simp [Real.pi_ne_zero]
      ring
    have hrho_add : 0.21 ≤ (rhoV ‖v (m + 1)‖ - 1) * Real.pi + (rhoV ‖v (m + 5)‖ - 1) * Real.pi := by
      rw [hrho_eq, hrho_eq]
      have hnn : ∀ y : ℝ, 2 ≤ y → 0 ≤ sol0V * (y - 2) / 0.52 := fun y hy => div_nonneg (mul_nonneg
        (by linarith only [hsol_gt]) (by linarith only [hy])) (by norm_num)
      have hge : ∀ y : ℝ, 2.20 ≤ y → 0.21 ≤ sol0V * (y - 2) / 0.52 := fun y hy => by
        rw [le_div_iff₀ (by norm_num)]; nlinarith only [hsol_gt, hy]
      rcases hbig with hb1 | hb5 <;> linarith [hge _ (by assumption), hnn _ (hv.1 (m + 1)).1, hnn _
        (hv.1 (m + 5)).1]
    have hang_ge : 1.26 ≤ poly6Angle v m := by
      rw [poly6Angle_eq_dihTri_adj hd hv m]; unfold dihTri dihY dihXf
      by_cases hd4n : deltaX4 x1 x2 x3 x4 x5 x6 < 0
      · have := Real.pi_gt_d4; have := atn2_pos_of_y_pos (Real.sqrt_nonneg (4 * x1 * deltaX x1 x2 x3
        x4 x5 x6)) (neg_pos.mpr hd4n); linarith
      · push Not at hd4n
        have hd4_le := deltaX4_le_14_of_diag_ge_301 (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 1)).1 (hv.1 (m
          + 1)).2 (hv.1 (m + 5)).1 (hv.1 (m + 5)).2 h301 he5.1 he5.2 he1.1 he1.2
        have h4Δ : 2108 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
          nlinarith only [hd4n, hd4_le, upsX_ge_48_of_box (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 1)).1
            (hv.1 (m + 1)).2 he1.1 he1.2,
            upsX_ge_48_of_box (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 5)).1 (hv.1 (m + 5)).2 he5.1 he5.2,
              four_x1_deltaX_add_deltaX4_sq x1 x2 x3 x4 x5 x6]
        have hsq_ge : 45.9 ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := Real.le_sqrt_of_sq_le
          (by linarith only [h4Δ])
        have habs : |-deltaX4 x1 x2 x3 x4 x5 x6| < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
          by rw [abs_neg, abs_of_nonneg hd4n]; linarith only [hd4_le, hsq_ge]
        have hatn : atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) (-deltaX4 x1 x2 x3 x4 x5
          x6) =
            Real.arctan (-deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
              := by unfold atn2; simp only [habs, ↓reduceIte]
        have hrat : -0.31 ≤ -deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5
          x6) := by rw [le_div_iff₀ (by linarith only [hsq_ge])]; nlinarith only [hd4_le, hsq_ge]
        have harc : -0.31 ≤ Real.arctan (-0.31) := by
          have hlt : Real.arctan 0.31 ≤ 0.31 := by
            let g : ℝ → ℝ := fun t => t - Real.arctan t
            have hdg : ∀ t : ℝ, HasDerivAt g (t ^ 2 / (1 + t ^ 2)) t := fun t =>
              ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).congr_deriv (by
                field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
                ring)
            have hle := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_iff_continuousAt.mpr
              fun t => (hdg t).continuousAt).continuousOn
              (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) (fun t _ => by
                rw [(hdg t).deriv]
                positivity)) Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ 0.31) (by norm_num)
            simp only [g, sub_zero, Real.arctan_zero] at hle; linarith
          rw [show (-0.31 : ℝ) = -(0.31 : ℝ) by norm_num, Real.arctan_neg]; linarith
        rw [hatn]; have := Real.pi_gt_d4; linarith only [this, harc, Real.arctan_le_arctan_iff.mpr
          hrat]
    nlinarith only [hr0, hrho_add, hang_ge]

/-- **Antipodal-Vertex Exclusion on `Poly6`**:
If `v ∈ Poly6 d_min`, all 6 short diagonals are `> 3.01`, and `tau6 v < 0.72`, then
**EVERY** pair of distinct vertices `i ≠ j` in `Fin 6` satisfies `0 < ‖cross3 (v i) (v j)‖`! -/
theorem poly6_cross3_pos_all_of_tau_lt {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (hshort : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (htau : tau6 v < 0.72) {i j : Fin 6} (hij : i ≠ j) :
    0 < ‖cross3 (v i) (v j)‖ := by
  have h12 := poly6_cross3_step12 hd hv i
  have hcases : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact h12.1
  · exact h12.2.1
  · by_contra hle
    have hcr0 : ‖cross3 (v i) (v (i + 3))‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hups0 : (‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (‖v i‖ + ‖v (i + 3)‖ - dist (v i)
      (v (i + 3))) *
        (‖v i‖ - ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (-‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i +
          3))) = 0 := by
      have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 3)); rw [hcr0] at h4
      have hfac : upsX (‖v i‖ ^ 2) (‖v (i + 3)‖ ^ 2) (dist (v i) (v (i + 3)) ^ 2) =
          (‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (‖v i‖ + ‖v (i + 3)‖ - dist (v i) (v (i +
            3))) *
          (‖v i‖ - ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (-‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i
            + 3))) := by unfold upsX; ring
      linarith
    have hdi3 : 2 ≤ dist (v i) (v (i + 3)) := le_trans hd (hv.2.2.2.1 i)
    have hanti : dist (v i) (v (i + 3)) = ‖v i‖ + ‖v (i + 3)‖ := by
      have := (hv.1 i).1; have := (hv.1 i).2; have := (hv.1 (i + 3)).1; have := (hv.1 (i + 3)).2
      simp only [mul_eq_zero] at hups0; rcases hups0 with ((h|h)|h)|h <;> linarith
    have hdot_anti : dot3 (v i) (v (i + 3)) = -(‖v i‖ * ‖v (i + 3)‖) := by
      have := dist_sq_eq_dot3 (v i) (v (i + 3))
      rw [hanti] at this
      linarith
    have hlin0 : ‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3) = 0 := by
      have hsq : ‖‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)‖ ^ 2 = 0 := by
        rw [← dot3_self]
        have hexp : dot3 (‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)) (‖v (i + 3)‖ • v i + ‖v i‖ • v (i +
          3)) =
            ‖v (i + 3)‖ ^ 2 * dot3 (v i) (v i) + 2 * ‖v i‖ * ‖v (i + 3)‖ * dot3 (v i) (v (i + 3)) +
            ‖v i‖ ^ 2 * dot3 (v (i + 3)) (v (i + 3)) := by unfold dot3; simp; ring
        rw [hexp, dot3_self, dot3_self, hdot_anti]; ring
      exact norm_eq_zero.mp (by nlinarith only [hsq, norm_nonneg (‖v (i + 3)‖ • v i + ‖v i‖ • v (i +
        3))])
    have hv3_eq : v (i + 3) = -(‖v (i + 3)‖ / ‖v i‖) • v i := by
      have hni : ‖v i‖ ≠ 0 := by linarith [(hv.1 i).1]
      ext k; have hk := congrArg (fun x : V3 => x.ofLp k) hlin0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢; field_simp
        [hni]; linarith
    have hpos_r : 0 < ‖v (i + 3)‖ / ‖v i‖ := div_pos (by linarith [(hv.1 (i + 3)).1]) (by linarith
      [(hv.1 i).1])
    have hdet_012 : det3 (v i) (v (i + 1)) (v (i + 2)) = 0 := by
      have h0 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 2 (by decide))
      have h1 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 1 2 (by decide))
      rw [f6_11, f6_12, hv3_eq, det3_smul_right, det3_cyclic, det3_cyclic] at h1
      nlinarith only [h0, h1, hpos_r]
    have hdet_045 : det3 (v i) (v (i + 4)) (v (i + 5)) = 0 := by
      have h0 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 4 5 (by decide))
      have h1 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 1 2 (by decide))
      rw [f6_31, f6_32, hv3_eq, det3_smul_left] at h1
      nlinarith only [h0, h1, hpos_r]
    have ha1 := poly6_flat_of_det0 hd hv hshort (i + 1) (by
      rw [f6_11, f6_15, det3_cyclic, det3_cyclic]
      exact hdet_012)
    have ha2 := poly6_flat_of_det0 hd hv hshort (i + 2) (by rw [f6_21, f6_25, hv3_eq, det3_smul_mid,
      det3_cyclic, hdet_012, mul_zero])
    have ha4 := poly6_flat_of_det0 hd hv hshort (i + 4) (by rw [f6_41, f6_45, hv3_eq,
      det3_smul_right, det3_cyclic, det3_cyclic, hdet_045, mul_zero])
    have ha5 := poly6_flat_of_det0 hd hv hshort (i + 5) (by
      rw [f6_51, f6_55, det3_cyclic]
      exact hdet_045)
    have hsol_lt := sol0V_bounds6.2
    have hp0 := poly6_pole_bound hd hv hshort i
    have hp3 := poly6_pole_bound hd hv hshort (i + 3); rw [f6_31, f6_35] at hp3
    have hsum : (∑ m : Fin 6, rhoV ‖v m‖ * poly6Angle v m) = rhoV ‖v i‖ * poly6Angle v i + rhoV ‖v
      (i + 1)‖ * poly6Angle v (i + 1) +
        rhoV ‖v (i + 2)‖ * poly6Angle v (i + 2) + rhoV ‖v (i + 3)‖ * poly6Angle v (i + 3) +
        rhoV ‖v (i + 4)‖ * poly6Angle v (i + 4) + rhoV ‖v (i + 5)‖ * poly6Angle v (i + 5) := by
      rw [← Equiv.sum_comp (Equiv.addLeft i), Fin.sum_univ_six]; simp only [Equiv.coe_addLeft,
        add_zero]
    unfold tau6 at htau; rw [hsum, ha1, ha2, ha4, ha5] at htau; linarith
  · exact h12.2.2.1
  · exact h12.2.2.2

/-! ## 4. Continuity, Compactness, and Lexicographic Minimizer on `Poly6` -/

lemma continuousAt_dihTri_eval6 {v : Fin 6 → V3} {a b c : Fin 6}
    (hab : 0 < ‖cross3 (v a) (v b)‖) (hac : 0 < ‖cross3 (v a) (v c)‖) :
    ContinuousAt (fun w : Fin 6 → V3 => dihTri (w a) (w b) (w c)) v := by
  have hc_ab : Continuous (fun w : Fin 6 → V3 => cross3 (w a) (w b)) :=
    continuous_cross3.comp ((continuous_apply (A := fun _ : Fin 6 => V3) a).prodMk (continuous_apply
      (A := fun _ : Fin 6 => V3) b))
  have hc_ac : Continuous (fun w : Fin 6 → V3 => cross3 (w a) (w c)) :=
    continuous_cross3.comp ((continuous_apply (A := fun _ : Fin 6 => V3) a).prodMk (continuous_apply
      (A := fun _ : Fin 6 => V3) c))
  have hdot : Continuous (fun w : Fin 6 → V3 => dot3 (cross3 (w a) (w b)) (cross3 (w a) (w c))) :=
    by
    unfold dot3; have hp : ∀ k : Fin 3, Continuous (fun x : V3 => x.ofLp k) := fun k =>
      (EuclideanSpace.proj k).continuous; fun_prop
  refine (Real.continuous_arccos.continuousAt.comp
      (hdot.continuousAt.div (hc_ab.norm.continuousAt.mul hc_ac.norm.continuousAt) (mul_pos hab
        hac).ne')).congr ?_
  filter_upwards [hc_ab.norm.continuousAt.eventually (lt_mem_nhds hab),
    hc_ac.norm.continuousAt.eventually (lt_mem_nhds hac)] with w hwb hwc
  exact (dihTri_eq_arccos hwb hwc).symm

lemma continuousAt_poly6Angle {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
  (i : Fin 6) :
    ContinuousAt (fun w => poly6Angle w i) v := by
  unfold poly6Angle; obtain ⟨h1, h2, h4, h5⟩ := poly6_cross3_step12 hd hv i
  exact ((continuousAt_dihTri_eval6 h1 h2).add (continuousAt_dihTri_eval6 h2 h4)).add
    (continuousAt_dihTri_eval6 h4 h5)

theorem continuousOn_tau6 {d_min : ℝ} (hd : 2 ≤ d_min) : ContinuousOn tau6 (Poly6 d_min) := fun v hv
  => by
  apply ContinuousAt.continuousWithinAt; unfold tau6
  have ht : ∀ i : Fin 6, ContinuousAt (fun w : Fin 6 → V3 => rhoV ‖w i‖ * poly6Angle w i) v := fun i
    =>
    (show Continuous (fun w : Fin 6 → V3 => rhoV ‖w i‖) by unfold rhoV; fun_prop).continuousAt.mul
      (continuousAt_poly6Angle hd hv i)
  simp only [Fin.sum_univ_six]
  exact ((((((ht 0).add (ht 1)).add (ht 2)).add (ht 3)).add (ht 4)).add (ht 5)).sub
    continuousAt_const

theorem isCompact_Poly6 {d_min : ℝ} (hd : 2 ≤ d_min) : IsCompact (Poly6 d_min) := by
  set S0 : Set (Fin 6 → V3) := { v | (∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) ∧
    (∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52) ∧
    (∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 2))) ∧ (∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 3))) ∧
    (∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v a) (v b) (v c)) }
  have hS0_closed : IsClosed S0 := by
    dsimp only [S0]; simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i).norm).inter
      (isClosed_le (continuous_apply i).norm continuous_const)).inter
      ((isClosed_iInter fun i => (isClosed_le continuous_const ((continuous_apply i).dist
        (continuous_apply (i + 1)))).inter
          (isClosed_le ((continuous_apply i).dist (continuous_apply (i + 1)))
            continuous_const)).inter
        ((isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).dist
          (continuous_apply (i + 2)))).inter
          ((isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).dist
            (continuous_apply (i + 3)))).inter
            (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
              isClosed_iInter fun _ =>
              isClosed_le continuous_const (continuous_det3.comp ((continuous_apply (A := fun _ :
                Fin 6 => V3) a).prodMk
                ((continuous_apply (A := fun _ : Fin 6 => V3) b).prodMk (continuous_apply (A := fun
                  _ : Fin 6 => V3) c))))))))
  have hclosed : IsClosed (Poly6 d_min) := by
    rw [← closure_subset_iff_isClosed]; intro v hv_cl
    have hvS0 : v ∈ S0 := hS0_closed.closure_subset (closure_mono (show Poly6 d_min ⊆ S0 from fun w
      hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩) hv_cl)
    dsimp only [S0] at hvS0; refine ⟨hvS0.1, hvS0.2.1, hvS0.2.2.1, hvS0.2.2.2.1, hvS0.2.2.2.2, fun i
      => ?_⟩
    obtain ⟨h1, h2, h4, h5⟩ := cross3_pos_step12_6 hd hvS0.1 hvS0.2.1 hvS0.2.2.1 i
    have hcont : ContinuousAt (fun w => poly6Angle w i) v := by
      unfold poly6Angle
      exact ((continuousAt_dihTri_eval6 h1 h2).add (continuousAt_dihTri_eval6 h2 h4)).add
        (continuousAt_dihTri_eval6 h4 h5)
    by_contra hgt; obtain ⟨w, hw_gt, hw_mem⟩ := mem_closure_iff_nhds.mp hv_cl _ (hcont.eventually
      (lt_mem_nhds (lt_of_not_ge hgt)))
    change Real.pi < poly6Angle w i at hw_gt; linarith [hw_mem.2.2.2.2.2 i]
  exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : V3) 2.52).of_isClosed_subset hclosed
    fun v hv i _ => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hv.1 i).2

theorem exists_lexMin_Poly6 {d_min : ℝ} (hd : 2 ≤ d_min) (hne : (Poly6 d_min).Nonempty) :
    ∃ v : Fin 6 → V3, v ∈ Poly6 d_min ∧ (∀ w ∈ Poly6 d_min, tau6 v ≤ tau6 w) ∧
      (∀ w ∈ Poly6 d_min, tau6 w = tau6 v → bbIndex6 v ≤ bbIndex6 w) := by
  obtain ⟨v0, hv0_mem, hv0_min⟩ := (isCompact_Poly6 hd).exists_isMinOn hne (continuousOn_tau6 hd)
  have hex_nat : ∃ n : ℕ, ∃ v ∈ Poly6 d_min, tau6 v = tau6 v0 ∧ bbIndex6 v = n := ⟨bbIndex6 v0, v0,
    hv0_mem, rfl, rfl⟩
  classical
  obtain ⟨v, hv_mem, hv_tau, hv_idx⟩ := Nat.find_spec hex_nat
  exact ⟨v, hv_mem, fun w hw => hv_tau ▸ hv0_min hw, fun w hw hweq => hv_idx ▸ Nat.find_min' hex_nat
    ⟨w, hw, hweq.trans hv_tau, rfl⟩⟩

end Kepler.Text.Local.PentHexDirect
