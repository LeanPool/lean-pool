/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.GeomTri
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Poly5Base

Kepler.Text.Local.PentHexDirect.Poly5Base

  Angle-sum non-crossing (`angle_sum3_le_pi_of_lt_two_pi`), compact feasible manifold
  `Poly5G e0_hi d_min ⊆ (Fin 5 → V3)`, pairwise non-collinearity, exact ear-slicing,
  compactness + lexicographic minimizer, and `revPoly5` reflection automorphism.

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/

@[expose] public section

open Kepler.Geom Kepler.Text

namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. Exact Sector `cos`/`sin` and Angle-Sum Non-Crossing -/

lemma cos_sin_dihTri {a b c : V3} (_ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖)
  (hdet : 0 ≤ det3 a b c) :
    Real.cos (dihTri a b c) = dot3 (cross3 a b) (cross3 a c) / (‖cross3 a b‖ * ‖cross3 a c‖) ∧
    Real.sin (dihTri a b c) = (‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖) := by
  have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2)
    (dist a b ^ 2)
  rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ←
    four_norm_cross3_sq_eq_upsX] at hid
  have hpos := mul_pos hab hac
  have hcos : Real.cos (dihTri a b c) = dot3 (cross3 a b) (cross3 a c) / (‖cross3 a b‖ * ‖cross3 a
    c‖) := by
    rw [dihTri_eq_arccos hab hac, Real.cos_arccos (by rw [le_div_iff₀ hpos]; nlinarith) (by rw
      [div_le_iff₀ hpos]; nlinarith)]
  have hnn : 0 ≤ Real.sin (dihTri a b c) := by rw [dihTri_eq_arccos hab hac]; exact
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hss : Real.sin (dihTri a b c) ^ 2 = ((‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖)) ^ 2
    := by
    rw [Real.sin_sq, hcos, div_pow, div_pow]; field_simp [hab.ne', hac.ne']; linarith
  exact ⟨hcos, by nlinarith [show 0 ≤ (‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖) by
    positivity]⟩

lemma sin_add_cross_id (a b c d : V3) :
    ‖cross3 a c‖ ^ 2 * det3 a b d = det3 a b c * dot3 (cross3 a c) (cross3 a d) + dot3 (cross3 a b)
      (cross3 a c) * det3 a c d := by
  rw [norm_sq_v3 (cross3 a c)]; unfold det3 dot3; simp [cross3]; ring

lemma cos_add_cross_id (a b c d : V3) :
    ‖cross3 a c‖ ^ 2 * dot3 (cross3 a b) (cross3 a d) = dot3 (cross3 a b) (cross3 a c) * dot3
      (cross3 a c) (cross3 a d) - ‖a‖ ^ 2 * det3 a b c * det3 a c d := by
  rw [norm_sq_v3 (cross3 a c), norm_sq_v3 a]; unfold det3 dot3; simp [cross3]; ring

lemma cos_sin_dihTri_add2 {a b c d : V3}
    (ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖) (had : 0 < ‖cross3 a d‖) (h1 :
      0 ≤ det3 a b c) (h2 : 0 ≤ det3 a c d) :
    Real.cos (dihTri a b c + dihTri a c d) = dot3 (cross3 a b) (cross3 a d) / (‖cross3 a b‖ *
      ‖cross3 a d‖) ∧
    Real.sin (dihTri a b c + dihTri a c d) = (‖a‖ * det3 a b d) / (‖cross3 a b‖ * ‖cross3 a d‖) :=
      by
  obtain ⟨hc1, hs1⟩ := cos_sin_dihTri ha hab hac h1; obtain ⟨hc2, hs2⟩ := cos_sin_dihTri ha hac had
    h2
  constructor <;> [rw [Real.cos_add, hc1, hc2, hs1, hs2]; rw [Real.sin_add, hc1, hc2, hs1, hs2]] <;>
    field_simp [hab.ne', hac.ne', had.ne']
  · linarith [cos_add_cross_id a b c d]
  · linear_combination (sin_add_cross_id a b c d).symm

lemma sin_dihTri_add3 {a b c d e : V3}
    (ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖) (had : 0 < ‖cross3 a d‖) (hae :
      0 < ‖cross3 a e‖)
    (h1 : 0 ≤ det3 a b c) (h2 : 0 ≤ det3 a c d) (h3 : 0 ≤ det3 a d e) :
    Real.sin (dihTri a b c + dihTri a c d + dihTri a d e) = (‖a‖ * det3 a b e) / (‖cross3 a b‖ *
      ‖cross3 a e‖) := by
  obtain ⟨hc12, hs12⟩ := cos_sin_dihTri_add2 ha hab hac had h1 h2; obtain ⟨hc3, hs3⟩ :=
    cos_sin_dihTri ha had hae h3
  rw [Real.sin_add, hs12, hc12, hc3, hs3]; field_simp [hab.ne', had.ne', hae.ne'];
    linear_combination (sin_add_cross_id a b d e).symm

/-- **Angle-Sum Non-Crossing Lemma**:
If `0 ≤ det3` on the 3 consecutive sectors AND `0 ≤ det3 a b e`, and the 3-step sum
is strictly `< 2 * π`, then it is AUTOMATICALLY `≤ π`! -/
theorem angle_sum3_le_pi_of_lt_two_pi {a b c d e : V3}
    (ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖) (had : 0 < ‖cross3 a d‖) (hae :
      0 < ‖cross3 a e‖)
    (h1 : 0 ≤ det3 a b c) (h2 : 0 ≤ det3 a c d) (h3 : 0 ≤ det3 a d e) (hbe : 0 ≤ det3 a b e)
    (hlt : dihTri a b c + dihTri a c d + dihTri a d e < 2 * Real.pi) :
    dihTri a b c + dihTri a c d + dihTri a d e ≤ Real.pi := by
  by_contra hgt; set θ := dihTri a b c + dihTri a c d + dihTri a d e
  have hpos : 0 < Real.sin (θ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_not_ge
    hgt]) (by linarith)
  have hshift := Real.sin_add_pi (θ - Real.pi); rw [sub_add_cancel] at hshift
  have hnn : 0 ≤ Real.sin θ := by dsimp only [θ]; rw [sin_dihTri_add3 ha hab hac had hae h1 h2 h3];
    positivity
  linarith

/-! ## 2. Compact Feasible Manifold `Poly5 d_min ⊆ (Fin 5 → V3)` -/

/-- Strict cyclic ordering of 3 indices on `Fin 5`: `(b - a).val ∈ {1,2,3}`, `(b - a).val < (c -
a).val`. -/
def IsCyclic5 (a b c : Fin 5) : Prop :=
  0 < (b - a).val ∧ (b - a).val < (c - a).val

/-- Three-sector fan angle sum at vertex `i` of a 5-gon. -/
noncomputable def poly5Angle (v : Fin 5 → V3) (i : Fin 5) : ℝ :=
  dihTri (v i) (v (i + 1)) (v (i + 2)) +
  dihTri (v i) (v (i + 2)) (v (i + 3)) +
  dihTri (v i) (v (i + 3)) (v (i + 4))

/-- Per-edge upper bound on `Fin 5`: edge `0` has upper bound `e0_hi`, edges `1..4` have `2.52`. -/
def edgeHi5 (e0_hi : ℝ) (i : Fin 5) : ℝ :=
  if i = 0 then e0_hi else 2.52

lemma edgeHi5_252 (i : Fin 5) : edgeHi5 2.52 i = 2.52 := by unfold edgeHi5; simp
lemma edgeHi5_le {e0_hi : ℝ} (he : e0_hi ≤ 3.01) (i : Fin 5) : edgeHi5 e0_hi i ≤ 3.01 := by unfold
  edgeHi5; split_ifs <;> linarith
lemma edgeHi5_ge {e0_hi : ℝ} (he : 2.52 ≤ e0_hi) (i : Fin 5) : 2.52 ≤ edgeHi5 e0_hi i := by unfold
  edgeHi5; split_ifs <;> linarith

/-- Compact feasible manifold of convex 5-gons in `ballAnnulus`. -/
def Poly5G (e0_hi d_min : ℝ) : Set (Fin 5 → V3) :=
  { v | (∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) ∧
        (∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ edgeHi5 e0_hi i) ∧
        (∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2))) ∧
        (∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v a) (v b) (v c)) ∧
        (∀ i : Fin 5, poly5Angle v i ≤ Real.pi) }

/-- Standard 5-gon feasible manifold (`e0_hi = 2.52`). -/
abbrev Poly5 (d_min : ℝ) : Set (Fin 5 → V3) := Poly5G 2.52 d_min

/-- Prolonged 5-gon feasible manifold (`e0_hi = 3.01, d_min = 2.52`). -/
abbrev Poly5Pro : Set (Fin 5 → V3) := Poly5G 3.01 2.52

/-- Linear weight `rhoV y = 1 + const1 * (y - 2) / 0.52`. -/
noncomputable def rhoV (y : ℝ) : ℝ :=
  1 + const1 * (y - 2) / (2.52 - 2)

/-- `sol0V = solY 2 2 2 2 2 2`. -/
noncomputable def sol0V : ℝ := solY 2 2 2 2 2 2

/-- Objective functional `tau5 v = ∑ i, rhoV ‖v i‖ * poly5Angle v i - 3 * (π + sol0V)`. -/
noncomputable def tau5 (v : Fin 5 → V3) : ℝ :=
  (∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i) - 3 * (Real.pi + sol0V)

/-- Number of active `= 2` perimeter edges (direct `Fin 5` version of `BBindex`). -/
noncomputable def bbIndex5 (v : Fin 5 → V3) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin 5 => dist (v i) (v (i + 1)) = 2)).card

/-! ## 3. Pairwise Non-Collinearity and Exact Triangulation on `Poly5G` -/

lemma fin5_ne_cases (i j : Fin 5) (hij : i ≠ j) :
    j = i + 1 ∨ j = i + 2 ∨ i = j + 2 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Law of cosines in `V3`: `dist a b ^ 2 = ‖a‖^2 + ‖b‖^2 - 2 * dot3 a b`. -/
lemma dist_sq_eq_dot3 (a b : V3) : dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * dot3 a b := by
  rw [dist_eq_norm, ← dot3_self, ← dot3_self, ← dot3_self,
      dot3_sub_left, dot3_sub_right, dot3_sub_right, dot3_comm b a]; ring

/-- Pure vector-algebra non-collinearity for a 2-step chain with one edge `≤ 3.01`
and one edge `≤ 2.52` (and chord `≥ 2`). Zero trig! -/
lemma cross3_pos_of_two_step_301 {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (_ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (_hb2 : ‖b‖ ≤ 2.52) (hc1 : 2 ≤ ‖c‖) (_hc2 :
      ‖c‖ ≤ 2.52)
    (hab : dist a b ≤ 3.01) (hbc : dist b c ≤ 2.52) (hac : 2 ≤ dist a c) : 0 < ‖cross3 a c‖ := by
  by_contra hle; have h0 : ‖cross3 a c‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
  have hups0 : (‖a‖ + ‖c‖ + dist a c) * (‖a‖ + ‖c‖ - dist a c) * (‖a‖ - ‖c‖ + dist a c) * (-‖a‖ +
    ‖c‖ + dist a c) = 0 := by
    have h4 := four_norm_cross3_sq_eq_upsX a c; rw [h0] at h4
    have hfac : upsX (‖a‖ ^ 2) (‖c‖ ^ 2) (dist a c ^ 2) =
        (‖a‖ + ‖c‖ + dist a c) * (‖a‖ + ‖c‖ - dist a c) * (‖a‖ - ‖c‖ + dist a c) * (-‖a‖ + ‖c‖ +
          dist a c) := by unfold upsX; ring
    linarith
  have hanti : dist a c = ‖a‖ + ‖c‖ := by simp only [mul_eq_zero] at hups0; rcases hups0 with
    ((h|h)|h)|h <;> linarith
  have hdot_ac : dot3 a c = -(‖a‖ * ‖c‖) := by have := dist_sq_eq_dot3 a c; rw [hanti] at this;
    linarith
  have hlin_zero : ‖c‖ • a + ‖a‖ • c = 0 := by
    have hsq : dot3 (‖c‖ • a + ‖a‖ • c) (‖c‖ • a + ‖a‖ • c) = 0 := by
      rw [dot3_add_left, dot3_add_right, dot3_add_right]
      simp only [dot3_smul_left, dot3_smul_right, dot3_self, dot3_comm c a, hdot_ac, norm_smul,
        Real.norm_of_nonneg (norm_nonneg _)]; ring
    exact norm_eq_zero.mp (by rw [← sq_eq_zero_iff, ← dot3_self]; exact hsq)
  have hdot_b : ‖c‖ * dot3 a b + ‖a‖ * dot3 c b = 0 := by
    have h0b : dot3 (‖c‖ • a + ‖a‖ • c) b = 0 := by rw [hlin_zero]; unfold dot3; simp
    rwa [dot3_add_left, dot3_smul_left, dot3_smul_left] at h0b
  have hd_ab : ‖a‖ ^ 2 + ‖b‖ ^ 2 - 9.0601 ≤ 2 * dot3 a b := by nlinarith [dist_sq_eq_dot3 a b,
    dist_nonneg (x := a) (y := b)]
  have hd_cb : ‖c‖ ^ 2 + ‖b‖ ^ 2 - 6.3504 ≤ 2 * dot3 c b := by
    have := dist_sq_eq_dot3 c b; rw [dist_comm] at this; nlinarith [dist_nonneg (x := b) (y := c)]
  have hcomb : ‖c‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 9.0601) + ‖a‖ * (‖c‖ ^ 2 + ‖b‖ ^ 2 - 6.3504) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left hd_ab (norm_nonneg c), mul_le_mul_of_nonneg_left hd_cb
      (norm_nonneg a)]
  have hpos : 0 < ‖c‖ * (‖a‖ ^ 2 + 4 - 9.0601) + ‖a‖ * (‖c‖ ^ 2 + 4 - 6.3504) := by
    nlinarith only [ha1, hc1, mul_nonneg (show 0 ≤ ‖a‖ - 2 by linarith) (show 0 ≤ ‖c‖ - 2 by
      linarith)]
  nlinarith only [hcomb, hpos, show 4 ≤ ‖b‖ ^ 2 by nlinarith only [hb1], ha1, hc1]

private lemma cross3_pos_of_edge_301 {a b : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52) (hab1 : 2 ≤ dist a b)
      (hab2 : dist a b ≤ 3.01) :
    0 < ‖cross3 a b‖ := by
  have hups := upsX_pos_of_edge_301 ha1 ha2 hb1 hb2 hab1 hab2; have h4 :=
    four_norm_cross3_sq_eq_upsX a b
  have hsq : 0 < ‖cross3 a b‖ ^ 2 := by have : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm; simp
    only [this] at hups; linarith
  nlinarith [norm_nonneg (cross3 a b)]

lemma cross3_pos_of_bounds_G {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) {v : Fin 5 →
  V3}
    (hnorm : ∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) (hedge : ∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1))
      ∧ dist (v i) (v (i + 1)) ≤ edgeHi5 e0_hi i)
    (hdiag : ∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2))) {i j : Fin 5} (hij : i ≠ j) : 0 < ‖cross3
      (v i) (v j)‖ := by
  have hedge301 : ∀ k : Fin 5, dist (v k) (v (k + 1)) ≤ 3.01 := fun k => le_trans (hedge k).2
    (edgeHi5_le he_hi k)
  have htwo : ∀ k : Fin 5, 0 < ‖cross3 (v k) (v (k + 2))‖ := fun k => by
    have hk12 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
    by_cases hk0 : k = 0
    · have h1ne : k + 1 ≠ 0 := by subst hk0; decide
      exact cross3_pos_of_two_step_301 (hnorm k).1 (hnorm k).2 (hnorm (k + 1)).1 (hnorm (k + 1)).2
        (hnorm (k + 2)).1 (hnorm (k + 2)).2
        (hedge301 k) (by rw [← hk12]; have := (hedge (k + 1)).2; unfold edgeHi5 at this; simpa
          [h1ne] using this) (le_trans hd (hdiag k))
    · have hrev := cross3_pos_of_two_step_301 (hnorm (k + 2)).1 (hnorm (k + 2)).2 (hnorm (k + 1)).1
      (hnorm (k + 1)).2 (hnorm k).1 (hnorm k).2
        (by rw [dist_comm, ← hk12]; exact hedge301 (k + 1)) (by rw [dist_comm]; have := (hedge k).2;
          unfold edgeHi5 at this; simpa [hk0] using this)
        (by rw [dist_comm]; exact le_trans hd (hdiag k))
      rwa [cross3_anticomm, norm_neg] at hrev
  rcases fin5_ne_cases i j hij with rfl | rfl | h | h
  · exact cross3_pos_of_edge_301 (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2 (hedge
    i).1 (hedge301 i)
  · exact htwo i
  · rw [h, cross3_anticomm, norm_neg]; exact htwo j
  · rw [h, cross3_anticomm, norm_neg]; exact cross3_pos_of_edge_301 (hnorm j).1 (hnorm j).2 (hnorm
    (j + 1)).1 (hnorm (j + 1)).2 (hedge j).1 (hedge301 j)

lemma cross3_pos_of_bounds {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3}
    (hnorm : ∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) (hedge : ∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1))
      ∧ dist (v i) (v (i + 1)) ≤ 2.52)
    (hdiag : ∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2))) {i j : Fin 5} (hij : i ≠ j) : 0 < ‖cross3
      (v i) (v j)‖ :=
  cross3_pos_of_bounds_G (e0_hi := 2.52) (by norm_num) hd hnorm (fun i => by rw [edgeHi5_252]; exact
    hedge i) hdiag hij

theorem poly5G_cross3_pos {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) {i j : Fin 5} (hij : i ≠ j) : 0 < ‖cross3 (v i)
      (v j)‖ :=
  cross3_pos_of_bounds_G he hd hv.1 hv.2.1 hv.2.2.1 hij

theorem poly5_cross3_pos {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min)
    {i j : Fin 5} (hij : i ≠ j) : 0 < ‖cross3 (v i) (v j)‖ :=
  poly5G_cross3_pos (by norm_num) hd hv hij

lemma isCyclic5_shift (i a b : Fin 5) (h : 0 < a.val ∧ a.val < b.val) : IsCyclic5 i (i + a) (i + b)
  := by
  unfold IsCyclic5; simpa [add_sub_cancel_left] using h

lemma fin5_ne_add (i : Fin 5) {k : Fin 5} (hk : k ≠ 0) : i ≠ i + k := fun h => hk (by simpa using
  (congrArg (fun x => x - i) h).symm)

theorem poly5Angle_eq_dihTri_adj_G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (i : Fin 5) :
    poly5Angle v i = dihTri (v i) (v (i + 1)) (v (i + 4)) := by
  have ha : 0 < ‖v i‖ := by linarith [(hv.1 i).1]
  have hc := fun {k : Fin 5} (hk : k ≠ 0) => poly5G_cross3_pos he hd hv (fin5_ne_add i hk)
  have hle := hv.2.2.2.2 i
  have h34_nn : 0 ≤ dihTri (v i) (v (i + 3)) (v (i + 4)) := by rw [dihTri_eq_arccos (hc (by decide))
    (hc (by decide))]; exact Real.arccos_nonneg _
  have h123 := dihTri_add_of_det3_nonneg ha (hc (by decide)) (hc (by decide)) (hc (by decide))
    (hv.2.2.2.1 _ _ _ (isCyclic5_shift i 1 2 (by decide))) (hv.2.2.2.1 _ _ _ (isCyclic5_shift i 2 3
      (by decide))) (by unfold poly5Angle at hle; linarith)
  have h134 := dihTri_add_of_det3_nonneg ha (hc (by decide)) (hc (by decide)) (hc (by decide))
    (hv.2.2.2.1 _ _ _ (isCyclic5_shift i 1 3 (by decide))) (hv.2.2.2.1 _ _ _ (isCyclic5_shift i 3 4
      (by decide))) (by unfold poly5Angle at hle; linarith)
  unfold poly5Angle; linarith

theorem poly5Angle_eq_dihTri_adj {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (i : Fin 5) : poly5Angle v i = dihTri (v i) (v (i + 1)) (v (i + 4)) :=
  poly5Angle_eq_dihTri_adj_G (by norm_num) hd hv i

theorem tauTri_eq_rho_sum (a b c : V3) :
    tauTri a b c = rhoV ‖a‖ * dihTri a b c + rhoV ‖b‖ * dihTri b c a + rhoV ‖c‖ * dihTri c a b -
      (Real.pi + sol0V) := by
  unfold tauTri taum solY lnazim ly rhoV sol0V dihTri const1
  have h1 : ∀ y : ℝ, 1 + solY 2 2 2 2 2 2 / Real.pi * (y - 2) / (2.52 - 2) =
      (1 + solY 2 2 2 2 2 2 / Real.pi) - (solY 2 2 2 2 2 2 / Real.pi) * (1 + (y - 2) * (0 - 1) /
        (2.52 - 2)) := fun y => by
    field_simp [show (2.52 : ℝ) - 2 ≠ 0 by norm_num]; ring
  rw [h1 ‖a‖, h1 ‖b‖, h1 ‖c‖, dist_comm b a, dist_comm c a, dist_comm c b]; field_simp
    [Real.pi_ne_zero]; ring

private lemma poly5G_angle_split2 {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (m : Fin 5) :
    poly5Angle v m = dihTri (v m) (v (m + 1)) (v (m + 3)) + dihTri (v m) (v (m + 3)) (v (m + 4)) :=
      by
  have hc := fun {k : Fin 5} (hk : k ≠ 0) => poly5G_cross3_pos he hd hv (fin5_ne_add m hk)
  have h34_nn : 0 ≤ dihTri (v m) (v (m + 3)) (v (m + 4)) := by rw [dihTri_eq_arccos (hc (by decide))
    (hc (by decide))]; exact Real.arccos_nonneg _
  have hadd := dihTri_add_of_det3_nonneg (by linarith [(hv.1 m).1]) (hc (by decide)) (hc (by
    decide)) (hc (by decide))
    (hv.2.2.2.1 _ _ _ (isCyclic5_shift m 1 2 (by decide))) (hv.2.2.2.1 _ _ _ (isCyclic5_shift m 2 3
      (by decide)))
    (by have := hv.2.2.2.2 m; unfold poly5Angle at this; linarith)
  unfold poly5Angle; rw [← hadd]

/-- **Exact Ear-Slicing Identity on `Poly5G`**! -/
theorem tau5_eq_ear_add_rest_G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) {v : Fin 5 →
  V3} (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5) :
    tau5 v = tauTri (v k) (v (k + 1)) (v (k + 4)) +
      (rhoV ‖v (k + 1)‖ * dihTri (v (k + 1)) (v (k + 2)) (v (k + 4)) + rhoV ‖v (k + 2)‖ * dihTri (v
        (k + 2)) (v (k + 3)) (v (k + 1)) +
       rhoV ‖v (k + 3)‖ * dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) + rhoV ‖v (k + 4)‖ * dihTri (v
         (k + 4)) (v (k + 1)) (v (k + 3)) - 2 * (Real.pi + sol0V)) := by
  have hsum : (∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i) = rhoV ‖v k‖ * poly5Angle v k + rhoV ‖v (k
    + 1)‖ * poly5Angle v (k + 1) +
      rhoV ‖v (k + 2)‖ * poly5Angle v (k + 2) + rhoV ‖v (k + 3)‖ * poly5Angle v (k + 3) + rhoV ‖v (k
        + 4)‖ * poly5Angle v (k + 4) := by
    rw [← Equiv.sum_comp (Equiv.addLeft k), Fin.sum_univ_five]; simp only [Equiv.coe_addLeft,
      add_zero]
  have ha0 := poly5Angle_eq_dihTri_adj_G he hd hv k
  have ha2 : poly5Angle v (k + 2) = dihTri (v (k + 2)) (v (k + 3)) (v (k + 1)) := by
    rw [poly5Angle_eq_dihTri_adj_G he hd hv (k + 2), show k + 2 + 1 = k + 3 by fin_cases k <;>
      decide, show k + 2 + 4 = k + 1 by fin_cases k <;> decide]
  have ha3 : poly5Angle v (k + 3) = dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) := by
    rw [poly5Angle_eq_dihTri_adj_G he hd hv (k + 3), show k + 3 + 1 = k + 4 by fin_cases k <;>
      decide, show k + 3 + 4 = k + 2 by fin_cases k <;> decide]
  have ha1 : poly5Angle v (k + 1) = dihTri (v (k + 1)) (v (k + 2)) (v (k + 4)) + dihTri (v (k + 1))
    (v (k + 4)) (v k) := by
    have h := poly5G_angle_split2 he hd hv (k + 1)
    rwa [show k + 1 + 1 = k + 2 by fin_cases k <;> decide, show k + 1 + 3 = k + 4 by fin_cases k <;>
      decide, show k + 1 + 4 = k by fin_cases k <;> decide] at h
  have ha4 : poly5Angle v (k + 4) = dihTri (v (k + 4)) (v k) (v (k + 1)) + dihTri (v (k + 4)) (v (k
    + 1)) (v (k + 3)) := by
    have hc := fun {j : Fin 5} (hj : j ≠ 0) => poly5G_cross3_pos he hd hv (fin5_ne_add (k + 4) hj)
    have h12_nn : 0 ≤ dihTri (v (k + 4)) (v (k + 4 + 1)) (v (k + 4 + 2)) := by rw [dihTri_eq_arccos
      (hc (by decide)) (hc (by decide))]; exact Real.arccos_nonneg _
    have hadd := dihTri_add_of_det3_nonneg (by linarith [(hv.1 (k + 4)).1]) (hc (by decide)) (hc (by
      decide)) (hc (by decide))
      (hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 2 3 (by decide))) (hv.2.2.2.1 _ _ _
        (isCyclic5_shift (k + 4) 3 4 (by decide)))
      (by have := hv.2.2.2.2 (k + 4); unfold poly5Angle at this; linarith)
    unfold poly5Angle; rw [add_assoc, ← hadd, show k + 4 + 1 = k by fin_cases k <;> decide, show k +
      4 + 2 = k + 1 by fin_cases k <;> decide, show k + 4 + 4 = k + 3 by fin_cases k <;> decide]
  unfold tau5; rw [hsum, ha0, ha1, ha2, ha3, ha4, tauTri_eq_rho_sum]; ring

theorem tau5_eq_ear_add_rest {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min) (k
  : Fin 5) :
    tau5 v = tauTri (v k) (v (k + 1)) (v (k + 4)) +
      (rhoV ‖v (k + 1)‖ * dihTri (v (k + 1)) (v (k + 2)) (v (k + 4)) + rhoV ‖v (k + 2)‖ * dihTri (v
        (k + 2)) (v (k + 3)) (v (k + 1)) +
       rhoV ‖v (k + 3)‖ * dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) + rhoV ‖v (k + 4)‖ * dihTri (v
         (k + 4)) (v (k + 1)) (v (k + 3)) - 2 * (Real.pi + sol0V)) :=
  tau5_eq_ear_add_rest_G (by norm_num) hd hv k

/-! ## 4. Continuity, Compactness, Lexicographic Minimizer, and Reflection Automorphism -/

lemma continuousAt_dihTri_eval {v : Fin 5 → V3} {a b c : Fin 5}
    (hab : 0 < ‖cross3 (v a) (v b)‖) (hac : 0 < ‖cross3 (v a) (v c)‖) :
    ContinuousAt (fun w : Fin 5 → V3 => dihTri (w a) (w b) (w c)) v := by
  have hc_ab : Continuous (fun w : Fin 5 → V3 => cross3 (w a) (w b)) :=
    continuous_cross3.comp ((continuous_apply (A := fun _ : Fin 5 => V3) a).prodMk (continuous_apply
      (A := fun _ : Fin 5 => V3) b))
  have hc_ac : Continuous (fun w : Fin 5 → V3 => cross3 (w a) (w c)) :=
    continuous_cross3.comp ((continuous_apply (A := fun _ : Fin 5 => V3) a).prodMk (continuous_apply
      (A := fun _ : Fin 5 => V3) c))
  have hdot : Continuous (fun w : Fin 5 → V3 => dot3 (cross3 (w a) (w b)) (cross3 (w a) (w c))) :=
    by
    unfold dot3; have hp : ∀ k : Fin 3, Continuous (fun x : V3 => x.ofLp k) := fun k =>
      (EuclideanSpace.proj k).continuous; fun_prop
  refine (Real.continuous_arccos.continuousAt.comp
      (hdot.continuousAt.div (hc_ab.norm.continuousAt.mul hc_ac.norm.continuousAt) (mul_pos hab
        hac).ne')).congr ?_
  filter_upwards [hc_ab.norm.continuousAt.eventually (lt_mem_nhds hab),
    hc_ac.norm.continuousAt.eventually (lt_mem_nhds hac)] with w hwb hwc
  exact (dihTri_eq_arccos hwb hwc).symm

lemma continuousAt_poly5Angle_G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) {v : Fin 5 →
  V3} (hv : v ∈ Poly5G e0_hi d_min) (i : Fin 5) :
    ContinuousAt (fun w => poly5Angle w i) v := by
  unfold poly5Angle; have h := fun {k : Fin 5} (hk : k ≠ 0) => poly5G_cross3_pos he hd hv
    (fin5_ne_add i hk)
  exact ((continuousAt_dihTri_eval (h (by decide)) (h (by decide))).add (continuousAt_dihTri_eval (h
    (by decide)) (h (by decide)))).add
    (continuousAt_dihTri_eval (h (by decide)) (h (by decide)))

lemma continuousAt_poly5Angle {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min)
  (i : Fin 5) :
    ContinuousAt (fun w => poly5Angle w i) v := continuousAt_poly5Angle_G (by norm_num) hd hv i

theorem continuousOn_tau5_G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) : ContinuousOn
  tau5 (Poly5G e0_hi d_min) := fun v hv => by
  apply ContinuousAt.continuousWithinAt; unfold tau5
  have ht : ∀ i : Fin 5, ContinuousAt (fun w : Fin 5 → V3 => rhoV ‖w i‖ * poly5Angle w i) v := fun i
    =>
    (show Continuous (fun w : Fin 5 → V3 => rhoV ‖w i‖) by unfold rhoV; fun_prop).continuousAt.mul
      (continuousAt_poly5Angle_G he hd hv i)
  simp only [Fin.sum_univ_five]
  exact (((((ht 0).add (ht 1)).add (ht 2)).add (ht 3)).add (ht 4)).sub continuousAt_const

theorem continuousOn_tau5 {d_min : ℝ} (hd : 2 ≤ d_min) : ContinuousOn tau5 (Poly5 d_min) :=
  continuousOn_tau5_G (by norm_num) hd

theorem isCompact_Poly5G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) : IsCompact (Poly5G
  e0_hi d_min) := by
  have hBox_comp : IsCompact (Set.univ.pi (fun _ : Fin 5 => Metric.closedBall (0 : V3) 2.52)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : V3) 2.52
  set S0 : Set (Fin 5 → V3) := { v | (∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) ∧
    (∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ edgeHi5 e0_hi i) ∧
    (∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2))) ∧ (∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v
      a) (v b) (v c)) }
  have hS0_closed : IsClosed S0 := by
    dsimp only [S0]; simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i).norm).inter
      (isClosed_le (continuous_apply i).norm continuous_const)).inter
      ((isClosed_iInter fun i => (isClosed_le continuous_const ((continuous_apply i).dist
        (continuous_apply (i + 1)))).inter
          (isClosed_le ((continuous_apply i).dist (continuous_apply (i + 1)))
            continuous_const)).inter
        ((isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).dist
          (continuous_apply (i + 2)))).inter
          (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
            isClosed_iInter fun _ =>
            isClosed_le continuous_const (continuous_det3.comp ((continuous_apply (A := fun _ : Fin
              5 => V3) a).prodMk
              ((continuous_apply (A := fun _ : Fin 5 => V3) b).prodMk (continuous_apply (A := fun _
                : Fin 5 => V3) c)))))))
  have hclosed : IsClosed (Poly5G e0_hi d_min) := by
    rw [← closure_subset_iff_isClosed]; intro v hv_cl
    have hvS0 : v ∈ S0 := hS0_closed.closure_subset (closure_mono (show Poly5G e0_hi d_min ⊆ S0 from
      fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩) hv_cl)
    dsimp only [S0] at hvS0
    refine ⟨hvS0.1, hvS0.2.1, hvS0.2.2.1, hvS0.2.2.2, fun i => ?_⟩
    have hc := fun {a b : Fin 5} (hab : a ≠ b) => cross3_pos_of_bounds_G he hd hvS0.1 hvS0.2.1
      hvS0.2.2.1 hab
    have hcont : ContinuousAt (fun w => poly5Angle w i) v := by
      unfold poly5Angle
      exact ((continuousAt_dihTri_eval (hc (fin5_ne_add i (by decide))) (hc (fin5_ne_add i (by
        decide)))).add
        (continuousAt_dihTri_eval (hc (fin5_ne_add i (by decide))) (hc (fin5_ne_add i (by
          decide))))).add
        (continuousAt_dihTri_eval (hc (fin5_ne_add i (by decide))) (hc (fin5_ne_add i (by decide))))
    by_contra hgt
    obtain ⟨w, hw_gt, hw_mem⟩ := (mem_closure_iff_nhds.mp hv_cl) _ (hcont.eventually (lt_mem_nhds
      (lt_of_not_ge hgt)))
    have hpi : Real.pi < poly5Angle w i := hw_gt; linarith [hw_mem.2.2.2.2 i]
  exact hBox_comp.of_isClosed_subset hclosed fun v hv i _ => by rw [Metric.mem_closedBall,
    dist_zero_right]; exact (hv.1 i).2

theorem isCompact_Poly5 {d_min : ℝ} (hd : 2 ≤ d_min) : IsCompact (Poly5 d_min) := isCompact_Poly5G
  (by norm_num) hd

theorem exists_lexMin_Poly5G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) (hne : (Poly5G
  e0_hi d_min).Nonempty) :
    ∃ v : Fin 5 → V3, v ∈ Poly5G e0_hi d_min ∧ (∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w) ∧
      (∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w) := by
  obtain ⟨v0, hv0_mem, hv0_min⟩ := (isCompact_Poly5G he hd).exists_isMinOn hne (continuousOn_tau5_G
    he hd)
  have hex_nat : ∃ n : ℕ, ∃ v ∈ Poly5G e0_hi d_min, tau5 v = tau5 v0 ∧ bbIndex5 v = n := ⟨bbIndex5
    v0, v0, hv0_mem, rfl, rfl⟩
  classical
  obtain ⟨v, hv_mem, hv_tau, hv_idx⟩ := Nat.find_spec hex_nat
  exact ⟨v, hv_mem, fun w hw => by rw [hv_tau]; exact hv0_min hw, fun w hw hweq => by rw [hv_idx];
    exact Nat.find_min' hex_nat ⟨w, hw, hweq.trans hv_tau, rfl⟩⟩

theorem exists_lexMin_Poly5 {d_min : ℝ} (hd : 2 ≤ d_min) (hne : (Poly5 d_min).Nonempty) :
    ∃ v : Fin 5 → V3, v ∈ Poly5 d_min ∧ (∀ w ∈ Poly5 d_min, tau5 v ≤ tau5 w) ∧
      (∀ w ∈ Poly5 d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w) := exists_lexMin_Poly5G (by
        norm_num) hd hne

/-! ## 5. Orientation-Preserving Reflection Automorphism of `Poly5G` (fixes edge `0`) -/

/-- Reflection in the `z`-coordinate (`x ↦ (x 0, x 1, -x 2)`), an isometry flipping `det3`. -/
noncomputable def reflectZ (x : V3) : V3 := WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![x.ofLp 0, x.ofLp 1,
  -(x.ofLp 2)]
lemma norm_reflectZ (x : V3) : ‖reflectZ x‖ = ‖x‖ := by
  have hsq : ‖reflectZ x‖ ^ 2 = ‖x‖ ^ 2 := by rw [← dot3_self, ← dot3_self]; unfold dot3 reflectZ;
    simp
  nlinarith [norm_nonneg (reflectZ x), norm_nonneg x]
lemma dist_reflectZ (x y : V3) : dist (reflectZ x) (reflectZ y) = dist x y := by
  have hsq : dist (reflectZ x) (reflectZ y) ^ 2 = dist x y ^ 2 := by
    rw [dist_sq_eq_dot3, dist_sq_eq_dot3, norm_reflectZ, norm_reflectZ, show dot3 (reflectZ x)
      (reflectZ y) = dot3 x y by unfold dot3 reflectZ; simp]
  nlinarith [dist_nonneg (x := reflectZ x) (y := reflectZ y), dist_nonneg (x := x) (y := y)]
lemma det3_reflectZ (a b c : V3) : det3 (reflectZ a) (reflectZ b) (reflectZ c) = -det3 a b c := by
  unfold det3 dot3 cross3 reflectZ; simp; ring
lemma dihTri_reflectZ (a b c : V3) : dihTri (reflectZ a) (reflectZ b) (reflectZ c) = dihTri a b c :=
  by
  unfold dihTri; rw [norm_reflectZ, norm_reflectZ, norm_reflectZ, dist_reflectZ, dist_reflectZ,
    dist_reflectZ]
noncomputable def revPoly5 (v : Fin 5 → V3) : Fin 5 → V3 := fun i => reflectZ (v (1 - i))
lemma revPoly5_invol (v : Fin 5 → V3) : revPoly5 (revPoly5 v) = v := by
  funext i; unfold revPoly5 reflectZ; rw [show (1 : Fin 5) - (1 - i) = i by fin_cases i <;> decide];
    ext k; fin_cases k <;> simp
lemma revPoly5_poly5Angle (v : Fin 5 → V3) (i : Fin 5) : poly5Angle (revPoly5 v) i = poly5Angle v (1
  - i) := by
  unfold poly5Angle revPoly5; simp only [dihTri_reflectZ]
  rw [show (1 : Fin 5) - (i + 1) = (1 - i) + 4 by fin_cases i <;> decide, show (1 : Fin 5) - (i + 2)
    = (1 - i) + 3 by fin_cases i <;> decide,
      show (1 : Fin 5) - (i + 3) = (1 - i) + 2 by fin_cases i <;> decide, show (1 : Fin 5) - (i + 4)
        = (1 - i) + 1 by fin_cases i <;> decide,
      dihTri_sym (v (1 - i)) (v ((1 - i) + 4)) (v ((1 - i) + 3)), dihTri_sym (v (1 - i)) (v ((1 - i)
        + 3)) (v ((1 - i) + 2)),
      dihTri_sym (v (1 - i)) (v ((1 - i) + 2)) (v ((1 - i) + 1))]; ring
lemma revPoly5_mem {e0_hi d_min : ℝ} {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) : revPoly5 v ∈
  Poly5G e0_hi d_min := by
  refine ⟨fun i => by unfold revPoly5; rw [norm_reflectZ]; exact hv.1 (1 - i), fun i => ?_, fun i =>
    ?_, fun a b c hcyc => ?_, fun i => ?_⟩
  · unfold revPoly5; rw [dist_reflectZ, dist_comm]
    have h := hv.2.1 ((1 : Fin 5) - (i + 1))
    rwa [show (1 : Fin 5) - (i + 1) + 1 = 1 - i by fin_cases i <;> decide, show edgeHi5 e0_hi ((1 :
      Fin 5) - (i + 1)) = edgeHi5 e0_hi i by unfold edgeHi5; fin_cases i <;> simp] at h
  · unfold revPoly5; rw [dist_reflectZ, dist_comm]; have h := hv.2.2.1 ((1 : Fin 5) - (i + 2)); rwa
    [show (1 : Fin 5) - (i + 2) + 2 = 1 - i by fin_cases i <;> decide] at h
  · unfold revPoly5; rw [det3_reflectZ, ← det3_swap]
    linarith [hv.2.2.2.1 _ _ _ (show IsCyclic5 (1 - a) (1 - c) (1 - b) by revert hcyc; unfold
      IsCyclic5; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide)]
  · rw [revPoly5_poly5Angle]; exact hv.2.2.2.2 (1 - i)
lemma revPoly5_tau5 (v : Fin 5 → V3) : tau5 (revPoly5 v) = tau5 v := by
  unfold tau5
  have hsum : (∑ i : Fin 5, rhoV ‖revPoly5 v i‖ * poly5Angle (revPoly5 v) i) = ∑ i : Fin 5, rhoV ‖v
    (1 - i)‖ * poly5Angle v (1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [revPoly5_poly5Angle]; unfold revPoly5; rw [norm_reflectZ]
  rw [hsum]; congr 1; exact Equiv.sum_comp (Equiv.subLeft (1 : Fin 5)) (fun i => rhoV ‖v i‖ *
    poly5Angle v i)
lemma revPoly5_bbIndex5 (v : Fin 5 → V3) : bbIndex5 (revPoly5 v) = bbIndex5 v := by
  let e : Fin 5 ≃ Fin 5 := ⟨fun i => 1 - (i + 1), fun i => 1 - (i + 1), fun i => by fin_cases i <;>
    decide, fun i => by fin_cases i <;> decide⟩
  have h1 : ∀ i : Fin 5, e i + 1 = 1 - i := fun i => by fin_cases i <;> decide
  have h2 : ∀ j : Fin 5, (1 : Fin 5) - (e j + 1) = j := fun j => by fin_cases j <;> decide
  have h3 : ∀ j : Fin 5, (1 : Fin 5) - e j = j + 1 := fun j => by fin_cases j <;> decide
  classical
  unfold bbIndex5
  refine Finset.card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; unfold revPoly5 at
    hi; rw [dist_reflectZ, dist_comm] at hi
    rwa [h1 i]
  · intro j hj; refine ⟨e j, ?_, e.left_inv j⟩; simp only [Finset.mem_filter, Finset.mem_univ,
    true_and] at hj ⊢
    unfold revPoly5; rw [dist_reflectZ, dist_comm, h2 j, h3 j]; exact hj

end Kepler.Text.Local.PentHexDirect
