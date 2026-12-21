/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Basic, Separation, ContinuousCross
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Kepler.Text.Fan.ContraFan.Basic

Foundational definitions and three-point geometric lemmas for the `CKQOWSA` fan
construction (`(V, ESTD V)` on `ballAnnulus`): `ESTD`, `inBallAnnulus`,
explicit `affGe {0}` characterizations (`affGe_0_1_char`, `affGe_0_2_char`),
annulus non-collinearity, and `LEMMA_3_POINTS_FINAL`.

HOL provenance: `tame/CKQOWSA.hl`, `tame/CKQOWSA_3.hl`, `tame/CKQOWSA_4.hl`.
-/

@[expose] public section

/-! ### Section: `Basic` -/
section
open Kepler.Geom
open Kepler.Text
open Kepler
open Set Metric
open Classical

namespace Kepler.Text.ContraFan

/-! ## Basic Definitions (`ESTD` and `ballAnnulus` Bounds) -/

/--
Flyspeck references: `ESTD`, `tame/tame_defs.hl:191-192`, `Kepler.Text.TameLp.ESTD`.
Flyspeck references: `Kepler.Assembly.ESTD`.
-/
def ESTD (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0}

theorem mem_ESTD {V : Set V3} {e : Set V3} :
    e ∈ ESTD V ↔ ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0 :=
  Iff.rfl

/-- HOL `in_ball_annulus`(CKQOWSA_3.hl:33-34). -/
theorem inBallAnnulus {v : V3} (hv : v ∈ ballAnnulus) : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := by
  simp only [ballAnnulus, Set.mem_sdiff, mem_closedBall, mem_ball,
    dist_zero_right, not_lt] at hv
  exact ⟨hv.2, hv.1⟩

/--
HOL `h0` (pack_defs.hl:147).
-/
theorem two_h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]

/-! ## Explicit Characterization of `affGe {0}`

HOL provenance: `aff_ge_0_2` (`CKQOWSA_3.hl:115-142`), `HALFLINE`, and
`points_in_aff_ge_0_2` (`CKQOWSA_4.hl:313-336`). The singleton case holds
unconditionally; the two-point case requires nonzero endpoints. -/

private theorem fin_sum_two {M : Type*} [AddCommMonoid M] {g : V3 → M} {a b : V3}
    (hne : a ≠ b) :
    ∑ z ∈ ({a, b} : Finset V3), g z = g a + g b := by
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]

theorem fin_sum_three {M : Type*} [AddCommMonoid M] {g : V3 → M} {a b c : V3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ z ∈ ({a, b, c} : Finset V3), g z = g a + g b + g c := by
  rw [Finset.sum_insert (by simp [hab, hac] : (a : V3) ∉ ({b, c} : Finset V3)),
    fin_sum_two hbc, add_assoc]

/--
`y ∈ affGe {0} {v}` is membership in the ray spanned by `v`.
This is HOL's `HALFLINE` and `AFF_GE_1_1` at the origin. When `v = 0`, both sides say `y = 0`.
-/
theorem affGe_0_1_char (v y : V3) :
    y ∈ affGe {0} ({v} : Set V3) ↔ ∃ t : ℝ, 0 ≤ t ∧ y = t • v := by
  simp only [affGe, Set.mem_ofPred_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    by_cases h0v : (0:V3) = v
    · subst h0v
      have hS : hfin.toFinset = ({0} : Finset V3) := by
        ext z
        simp
      rw [hS, Finset.sum_singleton] at hsum
      exact ⟨0, le_refl 0, by rw [hsum]; simp⟩
    · have hS : hfin.toFinset = ({0, v} : Finset V3) := by
        ext z
        simp; tauto
      rw [hS, Finset.sum_insert (by simpa using h0v), Finset.sum_singleton] at hsum
      refine ⟨f v, hpos v (by simp), ?_⟩
      rw [hsum]
      simp
  · rintro ⟨t, ht, rfl⟩
    by_cases h0v : (0:V3) = v
    · subst h0v
      have hfin0 : (({0} : Set V3) ∪ {0} : Set V3).Finite := Set.toFinite _
      have hS : hfin0.toFinset = ({0} : Finset V3) := by
        ext z
        simp
      refine ⟨fun _ => 1, hfin0, ?_, ?_, ?_⟩
      · rw [hS]
        simp
      · intro z _
        simp
      · rw [hS]
        simp
    · have hfin0 : (({0} : Set V3) ∪ {v} : Set V3).Finite := Set.toFinite _
      have hS : hfin0.toFinset = ({0, v} : Finset V3) := by
        ext z
        simp; tauto
      refine ⟨fun z => if z = v then t else 1 - t, hfin0, ?_, ?_, ?_⟩
      · rw [hS, Finset.sum_insert (by simpa using h0v), Finset.sum_singleton]
        simp [h0v]
      · intro z hz
        have hzv : z = v := by simpa using hz
        simp [hzv, ht]
      · rw [hS, Finset.sum_insert (by simpa using h0v), Finset.sum_singleton]
        simp [h0v]

/--
`y ∈ affGe {0} {v1, v2}` Visible Diagonal Carving (HOL `aff_ge_0_2`)
CKQOWSA_3.hl:115-142 's combination format; non-degradable assumptions are consistent with HOL.
-/
theorem affGe_0_2_char {v1 v2 : V3} (h01 : v1 ≠ 0) (h02 : v2 ≠ 0) (h12 : v1 ≠ v2)
    (y : V3) :
    y ∈ affGe {0} ({v1, v2} : Set V3) ↔
      ∃ t1 t2 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ y = t1 • v1 + t2 • v2 := by
  simp only [affGe, Set.mem_ofPred_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    have hS : hfin.toFinset = ({0, v1, v2} : Finset V3) := by
      ext z
      simp; tauto
    rw [hS, fin_sum_three (g := fun z => f z • z) (fun h => h01 h.symm)
      (fun h => h02 h.symm) h12] at hsum
    simp only [smul_zero, zero_add] at hsum
    exact ⟨f v1, f v2, hpos v1 (by simp), hpos v2 (by simp), by rw [hsum]⟩
  · rintro ⟨t1, t2, ht1, ht2, rfl⟩
    have hv01 : (0:V3) ≠ v1 := fun h => h01 h.symm
    have hv02 : (0:V3) ≠ v2 := fun h => h02 h.symm
    have hfin0 : (({0} : Set V3) ∪ {v1, v2} : Set V3).Finite := Set.toFinite _
    have hS : hfin0.toFinset = ({0, v1, v2} : Finset V3) := by
      ext z
      simp; tauto
    refine ⟨fun z => if z = v2 then t2 else if z = v1 then t1 else 1 - t1 - t2,
      hfin0, ?_, ?_, ?_⟩
    · rw [hS, fin_sum_three (g := fun z => (if z = v2 then t2 else if z = v1 then t1
          else 1 - t1 - t2) • z) (fun h => h01 h.symm) (fun h => h02 h.symm) h12]
      simp [hv01, hv02, h12]
    · intro z hz
      by_cases hz2 : z = v2
      · simp [hz2, ht2]
      · by_cases hz1 : z = v1
        · rw [hz1]
          simp [h12, ht1]
        · exact absurd hz (by simp [hz1, hz2])
    · rw [hS, fin_sum_three (g := fun z => if z = v2 then t2 else if z = v1 then t1
          else 1 - t1 - t2) (fun h => h01 h.symm) (fun h => h02 h.symm) h12]
      simp [hv01, hv02, h12]; ring

/--
`affGe {0} ∅ = {0}` (CKQOWSA.hl:115 's `AFF_GE_EQ_AFFINE_HULL` +
`AFFINE_HULL_SING` is rewritten in the form of `x = 0`.
-/
theorem affGe_0_empty : affGe {0} (∅ : Set V3) = {0} := by
  ext y
  simp only [affGe, Set.mem_ofPred_eq, Affsign, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hfin, hsum, -, hone⟩
    have hS : hfin.toFinset = ({0} : Finset V3) := by
      ext z
      simp
    rw [hS, Finset.sum_singleton] at hsum
    rw [hsum]
    simp
  · intro hy
    have hfin0 : (({0} : Set V3) ∪ (∅ : Set V3)).Finite := Set.toFinite _
    have hS : hfin0.toFinset = ({0} : Finset V3) := by
      ext z
      simp
    refine ⟨fun _ => 1, hfin0, ?_, ?_, ?_⟩
    · rw [hS]
      simp [hy]
    · intro z hz
      simp at hz
    · rw [hS]
      simp

/--
`affGe {0}` Unolytical to Second Parameter (CKQOWSA.hl:205 `SUBSET_INTER_ABSORPTION`)
Branch requirements; premise `0 ∉ t'` matches the purpose: t' is on the ESTD side, end in annulus
non-zero;
`hfin'` is a combination of limited requirements - the express limit of the `Affsign` in this
warehouse.
-/
theorem affGe_0_subset {t t' : Set V3} (hsub : t ⊆ t') (h0t' : (0:V3) ∉ t')
    (hfin' : (({0} : Set V3) ∪ t').Finite) :
    affGe {0} t ⊆ affGe {0} t' := by
  rintro y ⟨f, hfin, hsum, hpos, hone⟩
  set g : V3 → ℝ := fun z => if z ∈ ({0} : Set V3) ∪ t then f z else 0 with hgdef
  have hSsub : hfin.toFinset ⊆ hfin'.toFinset := by
    intro z hz
    simp only [Set.Finite.mem_toFinset, Set.mem_union] at hz ⊢
    tauto
  have h1 : ∀ z ∈ hfin.toFinset, g z = f z := by
    intro z hz
    have hzt : z ∈ ({0} : Set V3) ∪ t := by
      simpa only [Set.Finite.mem_toFinset] using hz
    show (if z ∈ ({0} : Set V3) ∪ t then f z else 0) = f z
    simp only [hzt, ↓reduceIte]
  have hside : ∀ z ∈ hfin'.toFinset, z ∉ hfin.toFinset → g z • z = 0 := by
    intro z hz' hz
    have hzn : z ∉ ({0} : Set V3) ∪ t := by
      intro hcontra
      exact hz (by simpa only [Set.Finite.mem_toFinset] using hcontra)
    show (if z ∈ ({0} : Set V3) ∪ t then f z else 0) • z = 0
    simp only [hzn, ↓reduceIte, zero_smul]
  have hvec : ∑ w ∈ hfin.toFinset, g w • w = ∑ w ∈ hfin'.toFinset, g w • w :=
    Finset.sum_subset hSsub hside
  have hscal : ∑ w ∈ hfin.toFinset, g w = ∑ w ∈ hfin'.toFinset, g w :=
    Finset.sum_subset hSsub (fun z hz' hz => by
      have hzn : z ∉ ({0} : Set V3) ∪ t := fun h =>
        hz (by simpa only [Set.Finite.mem_toFinset] using h)
      show (if z ∈ ({0} : Set V3) ∪ t then f z else 0) = 0
      simp only [hzn, ↓reduceIte])
  refine ⟨g, hfin', ?_, ?_, ?_⟩
  · calc y = ∑ w ∈ hfin.toFinset, f w • w := hsum
      _ = ∑ w ∈ hfin.toFinset, g w • w :=
          Finset.sum_congr rfl fun z hz => by rw [← h1 z hz]
      _ = ∑ w ∈ hfin'.toFinset, g w • w := hvec
  · intro z hz
    by_cases hzt : z ∈ t
    · have hpz := hpos z hzt
      have hzt' : z ∈ ({0} : Set V3) ∪ t := Set.mem_union_right _ hzt
      show 0 ≤ (if z ∈ ({0} : Set V3) ∪ t then f z else 0)
      simp only [hzt', ↓reduceIte]
      exact hpz
    · have hz0 : z ≠ 0 := fun h => h0t' (h ▸ hz)
      have hzn : z ∉ ({0} : Set V3) ∪ t := fun h => by
        rcases Set.mem_union _ _ _ |>.1 h with h1 | h1
        · exact hz0 h1
        · exact hzt h1
      show 0 ≤ (if z ∈ ({0} : Set V3) ∪ t then f z else 0)
      simp only [hzn, ↓reduceIte, le_refl]
  · calc ∑ w ∈ hfin'.toFinset, g w = ∑ w ∈ hfin.toFinset, g w := hscal.symm
      _ = ∑ w ∈ hfin.toFinset, f w := Finset.sum_congr rfl fun z hz => h1 z hz
      _ = 1 := hone

/-! ## Annulus Arithmetic Core and Non-Collinearity -/

/--
fan7_2 and estd_non_collinear algorithm: two points of annulus that follow the same ray
(`v = c • w`, c <unk>0) violates distance constraint. The corresponding is CKQOWSA.hl:131-169
`REAL_LE_ADD2` argument.
-/
theorem annulus_ray_absurd {v w : V3} (hv2 : 2 ≤ ‖v‖) (hw2 : 2 ≤ ‖w‖)
    (hvw2 : 2 ≤ dist v w) (hvup : ‖v‖ ≤ 2 * h0) (hwup : ‖w‖ ≤ 2 * h0)
    {c : ℝ} (hc : 0 ≤ c) (hvc : v = c • w) : False := by
  have hn_v : ‖v‖ = c * ‖w‖ := by
    rw [hvc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hd_vw : dist v w = |c - 1| * ‖w‖ := by
    rw [hvc, dist_eq_norm]
    have hse : c • w - w = (c - 1) • w := by module
    rw [hse, norm_smul, Real.norm_eq_abs]
  rcases le_or_gt c 1 with h1 | h1
  · have hab : |c - 1| = 1 - c := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - c)]
    have hsum : ‖v‖ + dist v w = ‖w‖ := by rw [hn_v, hd_vw, hab]; ring
    have h4 : (4:ℝ) ≤ ‖v‖ + dist v w := by linarith
    have h252 : (2:ℝ) * h0 = 2.52 := two_h0
    linarith
  · have hab : |c - 1| = c - 1 := abs_of_nonneg (by linarith)
    have hsum : ‖w‖ + dist v w = ‖v‖ := by rw [hn_v, hd_vw, hab]; ring
    have h4 : (4:ℝ) ≤ ‖w‖ + dist v w := by linarith
    have h252 : (2:ℝ) * h0 = 2.52 := two_h0
    linarith

/--
HOL `dot_pos_lemma` (CKQOWSA_3.hl:1071-1105): annulus medium distance of 2h0
Two points is positive.
-/
theorem dot_pos_lemma {v w : V3} (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hd : dist v w ≤ 2 * h0) : 0 < inner ℝ v w := by
  obtain ⟨hv2, -⟩ := inBallAnnulus hv
  obtain ⟨hw2, -⟩ := inBallAnnulus hw
  by_contra hcon
  push Not at hcon
  have hsqv : (4:ℝ) ≤ ‖v‖ ^ 2 := by nlinarith [hv2]
  have hsqw : (4:ℝ) ≤ ‖w‖ ^ 2 := by nlinarith [hw2]
  have hkey : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * inner ℝ v w := by
    have h1 : ‖v - w‖ ^ 2 = inner ℝ (v - w) (v - w) := (real_inner_self_eq_norm_sq _).symm
    rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hdist : dist v w = ‖v - w‖ := dist_eq_norm v w
  have h1 : (8:ℝ) ≤ ‖v - w‖ ^ 2 := by rw [hkey]; linarith
  have h2 : dist v w ^ 2 ≤ (2 * h0) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [two_h0] at h2
  rw [← hdist] at h1
  linarith

/--
HOL `estd_non_collinear_lemma` (CKQOWSA_4.hl:45-53): ESTD Edges and Origins
Unco-line (HOL by `COLLINEAR_BETWEEN_CASES` as `REAL_ARITH`; here by
`collinear_iff_exists_forall_eq_smul_vadd` extracts co-line parameters and then divides them into
three branches of arithmetic.
This corresponds to the three branches of the HOL.
-/
theorem estd_non_collinear_lemma {v w : V3} (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hd1 : 2 ≤ dist v w) (hd2 : dist v w ≤ 2 * h0) :
    ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3)) := by
  obtain ⟨hv2, hvup⟩ := inBallAnnulus hv
  obtain ⟨hw2, hwup⟩ := inBallAnnulus hw
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, u, hall⟩ := hcol
  obtain ⟨r0, hr0⟩ := hall (0:V3) (by simp)
  obtain ⟨r1, hr1⟩ := hall v (by simp)
  obtain ⟨r2, hr2⟩ := hall w (by simp)
  simp only [vadd_eq_add] at hr0 hr1 hr2
  have hr0' : r0 • u + p₀ = 0 := by rw [hr0]
  have hvne0 : v ≠ 0 := by
    intro he
    rw [he, norm_zero] at hv2
    norm_num at hv2
  have hva : v = (r1 - r0) • u := by
    have h4 : p₀ = -(r0 • u) := eq_neg_of_add_eq_zero_right hr0'
    rw [hr1, h4]
    module
  have ha0 : r1 - r0 ≠ 0 := by
    intro he
    rw [he, zero_smul] at hva
    exact hvne0 hva
  have huv : u = (r1 - r0)⁻¹ • v := by rw [hva, inv_smul_smul₀ ha0]
  have hwt : w = ((r2 - r0) * (r1 - r0)⁻¹) • v := by
    have h4 : p₀ = -(r0 • u) := eq_neg_of_add_eq_zero_right hr0'
    rw [hr2, h4, hva, smul_smul]
    have hk : (r2 - r0) * (r1 - r0)⁻¹ * (r1 - r0) = r2 - r0 := by
      field_simp
    rw [hk, sub_smul]
    abel
  have hn_w : ‖w‖ = |(r2 - r0) * (r1 - r0)⁻¹| * ‖v‖ := by
    rw [hwt, norm_smul, Real.norm_eq_abs]
  have hd : dist v w = |1 - (r2 - r0) * (r1 - r0)⁻¹| * ‖v‖ := by
    rw [hwt, dist_eq_norm]
    have hse : v - ((r2 - r0) * (r1 - r0)⁻¹) • v =
        (1 - (r2 - r0) * (r1 - r0)⁻¹) • v := by module
    rw [hse, norm_smul, Real.norm_eq_abs]
  rcases lt_trichotomy ((r2 - r0) * (r1 - r0)⁻¹ : ℝ) 0 with ht | ht | ht
  · have h1 : |(r2 - r0) * (r1 - r0)⁻¹| = -((r2 - r0) * (r1 - r0)⁻¹) := abs_of_neg ht
    have h2 : |1 - (r2 - r0) * (r1 - r0)⁻¹| = 1 - (r2 - r0) * (r1 - r0)⁻¹ :=
      abs_of_pos (by linarith)
    have hdn : dist v w = ‖v‖ + ‖w‖ := by rw [hd, hn_w, h1, h2]; ring
    have h4 : (4:ℝ) ≤ ‖v‖ + ‖w‖ := by linarith
    have h252 : (2:ℝ) * h0 = 2.52 := two_h0
    linarith
  · -- t = 0:w = 0, in contradiction with annulus lower bounds
    rw [ht, zero_smul] at hwt
    rw [hwt, norm_zero] at hw2
    norm_num at hw2
  · -- 0 < t: split 0 < t & 1 and 1 < t
    rcases le_or_gt ((r2 - r0) * (r1 - r0)⁻¹) 1 with hle | hgt
    · -- 0 < t ≤ 1:dist = ‖v‖ - ‖w‖ ≤ 2h0 - 2 < 2
      have h1 : |(r2 - r0) * (r1 - r0)⁻¹| = (r2 - r0) * (r1 - r0)⁻¹ :=
        abs_of_nonneg (le_of_lt ht)
      have h2 : |1 - (r2 - r0) * (r1 - r0)⁻¹| = 1 - (r2 - r0) * (r1 - r0)⁻¹ :=
        abs_of_nonneg (by linarith)
      have hwn : ‖w‖ = (r2 - r0) * (r1 - r0)⁻¹ * ‖v‖ := by rw [hn_w, h1]
      have hdn : dist v w = ‖v‖ - ‖w‖ := by rw [hd, h2, hwn]; ring
      have h252 : (2:ℝ) * h0 = 2.52 := two_h0
      linarith
    · -- 1 < t:dist = ‖w‖ - ‖v‖ ≤ 2h0 - 2 < 2
      have h1 : |(r2 - r0) * (r1 - r0)⁻¹| = (r2 - r0) * (r1 - r0)⁻¹ :=
        abs_of_nonneg (by linarith : (0:ℝ) ≤ (r2 - r0) * (r1 - r0)⁻¹)
      have h2 : |1 - (r2 - r0) * (r1 - r0)⁻¹| = (r2 - r0) * (r1 - r0)⁻¹ - 1 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ (r2 - r0) * (r1 - r0)⁻¹ - 1)]
      have hwn : ‖w‖ = (r2 - r0) * (r1 - r0)⁻¹ * ‖v‖ := by rw [hn_w, h1]
      have hdn : dist v w = ‖w‖ - ‖v‖ := by rw [hd, h2, hwn]; ring
      have h252 : (2:ℝ) * h0 = 2.52 := two_h0
      linarith

/-! ## Three-Point Geometric Core (`LEMMA_3_POINTS_FINAL`) -/

/-! ### Rational Angle Bounds for `LEMMA_3_POINTS_FINAL`

Uses cone-angle additivity `InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span`
together with pure rational cosine bounds (`cos ∠(v1,v3) ≤ 2719/3969`,
`cos ∠(v1,v2) ≥ 1031/7938`) and `2 * arccos(2719/3969) > arccos(1031/7938)`;
collinear degeneracies are ruled out by `annulus_ray_absurd`. -/

/--
Angular-diphtheria: a, b <unk> [2, 2h0] (= [2, 63/25]) <unk>
a2 + b2 − (5438/3969) . a b <unk> 4. The constant heterogeneity variant x = 63/25 = a, y = 63/25 = b
g = x2 + y2 − (5438/3969) xy − (100/63) (x+y) (consistent item 2 ( 63/25) 2 (1250/3969) = 4
) by x2 <unk> (13/25)x, y2 <unk> (13/25)y, 13/25 < 100/63;
The equation is obtained at the corner (63/25, 63/25) (i.e. r = 2h0, dist = 2).
-/
private theorem quad_corner (a b : ℝ) (ha1 : (2:ℝ) ≤ a) (ha2 : a ≤ 2 * h0)
    (hb1 : (2:ℝ) ≤ b) (hb2 : b ≤ 2 * h0) :
    a * a + b * b - (5438:ℝ) / 3969 * a * b ≤ 4 := by
  rw [two_h0] at ha2 hb2
  have hkey : a * a + b * b - (5438:ℝ) / 3969 * a * b - 4
      = (63/25 - a) * (63/25 - a) + (63/25 - b) * (63/25 - b)
        - (5438:ℝ) / 3969 * (63/25 - a) * (63/25 - b)
        - (100:ℝ) / 63 * ((63/25 - a) + (63/25 - b)) := by
    field_simp
    ring
  have hx1 : (0:ℝ) ≤ 63/25 - a := by linarith
  have hx2 : 63/25 - a ≤ 13/25 := by linarith
  have hy1 : (0:ℝ) ≤ 63/25 - b := by linarith
  have hy2 : 63/25 - b ≤ 13/25 := by linarith
  have hp1 : (63/25 - a) * (63/25 - a) ≤ (13/25) * (63/25 - a) := by nlinarith
  have hp2 : (63/25 - b) * (63/25 - b) ≤ (13/25) * (63/25 - b) := by nlinarith
  have hp3 : (0:ℝ) ≤ (63/25 - a) * (63/25 - b) := by nlinarith
  have hp4 : (0:ℝ) ≤ (5438:ℝ) / 3969 * ((63/25 - a) * (63/25 - b)) :=
    mul_nonneg (by norm_num) hp3
  linarith [hkey, hp1, hp2, hp3, hp4]

/--
Bottom of the short corner: dist v w w <unk>2h0 <unk> cos (v, w)<unk> 1031/7938 in annulus.
Inner = (<unk>v<unk>2 + <unk>w<unk>2 − dist2)/2 <unk> (8−(2h0)2)/2 and
<unk>v<unk> <unk>w<unk> (2h0), 2 and (1031/7938) (2h0), 2 = (8− (2h0), 2)/2 (angular equation).
-/
private theorem cos_ge_1031 {v w : V3} (hv2 : (2:ℝ) ≤ ‖v‖) (hvup : ‖v‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwup : ‖w‖ ≤ 2 * h0) (hd : dist v w ≤ 2 * h0) :
    (1031:ℝ) / 7938 ≤ Real.cos (InnerProductGeometry.angle v w) := by
  rw [two_h0] at hvup hwup hd
  have hvpos : (0:ℝ) < ‖v‖ := by linarith
  have hwpos : (0:ℝ) < ‖w‖ := by linarith
  have hv4 : (4:ℝ) ≤ ‖v‖ ^ 2 := by nlinarith
  have hw4 : (4:ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
  have hsq : (2.52:ℝ) ^ 2 = 6.3504 := by norm_num
  have e1 : (0:ℝ) ≤ (2.52 - ‖w‖) * ‖v‖ :=
    mul_nonneg (sub_nonneg.2 hwup) hvpos.le
  have e2 : (0:ℝ) ≤ (2.52 - ‖v‖) * 2.52 :=
    mul_nonneg (sub_nonneg.2 hvup) (by norm_num)
  have hab : ‖v‖ * ‖w‖ ≤ 2.52 * 2.52 := by linarith
  have hd2 : dist v w ^ 2 ≤ 6.3504 := le_trans (pow_le_pow_left₀ dist_nonneg hd 2)
    (le_of_eq hsq)
  have hkey : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * inner ℝ v w := by
    have h1 : ‖v - w‖ ^ 2 = inner ℝ (v - w) (v - w) := (real_inner_self_eq_norm_sq _).symm
    rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hdist : dist v w = ‖v - w‖ := dist_eq_norm v w
  have h2A : (8:ℝ) - 6.3504 ≤ 2 * inner ℝ v w := by
    have h1 : ‖v - w‖ ^ 2 = dist v w ^ 2 := by rw [hdist]
    linarith
  rw [InnerProductGeometry.cos_angle, le_div_iff₀ (mul_pos hvpos hwpos)]
  linarith

/--
Top of the long-range angle: 2 <unk>dist v w <unk> cos (v, w) <unk> 2719/3969 of annulus.
By cosine theorem inner (<unk>v<unk>2 +<unk>w<unk>2−4)/2 and `quad_corner`
<unk>v<unk>2 + <unk>w<unk>2—(5438/3969) <unk>v<unk>w<unk>4 synthesis.
-/
private theorem cos_le_2719 {v w : V3} (hv2 : (2:ℝ) ≤ ‖v‖) (hvup : ‖v‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwup : ‖w‖ ≤ 2 * h0) (hd : (2:ℝ) ≤ dist v w) :
    Real.cos (InnerProductGeometry.angle v w) ≤ (2719:ℝ) / 3969 := by
  have hvpos : (0:ℝ) < ‖v‖ := by linarith
  have hwpos : (0:ℝ) < ‖w‖ := by linarith
  have hkey : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * inner ℝ v w := by
    have h1 : ‖v - w‖ ^ 2 = inner ℝ (v - w) (v - w) := (real_inner_self_eq_norm_sq _).symm
    rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hdist : dist v w = ‖v - w‖ := dist_eq_norm v w
  have hd4 : (4:ℝ) ≤ dist v w ^ 2 := by nlinarith
  have hqc := quad_corner ‖v‖ ‖w‖ hv2 hvup hw2 hwup
  have h2A : 2 * inner ℝ v w ≤ (5438:ℝ) / 3969 * (‖v‖ * ‖w‖) := by
    have h1 : ‖v - w‖ ^ 2 = dist v w ^ 2 := by rw [hdist]
    linarith
  rw [InnerProductGeometry.cos_angle, div_le_iff₀ (mul_pos hvpos hwpos)]
  linarith

/--
Purely specter: 2 Arcos (2719/3969) > Arcos (1031/7938).
cos(2·arccos c₁) = 2c₁² − 1 = −967159/15753081 < 0 < 1031/7938,
And then it's back by `Real.arccos_lt_arccos` and `Real.arccos_cos` (2 arccos c1 <unk> [0, <unk>]).
-/
private theorem two_arccos_gt :
    Real.arccos ((1031:ℝ) / 7938) < 2 * Real.arccos ((2719:ℝ) / 3969) := by
  have hc1 : (2719:ℝ) / 3969 ≤ 1 := by norm_num
  have hc1m : -1 ≤ (2719:ℝ) / 3969 := by norm_num
  have hpos : (0:ℝ) ≤ 2719 / 3969 := by norm_num
  have hle : 2 * Real.arccos ((2719:ℝ) / 3969) ≤ Real.pi := by
    have h := Real.arccos_le_pi_div_two.2 hpos
    linarith
  have hge : (0:ℝ) ≤ 2 * Real.arccos ((2719:ℝ) / 3969) := by
    have h := Real.arccos_nonneg ((2719:ℝ) / 3969)
    linarith
  have hcos : Real.cos (2 * Real.arccos ((2719:ℝ) / 3969))
      = 2 * ((2719:ℝ) / 3969) ^ 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos hc1m hc1]
  have hval : 2 * ((2719:ℝ) / 3969) ^ 2 - 1 < (1031:ℝ) / 7938 := by norm_num
  have hkey := Real.arccos_lt_arccos (x := 2 * ((2719:ℝ) / 3969) ^ 2 - 1)
    (y := (1031:ℝ) / 7938)
    (by linarith [sq_nonneg ((2719:ℝ) / 3969)]) hval (by norm_num)
  rwa [← hcos, Real.arccos_cos hge hle] at hkey

/--
HOL `LEMMA_3_POINTS_FINAL` (CKQOWSA_3.hl:1350-1356): three points in annulus,
The third point is within the cone, two-and-a-half distance bound by the paradox.
DISCHARGES: Realized (CF-3, 2026-09-29, group e 9ee264a) - Route B circumventing HOL Continuous
Rotation chain: `angle_eq_angle_add_add_angle_add_of_mem_span` (addition of cone)+ rationalized
cosine
(cos <unk> 2719/3969, cos <unk> 1031/7938, `quad_corner` angle constant, etc.) + degradation three
branches
`annulus_ray_absurd`;`#print axioms` no sorryAx.
HOL Original chain (undisappeared, archived): `LEMMA_3_POINTS` (:1306)<unk>
`lemma_3_points` (1147, validated by `dist_decreasing_ivt_lemma`:IVT)
`rotation_lemma` (:828, consecutive rotational return) <unk>`triangle_height_lemma` (:283),
`in_aff_ge_dist_lemma`(:327)!`in_aff_ge_dist_lower_bound`(:436)!
`rotation_dist_decrease` (: 673), `projection_lemma` (:42) etc., approximately 1300 rows.
-/
theorem LEMMA_3_POINTS_FINAL {v1 v2 v3 : V3}
    (hcone : v3 ∈ affGe {0} ({v1, v2} : Set V3))
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hd : dist v1 v2 ≤ 2 * h0) (hd13 : 2 ≤ dist v1 v3) (hd23 : 2 ≤ dist v2 v3) :
    False := by
  obtain ⟨ha1, hau1⟩ := inBallAnnulus hb1
  obtain ⟨ha2, hau2⟩ := inBallAnnulus hb2
  obtain ⟨ha3, hau3⟩ := inBallAnnulus hb3
  have hv1n : v1 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha1; norm_num at ha1
  have hv2n : v2 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha2; norm_num at ha2
  have hv3n : v3 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha3; norm_num at ha3
  rcases eq_or_ne v1 v2 with hv12 | hv12
  · -- v1 = v2: v3 fall on a ray v1, 1D arithmetical rebuttal
    subst hv12
    rw [Set.pair_eq_singleton] at hcone
    obtain ⟨t, ht0, hv3t⟩ := (affGe_0_1_char v1 v3).1 hcone
    have htp : (0:ℝ) < t := by
      rcases lt_or_eq_of_le ht0 with h | h
      · exact h
      · rw [← h, zero_smul] at hv3t
        exact absurd hv3t hv3n
    exact annulus_ray_absurd ha1 ha3 hd13 hau1 hau3 (le_of_lt (inv_pos.2 htp))
      (by rw [hv3t, inv_smul_smul₀ htp.ne'])
  · -- v1 <unk> v2 <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk> <unk>
    obtain ⟨t1, t2, ht1, ht2, hv3t⟩ := (affGe_0_2_char hv1n hv2n hv12 v3).1 hcone
    rcases lt_or_eq_of_le ht1 with ht1p | ht10
    · rcases lt_or_eq_of_le ht2 with ht2p | ht20
      · -- Main branch: t1, t2 > 0, inner cone plus + pure rational number cosine
        have hmem : v3 ∈ Submodule.span NNReal ({v1, v2} : Set V3) := by
          rw [Submodule.mem_span_pair]
          refine ⟨⟨t1, ht1p.le⟩, ⟨t2, ht2p.le⟩, ?_⟩
          show t1 • v1 + t2 • v2 = v3
          exact hv3t.symm
        have hsplit : InnerProductGeometry.angle v1 v2
            = InnerProductGeometry.angle v1 v3 + InnerProductGeometry.angle v3 v2 :=
          InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hv3n hmem
        have hBge : Real.arccos ((2719:ℝ) / 3969)
            ≤ InnerProductGeometry.angle v1 v3 := by
          have h1 : Real.arccos ((2719:ℝ) / 3969)
              ≤ Real.arccos (Real.cos (InnerProductGeometry.angle v1 v3)) :=
            Real.antitone_arccos (cos_le_2719 ha1 hau1 ha3 hau3 hd13)
          rwa [Real.arccos_cos (InnerProductGeometry.angle_nonneg v1 v3)
            (InnerProductGeometry.angle_le_pi v1 v3)] at h1
        have hCge : Real.arccos ((2719:ℝ) / 3969)
            ≤ InnerProductGeometry.angle v3 v2 := by
          have h1 : Real.arccos ((2719:ℝ) / 3969)
              ≤ Real.arccos (Real.cos (InnerProductGeometry.angle v2 v3)) :=
            Real.antitone_arccos (cos_le_2719 ha2 hau2 ha3 hau3 hd23)
          rw [Real.arccos_cos (InnerProductGeometry.angle_nonneg v2 v3)
            (InnerProductGeometry.angle_le_pi v2 v3), InnerProductGeometry.angle_comm
            v2 v3] at h1
          exact h1
        have hAge : InnerProductGeometry.angle v1 v2
            ≤ Real.arccos ((1031:ℝ) / 7938) := by
          have h1 : Real.arccos (Real.cos (InnerProductGeometry.angle v1 v2))
              ≤ Real.arccos ((1031:ℝ) / 7938) :=
            Real.antitone_arccos (cos_ge_1031 ha1 hau1 ha2 hau2 hd)
          rwa [Real.arccos_cos (InnerProductGeometry.angle_nonneg v1 v2)
            (InnerProductGeometry.angle_le_pi v1 v2)] at h1
        have hsum : 2 * Real.arccos ((2719:ℝ) / 3969)
            ≤ InnerProductGeometry.angle v1 v3 + InnerProductGeometry.angle v3 v2 := by
          linarith
        linarith [hsum, hsplit, hAge, two_arccos_gt]
      · -- t2 = 0:v3 on ray v1
        have ht20' : t2 = 0 := ht20.symm
        simp only [ht20', zero_smul, add_zero] at hv3t
        exact annulus_ray_absurd ha1 ha3 hd13 hau1 hau3 (le_of_lt (inv_pos.2 ht1p))
          (by rw [hv3t, inv_smul_smul₀ ht1p.ne'])
    · -- t1 = 0:v3 on ray v2
      have ht10' : t1 = 0 := ht10.symm
      simp only [ht10', zero_smul, zero_add] at hv3t
      have ht2p : (0:ℝ) < t2 := by
        rcases lt_or_eq_of_le ht2 with h | h
        · exact h
        · rw [← h, zero_smul] at hv3t
          exact absurd hv3t hv3n
      exact annulus_ray_absurd ha2 ha3 hd23 hau2 hau3 (le_of_lt (inv_pos.2 ht2p))
        (by rw [hv3t, inv_smul_smul₀ ht2p.ne'])


end Kepler.Text.ContraFan
end

/-! ### Section: `Separation` -/
section
/-!
# Kepler.Text.Fan.ContraFan.Separation

Four-point cone-intersection reduction, separation-plane geometry, and axial
rotation lemmas for `LEMMA_4_POINTS_FINAL`.
-/


open Kepler.Geom Kepler.Text Kepler.Text.ContraFan Set Metric Classical

namespace Kepler.Text.ContraFanDeep

/-! ## Cone Intersection Implies Segment–Convex-Hull Intersection -/

theorem cf4_smul_mem_convexHull3 {v2 v4 z : V3} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b ≤ 1) (hz : a • v2 + b • v4 = z) :
    z ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) := by
  have h0 : (0 : V3) ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    subset_convexHull _ _ (Set.mem_insert _ _)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | habp
  · have ⟨ha0, hb0⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp hab0.symm
    simpa [ha0, hb0, ← hz] using h0
  · set s := a + b
    have hy : (s⁻¹ * a) • v2 + (s⁻¹ * b) • v4 ∈ segment ℝ v2 v4 :=
      ⟨s⁻¹ * a, s⁻¹ * b, mul_nonneg (inv_nonneg.2 habp.le) ha,
        mul_nonneg (inv_nonneg.2 habp.le) hb, by rw [← mul_add, inv_mul_cancel₀ habp.ne'], rfl⟩
    have hyH : (s⁻¹ * a) • v2 + (s⁻¹ * b) • v4 ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
      segment_subset_convexHull (by simp) (by simp) hy
    have hzseg : z ∈ segment ℝ (0 : V3) ((s⁻¹ * a) • v2 + (s⁻¹ * b) • v4) :=
      ⟨1 - s, s, by linarith, habp.le, by ring, by
        simp only [smul_zero, zero_add, smul_add, smul_smul, mul_inv_cancel_left₀ habp.ne', hz]⟩
    exact (convex_convexHull ℝ _).segment_subset h0 hyH hzseg

private theorem cf4_segment_conv_aux {v1 v2 v3 v4 p : V3} (hp : p ≠ 0)
    {t1 t2 t1' t2' : ℝ} (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h1' : 0 ≤ t1') (h2' : 0 ≤ t2')
    (he1 : t1 • v1 + t2 • v3 = p) (he2 : t1' • v2 + t2' • v4 = p)
    (hle : t1' + t2' ≤ t1 + t2) :
    (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty := by
  have hs : 0 < t1 + t2 := lt_of_le_of_ne (add_nonneg h1 h2) fun h => by
    have ⟨h10, h20⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp h.symm
    exact hp (by simpa [h10, h20] using he1.symm)
  have hsn : (0 : ℝ) ≤ (t1 + t2)⁻¹ := inv_nonneg.2 hs.le
  refine ⟨(t1 + t2)⁻¹ • p,
    ⟨(t1 + t2)⁻¹ * t1, (t1 + t2)⁻¹ * t2, mul_nonneg hsn h1, mul_nonneg hsn h2,
      by rw [← mul_add, inv_mul_cancel₀ hs.ne'], by rw [← smul_smul, ← smul_smul, ← smul_add, he1]⟩,
    cf4_smul_mem_convexHull3 (mul_nonneg hsn h1') (mul_nonneg hsn h2')
      (by rw [← mul_add]; exact (mul_le_mul_of_nonneg_left hle hsn).trans (inv_mul_cancel₀
        hs.ne').le)
      (by rw [← smul_smul, ← smul_smul, ← smul_add, he2])⟩

theorem cf4_cone_inter_imp_segment_conv {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus)
    (hb3 : v3 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (h13 : v1 ≠ v3) (h24 : v2 ≠ v4)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd13 : 2 ≤ dist v1 v3) (hd24 : 2 ≤ dist v2 v4)
    (hp : ∃ p, p ≠ 0 ∧ p ∈ affGe {0} ({v1, v3} : Set V3) ∩ affGe {0} ({v2, v4} : Set V3)) :
    ∃ w1 w2 w3 w4 : V3,
      w1 ∈ ballAnnulus ∧ w2 ∈ ballAnnulus ∧ w3 ∈ ballAnnulus ∧ w4 ∈ ballAnnulus ∧
      dist w1 w3 ≤ 2 * h0 ∧ dist w2 w4 ≤ 2 * h0 ∧
      2 ≤ dist w1 w2 ∧ 2 ≤ dist w1 w4 ∧ 2 ≤ dist w2 w3 ∧ 2 ≤ dist w3 w4 ∧ 2 ≤ dist w2 w4 ∧
      (segment ℝ w1 w3 ∩ convexHull ℝ (insert (0:V3) ({w2, w4} : Set V3))).Nonempty := by
  have ne0 : ∀ {v : V3}, v ∈ ballAnnulus → v ≠ 0 := fun hv h => by
    have := (inBallAnnulus hv).1; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨p, hpn, hp1, hp2⟩ := hp
  obtain ⟨t1, t2, ht1, ht2, he1⟩ := (affGe_0_2_char (ne0 hb1) (ne0 hb3) h13 p).1 hp1
  obtain ⟨t1', t2', ht1', ht2', he2⟩ := (affGe_0_2_char (ne0 hb2) (ne0 hb4) h24 p).1 hp2
  rcases le_or_gt (t1' + t2') (t1 + t2) with hle | hlt
  · exact ⟨v1, v2, v3, v4, hb1, hb2, hb3, hb4, hd13l, hd24l, hd12, hd14, hd23, hd34, hd24,
      cf4_segment_conv_aux hpn ht1 ht2 ht1' ht2' he1.symm he2.symm hle⟩
  · exact ⟨v2, v1, v4, v3, hb2, hb1, hb4, hb3, hd24l, hd13l,
      dist_comm v2 v1 ▸ hd12, hd23, hd14, dist_comm v4 v3 ▸ hd34, hd13,
      cf4_segment_conv_aux hpn ht1' ht2' ht1 ht2 he2.symm he1.symm hlt.le⟩

/-! ## Separation Plane and Axial Rotation Lemmas -/

theorem cf4_not_between_estd {v w : V3} (hv : v ∈ ballAnnulus)
    (hw : w ∈ ballAnnulus) (hd : dist v w ≤ 2 * h0) : (0:V3) ∉ segment ℝ v w := by
  obtain ⟨hv2, -⟩ := inBallAnnulus hv
  obtain ⟨hw2, -⟩ := inBallAnnulus hw
  rintro ⟨a, b, ha, hb, hab, hvw⟩
  have ha0 : 0 < a := lt_of_le_of_ne ha fun h => by
    have hb1 : b = 1 := by linarith
    rw [← h, hb1, zero_smul, one_smul, zero_add] at hvw
    rw [hvw, norm_zero] at hw2; norm_num at hw2
  have hb0 : 0 < b := lt_of_le_of_ne hb fun h => by
    have ha1 : a = 1 := by linarith
    rw [← h, ha1, zero_smul, one_smul, add_zero] at hvw
    rw [hvw, norm_zero] at hv2; norm_num at hv2
  have hvw' : v = (-(b / a)) • w := by
    have h1 := congrArg (a⁻¹ • ·) (eq_neg_iff_add_eq_zero.mpr hvw)
    rw [inv_smul_smul₀ ha0.ne', smul_neg, smul_smul, ← div_eq_inv_mul, ← neg_smul] at h1
    exact h1
  have hba : 0 < b / a := div_pos hb0 ha0
  have hnv : ‖v‖ = (b / a) * ‖w‖ := by
    rw [hvw', norm_smul, Real.norm_eq_abs, abs_of_neg (neg_neg_of_pos hba), neg_neg]
  have hd1 : dist v w = ‖v‖ + ‖w‖ := by
    rw [dist_eq_norm, hnv, hvw', show (-(b / a)) • w - w = (-(b / a + 1)) • w by module,
      norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), neg_neg, add_mul, one_mul]
  linarith [two_h0]

theorem cf4_zero_not_between {v w : V3} (h0 : (0:V3) ∉ segment ℝ v w) :
    v ≠ 0 ∧ w ≠ 0 ∧ ∀ a b : ℝ, a < 0 → 0 < b → a • w ≠ b • v := by
  refine ⟨fun he => h0 ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp [he]⟩,
    fun he => h0 ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp [he]⟩,
    fun a b ha hb hab => h0 ?_⟩
  have hc : v = (a / b) • w := by
    have h1 := congrArg (b⁻¹ • ·) hab
    rw [inv_smul_smul₀ hb.ne', smul_smul, ← div_eq_inv_mul] at h1
    exact h1.symm
  have hnab : a / b < 0 := div_neg_of_neg_of_pos ha hb
  have hd : 0 < 1 - a / b := by linarith
  refine ⟨1 / (1 - a / b), -(a / b) / (1 - a / b), div_nonneg zero_le_one hd.le,
    div_nonneg (by linarith) hd.le, by rw [← add_div, ← sub_eq_add_neg, div_self hd.ne'], ?_⟩
  rw [hc, smul_smul, ← add_smul, show 1 / (1 - a / b) * (a / b) + -(a / b) / (1 - a / b) = 0 by
    field_simp [hd.ne']; ring, zero_smul]

theorem cf4_segment_inter_aff_ge_ends {v1 v2 v w n : V3}
    (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (h12 : v1 ≠ v2)
    (h1n : inner ℝ v1 n = 0) (h2n : inner ℝ v2 n = 0)
    (hvn : inner ℝ v n = 0) (hwn : inner ℝ w n ≠ 0)
    (hcross : (segment ℝ v w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) :
    v ∈ affGe {0} ({v1, v2} : Set V3) := by
  obtain ⟨x, ⟨a, b, -, -, hab, hx⟩, hxcone⟩ := hcross
  obtain ⟨t1, t2, -, -, hxc⟩ := (affGe_0_2_char h1 h2 h12 x).1 hxcone
  have hxin : inner ℝ x n = 0 := by
    rw [hxc, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1n, h2n]; ring
  have hbin : b * inner ℝ w n = 0 := by
    rw [← hxin, ← hx, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, mul_zero,
      zero_add]
  have hb0 : b = 0 := (mul_eq_zero.1 hbin).resolve_right hwn
  have hxv : x = v := by rw [← hx, hb0, show a = 1 by linarith, zero_smul, one_smul, add_zero]
  exact hxv ▸ hxcone

theorem cf4_not_collinear_smul {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) :
    v ≠ 0 ∧ w ≠ 0 ∧ ∀ c : ℝ, w ≠ c • v := by
  refine ⟨fun he => h (by
      rw [show insert (0 : V3) ({v, w} : Set V3) = {0, w} by rw [he]; ext; simp]
      exact collinear_pair ℝ 0 w),
    fun he => h (by
      rw [show insert (0 : V3) ({v, w} : Set V3) = {0, v} by rw [he]; ext; simp; tauto]
      exact collinear_pair ℝ 0 v),
    fun c hc => h (by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      exact ⟨0, v, fun x hx => by
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨c, by simp [hc]⟩⟩)⟩

theorem cf4_linearIndependent_pair {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) : LinearIndependent ℝ ![v, w] := by
  obtain ⟨hv0, -, hc⟩ := cf4_not_collinear_smul h
  exact (LinearIndependent.pair_iff' hv0).2 fun a ha => hc a ha.symm

theorem cf4_repr_unique {v w x : V3} (hindep : LinearIndependent ℝ ![v, w])
    {a b a' b' : ℝ} (h1 : a • v + b • w = x) (h2 : a' • v + b' • w = x) :
    a = a' ∧ b = b' := by
  have h3 : (a - a') • v + (b - b') • w = 0 := by
    rw [show (a - a') • v + (b - b') • w = (a • v + b • w) - (a' • v + b' • w) by module,
      h1, h2, sub_self]
  have h4 := LinearIndependent.pair_iff.1 hindep (a - a') (b - b') h3
  exact ⟨sub_eq_zero.mp h4.1, sub_eq_zero.mp h4.2⟩

theorem cf4_cone_mono {a b v w : V3} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w)
    (hv : v ∈ affGe {0} ({a, b} : Set V3)) (hw : w ∈ affGe {0} ({a, b} : Set V3)) :
    affGe {0} ({v, w} : Set V3) ⊆ affGe {0} ({a, b} : Set V3) := by
  obtain ⟨t1, t2, ht1, ht2, hv'⟩ := (affGe_0_2_char ha hb hab v).1 hv
  obtain ⟨t3, t4, ht3, ht4, hw'⟩ := (affGe_0_2_char ha hb hab w).1 hw
  intro y hy
  obtain ⟨s1, s2, hs1, hs2, hy'⟩ := (affGe_0_2_char hv0 hw0 hvw y).1 hy
  exact (affGe_0_2_char ha hb hab y).2
    ⟨s1 * t1 + s2 * t3, s1 * t2 + s2 * t4, by positivity, by positivity, by rw [hy', hv', hw'];
      module⟩

theorem cf4_segment_mem_cone {v w x : V3} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hx : x ∈ segment ℝ v w) : x ∈ affGe {0} ({v, w} : Set V3) := by
  obtain ⟨a, b, ha, hb, -, hx'⟩ := hx
  exact (affGe_0_2_char hv hw hvw x).2 ⟨a, b, ha, hb, hx'.symm⟩

def cf4Cross (v w : V3) : V3 :=
  (WithLp.toLp 2 (crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)) : V3)

theorem cf4Cross_dot_left (v w : V3) : inner ℝ v (cf4Cross v w) = 0 := by
  rw [cf4Cross, inner_eq_dot, dot_toLp]; exact dot_self_cross _ _

theorem cf4Cross_dot_right (v w : V3) : inner ℝ w (cf4Cross v w) = 0 := by
  rw [cf4Cross, inner_eq_dot, dot_toLp]; exact dot_cross_self _ _

theorem cf4Cross_ne_zero {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) : cf4Cross v w ≠ 0 := by
  have hindep : LinearIndependent ℝ ![(v : Fin 3 → ℝ), (w : Fin 3 → ℝ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    exact LinearIndependent.pair_iff.1 (cf4_linearIndependent_pair h) s t
      (WithLp.ofLp_injective 2 (by simpa using hst))
  intro hzero
  have hcne := (crossProduct_ne_zero_iff_linearIndependent (v := (v : Fin 3 → ℝ))
    (w := (w : Fin 3 → ℝ))).mpr hindep
  exact hcne (by simpa [cf4Cross] using congrArg WithLp.ofLp hzero)

theorem cf4_plane_repr {v2 v4 n x : V3}
    (hindep : LinearIndependent ℝ ![v2, v4]) (hn : n ≠ 0)
    (h2n : inner ℝ v2 n = 0) (h4n : inner ℝ v4 n = 0)
    (hxn : inner ℝ x n = 0) : ∃ a b : ℝ, x = a • v2 + b • v4 := by
  set K := Submodule.span ℝ ({v2, v4} : Set V3)
  have hKrank : Module.finrank ℝ K = 2 := by
    have hKeq : Submodule.span ℝ (Set.range ![v2, v4]) = K := by
      congr 1; simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
    rw [← hKeq, finrank_span_eq_card hindep]
    norm_num
  have hnK : n ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, h4n]; ring
  have hOrank : Module.finrank ℝ Kᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (E := V3) K
    rw [hKrank, finrank_euclideanSpace_fin] at this; omega
  have hKsp : Submodule.span ℝ {n} = Kᗮ :=
    Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem]; exact hnK)
      (by rw [hOrank, finrank_span_singleton hn])
  have hxJ : x ∈ Kᗮᗮ := by
    rw [← hKsp, Submodule.mem_orthogonal]
    intro y hy; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [real_inner_smul_left, real_inner_comm x n, hxn, mul_zero]
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_pair] at hxJ
  obtain ⟨a, b, hab⟩ := hxJ
  exact ⟨a, b, hab.symm⟩

theorem cf4_norm_sq_sub (x y : V3) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y

private theorem cf4_orth_pair_norm_sq {a b : V3} (hab : inner ℝ a b = 0) (c s : ℝ) :
    ‖c • a + s • b‖ ^ 2 = c ^ 2 * ‖a‖ ^ 2 + s ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hab, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private theorem cf4_orth_pair_norm {a b : V3} (hab : inner ℝ a b = 0) (hn : ‖b‖ = ‖a‖)
    (c s : ℝ) (hpy : s ^ 2 + c ^ 2 = 1) : ‖c • a + s • b‖ = ‖a‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    rw [cf4_orth_pair_norm_sq hab, hn]; linear_combination ‖a‖ ^ 2 * hpy)

theorem cf4_rotation_dist_decrease {v w u : V3} (hv : v ≠ 0) (hw : w ≠ 0)
    (hcone : u ∈ affGe {0} ({v, w} : Set V3)) (hnorm : ‖u‖ = ‖v‖) :
    dist u w ≤ dist v w := by
  rcases eq_or_ne v w with rfl | hwv
  · rw [Set.pair_eq_singleton] at hcone
    obtain ⟨t, ht0, hu'⟩ := (affGe_0_1_char v u).1 hcone
    rw [hu', norm_smul, Real.norm_of_nonneg ht0] at hnorm
    have ht1 : t = 1 := mul_right_cancel₀ (norm_pos_iff.2 hv).ne' (by linarith)
    rw [hu', ht1, one_smul]
  · obtain ⟨t1, t2, ht1, ht2, hu⟩ := (affGe_0_2_char hv hw hwv u).1 hcone
    set c := inner ℝ v w
    set d := ‖w‖ ^ 2
    set e := ‖v‖ ^ 2
    have hg : inner ℝ u w = t1 * c + t2 * d := by
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hA : t2 ^ 2 * d + 2 * t1 * t2 * c + t1 ^ 2 * e = e := by
      have h4 : ‖u‖ ^ 2 = t1 ^ 2 * e + 2 * t1 * t2 * c + t2 ^ 2 * d := by
        rw [hu, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht1,
          Real.norm_of_nonneg ht2, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hnorm] at h4; linarith
    have hid : inner ℝ u w ^ 2 - c ^ 2 = (1 - t1 ^ 2) * (e * d - c ^ 2) := by
      rw [hg]; linear_combination d * hA
    have hcs : 0 ≤ e * d - c ^ 2 := by
      have habs := abs_real_inner_le_norm v w
      have hsq := pow_le_pow_left₀ (abs_nonneg c) habs 2
      rw [sq_abs, mul_pow] at hsq; linarith
    have hge : c ≤ inner ℝ u w := by
      rcases le_or_gt t1 1 with hle1 | hgt1
      · have hgd : 0 ≤ inner ℝ u w ^ 2 - c ^ 2 := by
          rw [hid]; exact mul_nonneg (by nlinarith only [ht1, hle1]) hcs
        rcases le_or_gt c 0 with hc0 | hc0
        · have hd0 : 0 ≤ d := by simp only [d]; exact sq_nonneg ‖w‖
          nlinarith only [hg, ht1, ht2, hle1, hc0, hd0, hgd]
        · have hd0 : 0 ≤ d := by simp only [d]; exact sq_nonneg ‖w‖
          exact (sq_le_sq₀ hc0.le (by nlinarith only [hg, ht1, ht2, hc0, hd0])).mp (by linarith only
            [hgd])
      · have hgd2 : inner ℝ u w ^ 2 - c ^ 2 ≤ 0 := by
          rw [hid]; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hgt1]) hcs
        rcases le_or_gt c 0 with hc0 | hc0
        · by_contra hcon; nlinarith only [hcon, hc0, hgd2]
        · have hd0 : 0 ≤ d := by simp only [d]; exact sq_nonneg ‖w‖
          nlinarith only [hg, ht1, ht2, hgt1, hc0, hd0]
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hnorm]
    linarith

private theorem cf4_aff_ge_eq_smul {v w : V3} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    {c : ℝ} (hvcw : v ≠ c • w) (hc : 0 < c) :
    affGe {0} ({v, c • w} : Set V3) = affGe {0} ({v, w} : Set V3) := by
  ext y
  rw [affGe_0_2_char hv hw hvw y, affGe_0_2_char hv (smul_ne_zero hc.ne' hw) hvcw y]
  exact ⟨fun ⟨t1, t2, ht1, ht2, h⟩ => ⟨t1, t2 * c, ht1, mul_nonneg ht2 hc.le, by rw [h, smul_smul]⟩,
    fun ⟨t1, t2, ht1, ht2, h⟩ => ⟨t1, t2 / c, ht1, div_nonneg ht2 hc.le, by rw [h, smul_smul];
      field_simp⟩⟩

theorem cf4_rotation_lemma {v u : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v, u} : Set V3))) (hnorm : ‖v‖ = ‖u‖) :
    ∃ f : ℝ → V3, f 0 = v ∧ f 1 = u ∧ (∀ t, ‖f t‖ = ‖v‖) ∧
      (∀ t ∈ Set.Icc 0 1, f t ∈ affGe {0} ({v, u} : Set V3)) ∧ Continuous f := by
  obtain ⟨hv0, hu0, hnc⟩ := cf4_not_collinear_smul hcol
  have hvu : v ≠ u := fun he => hnc 1 (by rw [he, one_smul])
  set φ : ℝ := InnerProductGeometry.angle v u
  have hφ0 : 0 ≤ φ := InnerProductGeometry.angle_nonneg v u
  have hφpi : φ ≤ Real.pi := InnerProductGeometry.angle_le_pi v u
  have hφpos : 0 < φ := lt_of_le_of_ne hφ0 fun h =>
    hnc _ ((InnerProductGeometry.angle_eq_zero_iff.mp h.symm).2.choose_spec.2)
  have hφlt : φ < Real.pi := lt_of_le_of_ne hφpi fun h =>
    hnc _ ((InnerProductGeometry.angle_eq_pi_iff.mp h).2.choose_spec.2)
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφpos hφlt
  have hinn : inner ℝ v u = Real.cos φ * ‖v‖ ^ 2 := by
    have hcos : Real.cos φ = inner ℝ v u / (‖v‖ * ‖u‖) := InnerProductGeometry.cos_angle v u
    rw [hcos, ← hnorm]; field_simp [norm_ne_zero_iff.mpr hv0]
  set e : V3 := (Real.sin φ)⁻¹ • (u - Real.cos φ • v)
  have hev : inner ℝ v e = 0 := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hinn,
      real_inner_self_eq_norm_sq]; ring
  have hen : ‖e‖ = ‖v‖ := by
    have h2 : ‖u - Real.cos φ • v‖ ^ 2 = (Real.sin φ * ‖v‖) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm v u, hinn, ← hnorm]
      linear_combination -‖v‖ ^ 2 * Real.sin_sq φ
    have h3 : ‖u - Real.cos φ • v‖ = Real.sin φ * ‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hsin.le (norm_nonneg _))).1 h2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsin.le), h3, inv_mul_cancel_left₀ hsin.ne']
  have hsfe : Real.sin φ • e = u - Real.cos φ • v := smul_inv_smul₀ hsin.ne' _
  refine ⟨fun t => Real.cos (φ * t) • v + Real.sin (φ * t) • e, by simp,
    by simp [hsfe], fun t => cf4_orth_pair_norm hev hen _ _ (Real.sin_sq_add_cos_sq _),
    fun t ht => ?_, by fun_prop⟩
  have hsinφt : 0 ≤ Real.sin (φ * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hφ0 ht.1) (by nlinarith only [hφ0, hφpi, ht.2])
  have hsin2 : 0 ≤ Real.sin (φ - φ * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [hφ0, ht.2]) (by nlinarith only [hφ0,
      hφpi, ht.1])
  refine (affGe_0_2_char hv0 hu0 hvu _).2
    ⟨(Real.sin φ)⁻¹ * Real.sin (φ - φ * t), (Real.sin φ)⁻¹ * Real.sin (φ * t),
      mul_nonneg (inv_nonneg.2 hsin.le) hsin2, mul_nonneg (inv_nonneg.2 hsin.le) hsinφt, ?_⟩
  dsimp only
  have hsplit : Real.sin (φ * t) • e = ((Real.sin φ)⁻¹ * Real.sin (φ * t)) • (u - Real.cos φ • v) :=
    by
    simp only [e, smul_smul, mul_comm]
  rw [hsplit, smul_sub, smul_smul, Real.sin_sub, mul_sub, inv_mul_cancel_left₀ hsin.ne']
  module

theorem cf4_collinear_smul {a b : V3} (ha : a ≠ 0)
    (h : Collinear ℝ (insert (0:V3) ({a, b} : Set V3))) : ∃ c : ℝ, b = c • a := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, z, hall⟩ := h
  obtain ⟨r₀, hr₀⟩ := hall 0 (by simp)
  obtain ⟨r₁, hr₁⟩ := hall a (by simp)
  obtain ⟨r₂, hr₂⟩ := hall b (by simp)
  simp only [vadd_eq_add] at hr₀ hr₁ hr₂
  have h4 : p₀ = -(r₀ • z) := eq_neg_of_add_eq_zero_right hr₀.symm
  have hna : a = (r₁ - r₀) • z := by rw [hr₁, h4]; module
  have hz0 : r₁ - r₀ ≠ 0 := fun he => ha (by rw [hna, he, zero_smul])
  refine ⟨(r₂ - r₀) / (r₁ - r₀), ?_⟩
  rw [hr₂, h4, hna, smul_smul, div_mul_cancel₀ _ hz0]; module

private theorem cf4_not_collinear_mk {a b : V3} (ha : a ≠ 0)
    (hc : ∀ c : ℝ, b ≠ c • a) : ¬ Collinear ℝ (insert (0:V3) ({a, b} : Set V3)) :=
  fun h => let ⟨c, hbc⟩ := cf4_collinear_smul ha h; hc c hbc

theorem cf4_rotation_family_special {v w n : V3} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvn : inner ℝ v n = 0) (hwn : inner ℝ w n = 0) :
    ∃ f : ℝ → V3, Continuous f ∧ f 0 = v ∧ f 1 = (‖v‖ / ‖w‖) • w ∧
      (∀ t, ‖f t‖ = ‖v‖ ∧ inner ℝ (f t) n = 0) ∧
      (∀ t ∈ Set.Icc 0 1, dist (f t) w ≤ dist v w) ∧
      (¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3)) →
        ∀ t ∈ Set.Icc 0 1, f t ∈ affGe {0} ({v, w} : Set V3)) := by
  by_cases hcol : Collinear ℝ (insert (0:V3) ({v, w} : Set V3))
  · obtain ⟨c, hwc⟩ := cf4_collinear_smul hv hcol
    have hc0 : c ≠ 0 := fun h => hw (by simp [hwc, h])
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · obtain ⟨p, hpcol, hpinn⟩ : ∃ p : V3,
          ¬ Collinear ℝ (insert (0:V3) ({v, p} : Set V3)) ∧ inner ℝ n (cf4Cross v p) = 0 := by
        by_cases hn0 : n = 0
        · have hsp : Submodule.span ℝ ({v} : Set V3) ≠ ⊤ := fun htop => by
            have := finrank_span_singleton (K := ℝ) hv
            rw [htop, finrank_top, finrank_euclideanSpace_fin] at this; norm_num at this
          obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top _ hsp
          exact ⟨x, cf4_not_collinear_mk hv fun k hk => hx (Submodule.mem_span_singleton.2 ⟨k,
            hk.symm⟩),
            by simp [hn0]⟩
        · refine ⟨n, cf4_not_collinear_mk hv fun k hk => ?_, cf4Cross_dot_right v n⟩
          rw [hk, real_inner_smul_right, real_inner_self_eq_norm_sq] at hvn
          have hk0 : k = 0 := (mul_eq_zero.1 hvn).resolve_right (pow_pos (norm_pos_iff.2 hv) 2).ne'
          exact hn0 (by simp [hk, hk0])
      have hcz : cf4Cross v p ≠ 0 := cf4Cross_ne_zero hpcol
      set e : V3 := (‖v‖ / ‖cf4Cross v p‖) • cf4Cross v p
      have hev : inner ℝ v e = 0 := by rw [real_inner_smul_right, cf4Cross_dot_left, mul_zero]
      have hen : ‖e‖ = ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hcz)]
      have heinn : inner ℝ e n = 0 := by
        rw [real_inner_smul_left, real_inner_comm n (cf4Cross v p), hpinn, mul_zero]
      refine ⟨fun t => Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e,
        by fun_prop, by simp, ?_, ?_, ?_, fun hfalse => (hfalse hcol).elim⟩
      · dsimp only
        have hwn2 : ‖w‖ = -c * ‖v‖ := by rw [hwc, norm_smul, Real.norm_eq_abs, abs_of_neg hc]
        rw [mul_one, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, hwn2, hwc, smul_smul]
        congr 1; field_simp [norm_ne_zero_iff.2 hv, hc.ne]
      · intro t
        refine ⟨cf4_orth_pair_norm hev hen _ _ (Real.sin_sq_add_cos_sq _), ?_⟩
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, heinn]; ring
      · intro t _
        refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
        have hfw : Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e - w =
            (Real.cos (Real.pi * t) - c) • v + Real.sin (Real.pi * t) • e := by rw [hwc]; module
        rw [dist_eq_norm, dist_eq_norm, hfw, cf4_orth_pair_norm_sq hev, hen,
          hwc, show v - c • v = (1 - c) • v by module, norm_smul, Real.norm_of_nonneg (by linarith),
            mul_pow]
        have hineq : (Real.cos (Real.pi * t) - c) ^ 2 + Real.sin (Real.pi * t) ^ 2 ≤ (1 - c) ^ 2 :=
          by
          nlinarith only [hc, Real.cos_le_one (Real.pi * t), Real.sin_sq_add_cos_sq (Real.pi * t)]
        nlinarith only [hineq, sq_nonneg ‖v‖]
    · have hwn2 : ‖w‖ = c * ‖v‖ := by rw [hwc, norm_smul, Real.norm_of_nonneg hc.le]
      refine ⟨fun _ => v, continuous_const, rfl, ?_, fun _ => ⟨rfl, hvn⟩, fun _ _ => le_rfl,
        fun hfalse => (hfalse hcol).elim⟩
      rw [hwn2, hwc, smul_smul, show ‖v‖ / (c * ‖v‖) * c = 1 by field_simp [norm_ne_zero_iff.2 hv,
        hc.ne], one_smul]
  · obtain ⟨-, -, hnc⟩ := cf4_not_collinear_smul hcol
    have hcpos : 0 < ‖v‖ / ‖w‖ := div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hw)
    have hvw : v ≠ w := fun he => hnc 1 (by rw [he, one_smul])
    have hncu : ¬ Collinear ℝ (insert (0:V3) ({v, (‖v‖ / ‖w‖) • w} : Set V3)) :=
      cf4_not_collinear_mk hv fun k hk => hnc (k / (‖v‖ / ‖w‖)) <| by
        have h2 := congrArg ((‖v‖ / ‖w‖)⁻¹ • ·) hk
        rw [inv_smul_smul₀ hcpos.ne', smul_smul, ← div_eq_inv_mul] at h2; exact h2
    have hnormu : ‖v‖ = ‖(‖v‖ / ‖w‖) • w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hcpos.le, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
    obtain ⟨f, hf0, hf1, hfnorm, hfcone, hfcont⟩ := cf4_rotation_lemma hncu hnormu
    have hconeeq : affGe {0} ({v, (‖v‖ / ‖w‖) • w} : Set V3) = affGe {0} ({v, w} : Set V3) :=
      cf4_aff_ge_eq_smul hv hw hvw (fun he => hnc (‖v‖ / ‖w‖)⁻¹ (by
        have h2 := congrArg ((‖v‖ / ‖w‖)⁻¹ • ·) he; rw [inv_smul_smul₀ hcpos.ne'] at h2; exact
          h2.symm)) hcpos
    refine ⟨fun t => f (min (max t 0) 1), hfcont.comp (by fun_prop), by simpa using hf0,
      by simpa using hf1, ?_, ?_, ?_⟩
    · intro t
      dsimp only
      have hcl01 : min (max t 0) (1 : ℝ) ∈ Set.Icc 0 1 := ⟨le_min (le_max_right _ _) zero_le_one,
        min_le_right _ _⟩
      obtain ⟨a, b, -, -, hfab⟩ := (affGe_0_2_char hv hw hvw _).1 (hconeeq ▸ hfcone _ hcl01)
      exact ⟨hfnorm _, by rw [hfab, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn,
        hwn]; ring⟩
    · intro t ht
      dsimp only
      rw [max_eq_left ht.1, min_eq_left ht.2]
      exact cf4_rotation_dist_decrease hv hw (hconeeq ▸ hfcone t ht) (hfnorm t)
    · intro _ t ht
      dsimp only
      rw [max_eq_left ht.1, min_eq_left ht.2]
      exact hconeeq ▸ hfcone t ht

theorem cf4_rotation_about_axis {d v w : V3} (hd : d ≠ 0)
    (hvw : v - (inner ℝ v d / ‖d‖ ^ 2) • d ≠ 0)
    (hww : w - (inner ℝ w d / ‖d‖ ^ 2) • d ≠ 0) :
    ∃ f : ℝ → V3, ∃ a b : ℝ, 0 < a ∧ Continuous f ∧ f 0 = v ∧
      f 1 = a • w + b • d ∧
      (∀ t c : ℝ, dist (f t) (c • d) = dist v (c • d)) ∧
      (∀ t ∈ Set.Icc 0 1, dist (f t) w ≤ dist v w) := by
  have hd2 : ‖d‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.2 hd) 2).ne'
  set lam := inner ℝ v d / ‖d‖ ^ 2
  set mu := inner ℝ w d / ‖d‖ ^ 2
  set pv : V3 := v - lam • d
  set pw : V3 := w - mu • d
  have hpvadd : pv + lam • d = v := sub_add_cancel v _
  have hpwadd : pw + mu • d = w := sub_add_cancel w _
  have hpvd : inner ℝ pv d = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hd2,
      sub_self]
  have hpwd : inner ℝ pw d = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hd2,
      sub_self]
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdist, -⟩ :=
    cf4_rotation_family_special hvw hww hpvd hpwd
  have hpyth : ∀ {u : V3} (k : ℝ), inner ℝ u d = 0 → ‖u + k • d‖ ^ 2 = ‖u‖ ^ 2 + k ^ 2 * ‖d‖ ^ 2 :=
    fun k hu => by simpa using cf4_orth_pair_norm_sq hu 1 k
  refine ⟨fun t => g t + lam • d, ‖pv‖ / ‖pw‖, lam - (‖pv‖ / ‖pw‖) * mu,
    div_pos (norm_pos_iff.2 hvw) (norm_pos_iff.2 hww), by fun_prop,
    by dsimp only; rw [hg0, hpvadd], ?_, ?_, ?_⟩
  · dsimp only; rw [hg1, ← hpwadd]; module
  · intro t c
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_eq_norm, dist_eq_norm, show g t + lam • d - c • d = g t + (lam - c) • d by module,
      show v - c • d = pv + (lam - c) • d by rw [← hpvadd]; module,
      hpyth _ (hgprop t).2, hpyth _ hpvd, (hgprop t).1]
  · intro t ht
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm,
      show g t + lam • d - w = (g t - pw) + (lam - mu) • d by rw [← hpwadd]; module,
      show v - w = (pv - pw) + (lam - mu) • d by rw [← hpvadd, ← hpwadd]; module,
      hpyth _ (by rw [inner_sub_left, (hgprop t).2, hpwd, sub_self]),
      hpyth _ (by rw [inner_sub_left, hpvd, hpwd, sub_self])]
    have hle : ‖g t - pw‖ ^ 2 ≤ ‖pv - pw‖ ^ 2 := by
      have := hgdist t ht; rw [dist_eq_norm, dist_eq_norm] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    linarith

end Kepler.Text.ContraFanDeep
end

/-! ### Section: `ContinuousCross` -/
section
/-!
# Kepler.Text.Fan.ContraFan.ContinuousCross

Continuous crossing invariants for `LEMMA_4_POINTS_FINAL`: segment–cone
intersection transfer (`cf4_aff_ge_inter_segments`), affine-span and IVT
hitting lemmas, and `cf4_continuous_lemma_aff_ge`.
-/


open Kepler.Geom Kepler.Text Kepler.Text.ContraFan Set Metric Classical

namespace Kepler.Text.ContraFanDeep

private theorem cf4_affSpan3_char (v1 v2 z : V3) :
    z ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) ↔
      ∃ a b : ℝ, z = a • v1 + b • v2 := by
  have hvs : vectorSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) = Submodule.span ℝ ({v1, v2} : Set V3)
    := by
    rw [vectorSpan_eq_span_vsub_set_right (k := ℝ) (Set.mem_insert (0 : V3) _)]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨w, rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rintro w (rfl | rfl)
      · exact ⟨w, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨w, Or.inr (Or.inr rfl), by simp⟩
  constructor
  · intro hz
    have hdir : z -ᵥ (0 : V3) ∈ (affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3))).direction :=
      AffineSubspace.vsub_mem_direction hz (mem_affineSpan ℝ (Set.mem_insert _ _))
    rw [direction_affineSpan, hvs, Submodule.mem_span_pair] at hdir
    obtain ⟨a, b, hab⟩ := hdir
    exact ⟨a, b, by simpa using hab.symm⟩
  · rintro ⟨a, b, rfl⟩
    have hmem : a • v1 + b • v2 ∈ (affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3))).direction := by
      rw [direction_affineSpan, hvs]; exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    simpa using AffineSubspace.vadd_mem_of_mem_direction hmem (mem_affineSpan ℝ (Set.mem_insert (0 :
      V3) _))

theorem cf4_aff_ge_inter_segments {v w u p : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v, u} : Set V3)))
    (hp : p ∈ affGe {0} ({v, u} : Set V3))
    (hcross : (segment ℝ v w ∩ affGe {0} ({u} : Set V3)).Nonempty) :
    (segment ℝ p w ∩ affGe {0} ({u} : Set V3)).Nonempty := by
  obtain ⟨hv0, hu0, hnc⟩ := cf4_not_collinear_smul hcol
  have hvu : v ≠ u := fun he => hnc 1 (by rw [he, one_smul])
  obtain ⟨x, ⟨c1, c2, hc1, hc2, hc12, hx⟩, hxu⟩ := hcross
  obtain ⟨t, ht, hxt⟩ := (affGe_0_1_char u x).1 hxu
  obtain ⟨a, b, ha, hb, hpab⟩ := (affGe_0_2_char hv0 hu0 hvu p).1 hp
  rcases lt_or_eq_of_le (by linarith : c2 ≤ 1) with hc21 | rfl
  · have hd0 : 0 < (1 - c2) + a * c2 := by nlinarith only [hc2, hc21, ha]
    have hkey : (1 - c2) • p + (a * c2) • w = (a * t + b * (1 - c2)) • u := by
      have hva : ((1 - c2) * a) • v + (a * c2) • w = (a * t) • u := by
        rw [show ((1 - c2) * a) • v + (a * c2) • w = a • (c1 • v + c2 • w) by
          rw [show c1 = 1 - c2 by linarith]; module, hx, hxt, smul_smul]
      rw [hpab, smul_add, smul_smul, smul_smul, add_right_comm, hva]; module
    refine ⟨(1 - c2 + a * c2)⁻¹ • ((1 - c2) • p + (a * c2) • w),
      ⟨(1 - c2) * (1 - c2 + a * c2)⁻¹, (a * c2) * (1 - c2 + a * c2)⁻¹,
        by positivity, by positivity, by rw [← add_mul, mul_inv_cancel₀ hd0.ne'], by module⟩,
      (affGe_0_1_char u _).2 ⟨(1 - c2 + a * c2)⁻¹ * (a * t + b * (1 - c2)),
        by positivity, by rw [hkey, smul_smul]⟩⟩
  · have hxw : w = x := by rw [← hx, show c1 = 0 by linarith, zero_smul, one_smul, zero_add]
    exact ⟨w, ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩,
      (affGe_0_1_char u w).2 ⟨t, ht, hxw.trans hxt⟩⟩

theorem cf4_continuous_intersection_point {v1 v2 w n : V3} (f : ℝ → V3) (t1 : ℝ)
    (_ht1 : 0 ≤ t1)
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hf : ContinuousOn f (Set.Icc 0 t1))
    (h1n : inner ℝ v1 n = 0) (h2n : inner ℝ v2 n = 0) (hwn : 0 < inner ℝ w n)
    (hfn : ∀ t ∈ Set.Icc 0 t1, inner ℝ (f t) n ≤ 0) :
    ∃ α β : ℝ → ℝ, (ContinuousOn α (Set.Icc 0 t1) ∧ ContinuousOn β (Set.Icc 0 t1)) ∧
      ∀ t ∈ Set.Icc 0 t1,
        segment ℝ (f t) w ∩ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3))
          = {α t • v1 + β t • v2} := by
  obtain ⟨hv10, -, hnc⟩ := cf4_not_collinear_smul hcol
  have hindep : LinearIndependent ℝ ![v1, v2] := cf4_linearIndependent_pair hcol
  have hn0 : n ≠ 0 := fun h => by rw [h, inner_zero_right] at hwn; norm_num at hwn
  have habs : |inner ℝ v1 v2| < ‖v1‖ * ‖v2‖ := by
    refine lt_of_le_of_ne (abs_real_inner_le_norm v1 v2) fun heq => ?_
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ ‖v1‖ * ‖v2‖)).1 heq with hsgn | hsgn
    · have h2 := congrArg (‖v1‖⁻¹ • ·) ((inner_eq_norm_mul_iff_real (x := v1) (y := v2)).1 hsgn)
      rw [inv_smul_smul₀ (norm_pos_iff.2 hv10).ne', smul_smul] at h2
      exact hnc (‖v1‖⁻¹ * ‖v2‖) h2.symm
    · have h2 := congrArg (‖v1‖⁻¹ • ·) ((inner_eq_norm_mul_iff_real (x := v1) (y := -v2)).1
        (by rw [inner_neg_right, norm_neg, hsgn]; ring))
      rw [norm_neg, inv_smul_smul₀ (norm_pos_iff.2 hv10).ne', smul_smul] at h2
      exact hnc (-(‖v1‖⁻¹ * ‖v2‖)) (by rw [neg_smul, h2, neg_neg])
  set hG : ℝ := inner ℝ v1 v1 * inner ℝ v2 v2 - inner ℝ v1 v2 * inner ℝ v1 v2
  have hGpos : 0 < hG := by
    have hsq : inner ℝ v1 v2 ^ 2 < (‖v1‖ * ‖v2‖) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq₀ (abs_nonneg _) (by positivity) |>.mpr habs
    rw [show hG = ‖v1‖ ^ 2 * ‖v2‖ ^ 2 - inner ℝ v1 v2 ^ 2 by
      simp only [hG, real_inner_self_eq_norm_sq]; ring]
    linarith only [hsq, mul_pow ‖v1‖ ‖v2‖ 2]
  let s : ℝ → ℝ := fun t => -inner ℝ (f t) n / (inner ℝ w n - inner ℝ (f t) n)
  let x : ℝ → V3 := fun t => (1 - s t) • f t + s t • w
  let α : ℝ → ℝ := fun t => (inner ℝ (x t) v1 * inner ℝ v2 v2 - inner ℝ (x t) v2 * inner ℝ v1 v2) /
    hG
  let β : ℝ → ℝ := fun t => (inner ℝ v1 v1 * inner ℝ (x t) v2 - inner ℝ v1 v2 * inner ℝ (x t) v1) /
    hG
  have hsc : ContinuousOn s (Set.Icc 0 t1) :=
    (hf.inner continuous_const.continuousOn).neg.div
      (continuous_const.continuousOn.sub (hf.inner continuous_const.continuousOn))
      fun t ht => by linarith [hfn t ht]
  have hxc : ContinuousOn x (Set.Icc 0 t1) :=
    ((continuous_const.continuousOn.sub hsc).smul hf).add (hsc.smul continuous_const.continuousOn)
  refine ⟨α, β, ⟨((hxc.inner continuous_const.continuousOn |>.mul continuous_const.continuousOn).sub
      (hxc.inner continuous_const.continuousOn |>.mul continuous_const.continuousOn)).div_const hG,
    ((continuous_const.continuousOn.mul (hxc.inner continuous_const.continuousOn)).sub
      (continuous_const.continuousOn.mul (hxc.inner continuous_const.continuousOn))).div_const hG⟩,
    fun t ht => ?_⟩
  have hD : 0 < inner ℝ w n - inner ℝ (f t) n := by linarith [hfn t ht]
  have hs0 : 0 ≤ s t := div_nonneg (by linarith [hfn t ht]) hD.le
  have hs1 : s t ≤ 1 := (div_le_iff₀ hD).mpr (by linarith)
  have hxn : inner ℝ (x t) n = 0 := by
    simp only [x, s, inner_add_left, real_inner_smul_left]; field_simp [hD.ne']; ring
  obtain ⟨a0, b0, hxpt⟩ := cf4_plane_repr (v2 := v1) (v4 := v2) hindep hn0 h1n h2n hxn
  have hαeq : α t = a0 := by
    simp only [α, hxpt, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm v1 v2, div_eq_iff hGpos.ne']; simp only [hG]; ring
  have hβeq : β t = b0 := by
    simp only [β, hxpt, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm v1 v2, div_eq_iff hGpos.ne']; simp only [hG]; ring
  have hxat : x t = α t • v1 + β t • v2 := by rw [hαeq, hβeq, hxpt]
  ext z; constructor
  · rintro ⟨⟨σ, τ, -, -, hστ, hz⟩, haff⟩
    obtain ⟨a, b, rfl⟩ := (cf4_affSpan3_char v1 v2 z).1 haff
    have hzn : inner ℝ (a • v1 + b • v2) n = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1n, h2n]; ring
    have hτs : τ = s t := by
      rw [← hz, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        show σ = 1 - τ by linarith] at hzn
      simp only [s]; rw [eq_div_iff hD.ne']; linarith
    have hσs : σ = 1 - s t := by linarith
    rw [Set.mem_singleton_iff, ← hxat, ← hz, hτs, hσs]
  · rintro rfl
    exact ⟨⟨1 - s t, s t, by linarith, hs0, by ring, hxat⟩,
      (cf4_affSpan3_char v1 v2 _).2 ⟨α t, β t, rfl⟩⟩

theorem cf4_mem_affSpan3_of_inner_eq {v1 v2 n x : V3}
    (hindep : LinearIndependent ℝ ![v1, v2]) (hn : n ≠ 0)
    (h1n : inner ℝ v1 n = 0) (h2n : inner ℝ v2 n = 0)
    (hxn : inner ℝ x n = 0) :
    x ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) :=
  (cf4_affSpan3_char v1 v2 x).2 (cf4_plane_repr (v2 := v1) (v4 := v2) hindep hn h1n h2n hxn)

private theorem cf4_ivt_first_hit (g : ℝ → ℝ) (c t1 : ℝ) (ht1 : 0 ≤ t1)
    (hgc : ContinuousOn g (Set.Icc 0 t1)) (h0 : g 0 ≤ c) (h1 : c ≤ g t1) :
    ∃ x, 0 ≤ x ∧ x ≤ t1 ∧ g x = c ∧ ∀ t ∈ Set.Ico 0 x, g t < c := by
  set S : Set ℝ := Set.Icc 0 t1 ∩ g ⁻¹' Set.Ici c
  have hScc : IsClosed S := hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨t1, ⟨ht1, le_rfl⟩, h1⟩
  have hbd : BddBelow S := ⟨0, fun _ hy => hy.1.1⟩
  obtain ⟨⟨⟨hx0, hxt⟩, hxc⟩, xlb⟩ := hScc.isLeast_csInf hne hbd
  refine ⟨sInf S, hx0, hxt, le_antisymm ?_ hxc, fun t ht => ?_⟩
  · by_contra hgt; push Not at hgt
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hx0
      (hgc.mono (Set.Icc_subset_Icc_right hxt)) ⟨h0, hgt.le⟩
    have hyle : sInf S ≤ y := xlb ⟨⟨hy.1, hy.2.trans hxt⟩, hgy.ge⟩
    have hyeq : y = sInf S := le_antisymm hy.2 hyle
    linarith [hyeq ▸ hgy]
  · by_contra hcon; push Not at hcon
    exact not_lt.2 (xlb ⟨⟨ht.1, ht.2.le.trans hxt⟩, hcon⟩) ht.2

theorem cf4_ivt_first_dec (g : ℝ → ℝ) (c t1 : ℝ) (ht1 : 0 ≤ t1)
    (hgc : ContinuousOn g (Set.Icc 0 t1)) (h0 : c ≤ g 0) (h1 : g t1 ≤ c) :
    ∃ x, 0 ≤ x ∧ x ≤ t1 ∧ g x = c ∧ ∀ t ∈ Set.Ico 0 x, c < g t := by
  obtain ⟨x, hx0, hxt, hxc, hlt⟩ :=
    cf4_ivt_first_hit (fun t => -g t) (-c) t1 ht1 hgc.neg (neg_le_neg h0) (neg_le_neg h1)
  exact ⟨x, hx0, hxt, by linarith, fun t ht => by linarith [hlt t ht]⟩

private theorem cf4_in_aff_ge_cases {v1 v2 v w : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hnb : (0:V3) ∉ segment ℝ v w)
    (hv : v ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hw : w ∈ affGe {0} ({v1, v2} : Set V3)) :
    v ∈ affGe {0} ({v1, v2} : Set V3) ∨
      v1 ∈ affGe {0} ({v, w} : Set V3) ∨
      v2 ∈ affGe {0} ({v, w} : Set V3) := by
  obtain ⟨hv10, hv20, hnc⟩ := cf4_not_collinear_smul hcol
  have hv12 : v1 ≠ v2 := fun he => hnc 1 (by rw [he, one_smul])
  obtain ⟨hv0, hw0, hznb⟩ := cf4_zero_not_between hnb
  by_cases hvcone : v ∈ affGe {0} ({v1, v2} : Set V3)
  · exact Or.inl hvcone
  obtain ⟨t1, t2, hveq⟩ := (cf4_affSpan3_char v1 v2 v).1 hv
  have hneg : t1 < 0 ∨ t2 < 0 := by
    by_contra hcon; push Not at hcon
    exact hvcone ((affGe_0_2_char hv10 hv20 hv12 _).2 ⟨t1, t2, hcon.1, hcon.2, hveq⟩)
  obtain ⟨t3, t4, ht3, ht4, hw'⟩ := (affGe_0_2_char hv10 hv20 hv12 w).1 hw
  have hvw : v ≠ w := fun he => hvcone (he ▸ hw)
  rcases eq_or_lt_of_le ht3 with rfl | ht3p
  · have ht4p : 0 < t4 := lt_of_le_of_ne ht4 fun h => hw0 (by simp [hw', ← h])
    exact Or.inr (Or.inr ((affGe_0_2_char hv0 hw0 hvw v2).2
      ⟨0, t4⁻¹, le_rfl, by positivity, by rw [zero_smul, zero_add, hw', zero_smul, zero_add,
        inv_smul_smul₀ ht4p.ne']⟩))
  rcases eq_or_lt_of_le ht4 with rfl | ht4p
  · exact Or.inr (Or.inl ((affGe_0_2_char hv0 hw0 hvw v1).2
      ⟨0, t3⁻¹, le_rfl, by positivity, by rw [zero_smul, zero_add, hw', zero_smul, add_zero,
        inv_smul_smul₀ ht3p.ne']⟩))
  have key1 : t3 • v - t1 • w = (t2 * t3 - t1 * t4) • v2 := by rw [hveq, hw']; module
  have key2 : t2 • w - t4 • v = (t2 * t3 - t1 * t4) • v1 := by rw [hveq, hw']; module
  have hdne : t2 * t3 - t1 * t4 ≠ 0 := fun hh0 => by
    rcases hneg with h1n | h2n
    · exact hznb t1 t3 h1n ht3p (sub_eq_zero.mp (by rw [key1, hh0, zero_smul])).symm
    · exact hznb t2 t4 h2n ht4p (sub_eq_zero.mp (by rw [key2, hh0, zero_smul]))
  rcases lt_or_gt_of_ne hdne with hdpn | hdp
  · have h2n0 : t2 ≤ 0 := hneg.elim (fun h1n => by nlinarith only [hdpn, ht3p, ht4p, h1n]) (fun h2n
    => h2n.le)
    have hd2p : 0 < t1 * t4 - t2 * t3 := by linarith only [hdpn]
    refine Or.inr (Or.inl ((affGe_0_2_char hv0 hw0 hvw v1).2
      ⟨(t1 * t4 - t2 * t3)⁻¹ * t4, (t1 * t4 - t2 * t3)⁻¹ * -t2,
        by positivity, mul_nonneg (inv_nonneg.2 hd2p.le) (neg_nonneg.2 h2n0), ?_⟩))
    have hinv : (t1 * t4 - t2 * t3)⁻¹ • (t4 • v - t2 • w) = v1 := by
      rw [show t4 • v - t2 • w = (t1 * t4 - t2 * t3) • v1 by rw [hveq, hw']; module,
        inv_smul_smul₀ hd2p.ne']
    rw [← hinv]; module
  · have h1n0 : t1 ≤ 0 := hneg.elim (fun h1n => h1n.le) (fun h2n => by nlinarith only [hdp, ht3p,
    ht4p, h2n])
    refine Or.inr (Or.inr ((affGe_0_2_char hv0 hw0 hvw v2).2
      ⟨(t2 * t3 - t1 * t4)⁻¹ * t3, (t2 * t3 - t1 * t4)⁻¹ * -t1,
        by positivity, mul_nonneg (inv_nonneg.2 hdp.le) (neg_nonneg.2 h1n0), ?_⟩))
    have hinv : (t2 * t3 - t1 * t4)⁻¹ • (t3 • v - t1 • w) = v2 := by
      rw [key1, inv_smul_smul₀ hdp.ne']
    rw [← hinv]; module

theorem cf4_segment_intersects_aff_ge {v1 v2 v w : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hnb : (0:V3) ∉ segment ℝ v w)
    (hv : v ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (_hw : w ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hcross : (segment ℝ v w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) :
    v ∈ affGe {0} ({v1, v2} : Set V3) ∨
      v1 ∈ affGe {0} ({v, w} : Set V3) ∨
      v2 ∈ affGe {0} ({v, w} : Set V3) := by
  obtain ⟨hv0, hw0, -⟩ := cf4_zero_not_between hnb
  obtain ⟨p, ⟨u, u', hu, hu', huu, hpeq⟩, hpcone⟩ := hcross
  rcases eq_or_ne v w with rfl | hvw
  · exact Or.inl (by rwa [show v = p by rw [← hpeq, ← add_smul, huu, one_smul]])
  rcases eq_or_lt_of_le hu' with rfl | hu'p
  · exact Or.inl (by rwa [show v = p by rw [← hpeq, show u = 1 by linarith, one_smul, zero_smul,
    add_zero]])
  have hsub : segment ℝ v p ⊆ segment ℝ v w := fun q ⟨s, s', hs, hs', hss, hqeq⟩ =>
    ⟨s + s' * u, s' * u', by positivity, by positivity, by linear_combination hss + s' * huu,
      by rw [← hqeq, ← hpeq]; module⟩
  have hpne : p ≠ 0 := fun he => hnb (he ▸ ⟨u, u', hu, hu', huu, hpeq⟩)
  have hvvp : v ≠ p := fun he => hvw <| by
    have h1 : u' • (w - v) = 0 := by
      rw [smul_sub, show u' • w = p - u • v from eq_sub_of_add_eq' hpeq, ← he,
        show u' = 1 - u by linarith]; module
    exact (sub_eq_zero.mp ((smul_eq_zero.1 h1).resolve_left hu'p.ne')).symm
  have hmono : affGe {0} ({v, p} : Set V3) ⊆ affGe {0} ({v, w} : Set V3) :=
    cf4_cone_mono hv0 hw0 hvw hv0 hpne hvvp
      ((affGe_0_2_char hv0 hw0 hvw v).2 ⟨1, 0, zero_le_one, le_rfl, by simp⟩)
      (cf4_segment_mem_cone hv0 hw0 hvw ⟨u, u', hu, hu', huu, hpeq⟩)
  rcases cf4_in_aff_ge_cases hcol (fun h0 => hnb (hsub h0)) hv hpcone with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hmono h))
  · exact Or.inr (Or.inr (hmono h))

theorem cf4_continuous_lemma_aff_ge {v1 v2 w : V3} (f : ℝ → V3) (h : ℝ) (hh : 0 ≤ h)
    (hf : ContinuousOn f (Set.Icc 0 h))
    (hstart : (segment ℝ (f 0) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty)
    (hnb : ∀ t ∈ Set.Icc 0 h, (0:V3) ∉ segment ℝ (f t) w)
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v1, v2} : Set V3))) :
    (∀ t ∈ Set.Icc 0 h, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) ∨
      (∃ x, 0 ≤ x ∧ x ≤ h ∧
        (∀ t ∈ Set.Icc 0 x, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) ∧
        (f x ∈ affGe {0} ({v1, v2} : Set V3) ∨
          v1 ∈ affGe {0} ({f x, w} : Set V3) ∨
          v2 ∈ affGe {0} ({f x, w} : Set V3))) := by
  obtain ⟨hv10, hv20, hnc⟩ := cf4_not_collinear_smul hcol
  have hv12 : v1 ≠ v2 := fun he => hnc 1 (by rw [he, one_smul])
  have hindep : LinearIndependent ℝ ![v1, v2] := cf4_linearIndependent_pair hcol
  obtain ⟨-, hw0, -⟩ := cf4_zero_not_between (hnb 0 ⟨le_rfl, hh⟩)
  by_cases hall : ∀ t ∈ Set.Icc 0 h, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty
  · exact Or.inl hall
  push Not at hall
  obtain ⟨t1, ht1I, ht1ne⟩ := hall
  have hcne : cf4Cross v1 v2 ≠ 0 := cf4Cross_ne_zero hcol
  obtain ⟨n, hn0, hv1n, hv2n, hf0n⟩ :
      ∃ n : V3, n ≠ 0 ∧ inner ℝ v1 n = 0 ∧ inner ℝ v2 n = 0 ∧ inner ℝ (f 0) n ≤ 0 := by
    rcases le_or_gt (inner ℝ (f 0) (cf4Cross v1 v2)) 0 with hs | hs
    · exact ⟨cf4Cross v1 v2, hcne, cf4Cross_dot_left v1 v2, cf4Cross_dot_right v1 v2, hs⟩
    · exact ⟨-cf4Cross v1 v2, neg_ne_zero.mpr hcne, by simp [cf4Cross_dot_left],
        by simp [cf4Cross_dot_right], by rw [inner_neg_right]; linarith⟩
  have hcone_n : ∀ p ∈ affGe {0} ({v1, v2} : Set V3), inner ℝ p n = 0 := fun p hp => by
    obtain ⟨a, b, -, -, rfl⟩ := (affGe_0_2_char hv10 hv20 hv12 p).1 hp
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv1n, hv2n]; ring
  obtain ⟨p0, ⟨u0, u0', hu00, hu00', hu001, hp0eq⟩, hp0cone⟩ := hstart
  have hDu0 : u0 * inner ℝ (f 0) n + u0' * inner ℝ w n = 0 := by
    have h1 := hcone_n p0 hp0cone
    rwa [← hp0eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
  have hstart0 : ∀ t ∈ Set.Icc (0 : ℝ) 0,
      (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty := fun t ht => by
    rw [le_antisymm ht.2 ht.1]; exact ⟨p0, ⟨u0, u0', hu00, hu00', hu001, hp0eq⟩, hp0cone⟩
  rcases lt_trichotomy (inner ℝ w n) 0 with hwn | hwn | hwn
  · have hu0z : u0' = 0 := le_antisymm (by nlinarith only [hDu0, hu00, hu00', hf0n, hwn]) hu00'
    have hp0f0 : p0 = f 0 := by
      rw [← hp0eq, hu0z, show u0 = 1 by linarith, zero_smul, one_smul, add_zero]
    exact Or.inr ⟨0, le_rfl, hh, hstart0, Or.inl (hp0f0 ▸ hp0cone)⟩
  · have hwcone : w ∉ affGe {0} ({v1, v2} : Set V3) := fun hwc => by
      have : w ∈ segment ℝ (f t1) w ∩ affGe {0} ({v1, v2} : Set V3) :=
        ⟨⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩, hwc⟩
      rw [ht1ne] at this; exact this
    have hu0ne : u0 ≠ 0 := fun hz => hwcone <| by
      rwa [show w = p0 by rw [← hp0eq, hz, show u0' = 1 by linarith, zero_smul, one_smul, zero_add]]
    have hf0n0 : inner ℝ (f 0) n = 0 := by
      rw [hwn, mul_zero, add_zero] at hDu0; exact (mul_eq_zero.1 hDu0).resolve_left hu0ne
    exact Or.inr ⟨0, le_rfl, hh, hstart0, cf4_segment_intersects_aff_ge hcol (hnb 0 ⟨le_rfl, hh⟩)
      (cf4_mem_affSpan3_of_inner_eq hindep hn0 hv1n hv2n hf0n0)
      (cf4_mem_affSpan3_of_inner_eq hindep hn0 hv1n hv2n hwn)
      ⟨p0, ⟨u0, u0', hu00, hu00', hu001, hp0eq⟩, hp0cone⟩⟩
  · obtain ⟨r, hr0, hrh, hrle, hrdisj⟩ :
        ∃ r, 0 ≤ r ∧ r ≤ h ∧ (∀ t ∈ Set.Icc 0 r, inner ℝ (f t) n ≤ 0) ∧
          (((∀ t ∈ Set.Icc 0 r, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) ∧
              f r ∈ affGe {0} ({v1, v2} : Set V3)) ∨
            (∃ t1' ∈ Set.Icc 0 r, segment ℝ (f t1') w ∩ affGe {0} ({v1, v2} : Set V3) = ∅)) := by
      by_cases hle : ∀ t ∈ Set.Icc 0 h, inner ℝ (f t) n ≤ 0
      · exact ⟨h, hh, le_rfl, hle, Or.inr ⟨t1, ht1I, ht1ne⟩⟩
      push Not at hle; obtain ⟨tt, httI, htt⟩ := hle
      obtain ⟨x, hx0, hxt, hxc, hlt⟩ := cf4_ivt_first_hit (fun t => inner ℝ (f t) n) 0 tt httI.1
        ((hf.inner continuous_const.continuousOn).mono (Set.Icc_subset_Icc_right httI.2)) hf0n
          htt.le
      refine ⟨x, hx0, hxt.trans httI.2, fun t ht => by
        rcases eq_or_lt_of_le ht.2 with rfl | htx
        · exact hxc.le
        · exact (hlt t ⟨ht.1, htx⟩).le, ?_⟩
      by_cases hx1 : ∀ t ∈ Set.Icc 0 x, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty
      · refine Or.inl ⟨hx1, ?_⟩
        exact cf4_segment_inter_aff_ge_ends hv10 hv20 hv12 hv1n hv2n hxc hwn.ne' (hx1 x ⟨hx0,
          le_rfl⟩)
      · push Not at hx1; exact Or.inr hx1
    rcases hrdisj with ⟨hrempty, hrcone⟩ | ⟨t1', ht1'I, ht1ne'⟩
    · exact Or.inr ⟨r, hr0, hrh, hrempty, Or.inl hrcone⟩
    obtain ⟨α, β, ⟨hαc, hβc⟩, habpoint⟩ := cf4_continuous_intersection_point f r hr0 hcol
      (hf.mono (Set.Icc_subset_Icc_right hrh)) hv1n hv2n hwn hrle
    have ha1 : ∀ t ∈ Set.Icc 0 r, α t • v1 + β t • v2 ∈ segment ℝ (f t) w := fun t ht => by
      have hmem : α t • v1 + β t • v2 ∈ segment ℝ (f t) w ∩
          affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) := by
        rw [habpoint t ht]; exact Set.mem_singleton _
      exact hmem.1
    have ha3 : ∀ t ∈ Set.Icc 0 r, 0 ≤ α t → 0 ≤ β t →
        (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty := fun t ht ha hb =>
      ⟨α t • v1 + β t • v2, ha1 t ht, (affGe_0_2_char hv10 hv20 hv12 _).2 ⟨α t, β t, ha, hb, rfl⟩⟩
    have ha5 : 0 ≤ min (α 0) (β 0) := by
      have hp0aff : p0 ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) := by
        obtain ⟨s, u, -, -, h⟩ := (affGe_0_2_char hv10 hv20 hv12 p0).1 hp0cone
        exact (cf4_affSpan3_char v1 v2 p0).2 ⟨s, u, h⟩
      have h0 : p0 = α 0 • v1 + β 0 • v2 := by
        have hm : p0 ∈ segment ℝ (f 0) w ∩ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) :=
          ⟨⟨u0, u0', hu00, hu00', hu001, hp0eq⟩, hp0aff⟩
        rwa [habpoint 0 ⟨le_rfl, hr0⟩, Set.mem_singleton_iff] at hm
      obtain ⟨s, u, hs, hu, hrepr⟩ := (affGe_0_2_char hv10 hv20 hv12 p0).1 hp0cone
      obtain ⟨e1, e2⟩ := cf4_repr_unique hindep h0.symm hrepr.symm
      exact le_min (e1 ▸ hs) (e2 ▸ hu)
    have hm1 : min (α t1') (β t1') ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨z, hz⟩ := ha3 t1' ht1'I (lt_min_iff.mp hpos).1.le (lt_min_iff.mp hpos).2.le
      rw [ht1ne'] at hz; exact hz
    obtain ⟨x, hx0, hxt1', hmin0, hminpos⟩ := cf4_ivt_first_dec (fun t => min (α t) (β t)) 0 t1'
      ht1'I.1 ((hαc.inf hβc).mono (Set.Icc_subset_Icc_right ht1'I.2)) ha5 hm1
    have hxr : x ≤ r := hxt1'.trans ht1'I.2
    have hxnn : ∀ t ∈ Set.Icc 0 x, 0 ≤ α t ∧ 0 ≤ β t := fun t ht => by
      have hm : 0 ≤ min (α t) (β t) := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hmin0.ge
        · exact (hminpos t ⟨ht.1, hlt⟩).le
      exact ⟨le_trans hm (min_le_left _ _), le_trans hm (min_le_right _ _)⟩
    have hvfxw : f x ≠ w := fun he => by
      have := hrle x ⟨hx0, hxr⟩; rw [he] at this; linarith
    have hfx0 : f x ≠ 0 := (cf4_zero_not_between (hnb x ⟨hx0, hxr.trans hrh⟩)).1
    have mk_cone : ∀ {v' : V3} {c : ℝ}, 0 ≤ c → c • v' ∈ segment ℝ (f x) w →
        v' ∈ affGe {0} ({f x, w} : Set V3) := fun {v' c} hc hseg => by
      have hcne : c ≠ 0 := fun hz =>
        hnb x ⟨hx0, hxr.trans hrh⟩ (by rw [← zero_smul ℝ v', ← hz]; exact hseg)
      obtain ⟨a, b, ha, hb, -, heq⟩ := hseg
      exact (affGe_0_2_char hfx0 hw0 hvfxw v').2 ⟨c⁻¹ * a, c⁻¹ * b,
        mul_nonneg (inv_nonneg.2 hc) ha, mul_nonneg (inv_nonneg.2 hc) hb, by
          have h2 := congrArg (c⁻¹ • ·) heq
          rw [inv_smul_smul₀ hcne, smul_add, smul_smul, smul_smul] at h2; exact h2.symm⟩
    refine Or.inr ⟨x, hx0, hxr.trans hrh,
      fun t ht => ha3 t ⟨ht.1, ht.2.trans hxr⟩ (hxnn t ht).1 (hxnn t ht).2, ?_⟩
    rcases min_choice (α x) (β x) with hαm | hβm
    · have hα0 : α x = 0 := hαm.symm.trans hmin0
      exact Or.inr (Or.inr (mk_cone (hxnn x ⟨hx0, le_rfl⟩).2
        (by simpa [hα0] using ha1 x ⟨hx0, hxr⟩)))
    · have hβ0 : β x = 0 := hβm.symm.trans hmin0
      exact Or.inr (Or.inl (mk_cone (hxnn x ⟨hx0, le_rfl⟩).1
        (by simpa [hβ0] using ha1 x ⟨hx0, hxr⟩)))

end Kepler.Text.ContraFanDeep
end
