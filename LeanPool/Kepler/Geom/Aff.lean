/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Aff, AzimLemmas
module

public import LeanPool.Kepler.Geom.Azim
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Affine cones in Euclidean three-space

Signed affine combinations formalize the cone predicates used in Flyspeck's
fan and packing arguments.
-/

@[expose] public section

/-! ### Section: `Aff` -/
section
/-!
# Affine Cones and Signed Affine Combinations (`Kepler.Geom.Aff`)

Ports Flyspeck's signed affine hull vocabulary (`lin_combo`, `affsign`, `aff_gt`,
`aff_ge`, `aff_lt`, `aff_le`; HOL Light `Multivariate/flyspeck.ml:685-699`) to
`V3 = EuclideanSpace ℝ (Fin 3)`.

Finiteness of `s ∪ t` is carried as an explicit `Set.Finite` witness in `Affsign`
(avoiding HOL Light's unspecified infinite-sum convention), together with basic
inclusion, monotonicity, and 2-point/3-point half-plane characterizations used by
the fan and packing chapters.
-/

open Classical

namespace Kepler.Geom

variable {s t : Set V3}

/--
HOL `lin_combo V f` (flyspeck.ml:685). Infinite collection HOL is a waste value; take 0 here.
-/
noncomputable def linCombo (S : Set V3) (f : V3 → ℝ) : V3 :=
  if h : S.Finite then ∑ w ∈ h.toFinset, f w • w else 0

/--
HOL `affsign sgn s t v` (flyspeck.ml:688, limited visible version).
-/
def Affsign (sgn : ℝ → Prop) (s t : Set V3) (v : V3) : Prop :=
  ∃ f : V3 → ℝ, ∃ h : (s ∪ t).Finite,
    v = ∑ w ∈ h.toFinset, f w • w ∧
      (∀ w ∈ t, sgn (f w)) ∧
      ∑ w ∈ h.toFinset, f w = 1

/--
HOL `aff_gt = affsign sgn_gt` (cruisely straight cones).
-/
def affGt (s t : Set V3) : Set V3 := {v | Affsign (fun x => 0 < x) s t v}

/-- HOL `aff_ge = affsign sgn_ge`. -/
def affGe (s t : Set V3) : Set V3 := {v | Affsign (fun x => 0 ≤ x) s t v}

/-- HOL `aff_lt = affsign sgn_lt`. -/
def affLt (s t : Set V3) : Set V3 := {v | Affsign (fun x => x < 0) s t v}

/-- HOL `aff_le = affsign sgn_le`. -/
def affLe (s t : Set V3) : Set V3 := {v | Affsign (fun x => x ≤ 0) s t v}

private theorem sum_pair_eq {M : Type*} [AddCommMonoid M] {s : Set V3}
    (hfin : s.Finite) {a b : V3} (hs : s = {a, b}) (hab : a ≠ b) (g : V3 → M) :
    ∑ w ∈ hfin.toFinset, g w = g a + g b := by
  have h2 : hfin.toFinset = ({a, b} : Finset V3) := by
    ext w
    simp [hs]
  rw [h2, Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

private theorem sum_triple_eq {M : Type*} [AddCommMonoid M] {s : Set V3}
    (hfin : s.Finite) {a b c : V3} (hs : s = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : V3 → M) :
    ∑ w ∈ hfin.toFinset, g w = g a + g b + g c := by
  have h3 : hfin.toFinset = ({a, b, c} : Finset V3) := by
    ext w
    simp [hs]
  rw [h3, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

private theorem union_pair_singleton (a b c : V3) :
    ({a, b} ∪ {c} : Set V3) = {a, b, c} := by
  ext w; simp; tauto

private theorem union_singleton_pair (a b c : V3) :
    ({a} ∪ {b, c} : Set V3) = {a, b, c} := by
  ext w; simp; tauto

private theorem union_singleton_singleton (a b : V3) :
    ({a} ∪ {b} : Set V3) = {a, b} := by
  ext w; simp; tauto

/--
HOL AFF_GT_2_1: When three points are different
`y ∈ aff_gt {v0,v1} {x} ↔ ∃ c>0, ∃ h, y - v0 = c•(x - v0) + h•(v1 - v0)`.
-/
theorem affGt_pair_iff {v0 v1 x y : V3} (hv0v1 : v0 ≠ v1) (hx0 : x ≠ v0)
    (hx1 : x ≠ v1) :
    y ∈ affGt {v0, v1} {x} ↔
      ∃ c : ℝ, 0 < c ∧ ∃ h : ℝ, y - v0 = c • (x - v0) + h • (v1 - v0) := by
  have hfin : ({v0, v1} ∪ {x} : Set V3).Finite :=
    ((Set.finite_singleton v1).insert v0).union (Set.finite_singleton x)
  constructor
  · rintro ⟨f, hfin', hsum, hpos, hone⟩
    rw [sum_triple_eq hfin' (union_pair_singleton v0 v1 x) hv0v1 hx0.symm hx1.symm
      (fun w => f w • w)] at hsum
    rw [sum_triple_eq hfin' (union_pair_singleton v0 v1 x) hv0v1 hx0.symm hx1.symm f] at hone
    have hf0 : f v0 = 1 - f v1 - f x := by linarith
    refine ⟨f x, hpos x (Set.mem_singleton x), f v1, ?_⟩
    rw [hsum, hf0]
    module
  · rintro ⟨c, hc, h, hy⟩
    let f : V3 → ℝ := fun z => if z = x then c else if z = v1 then h else 1 - c - h
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [sum_triple_eq hfin (union_pair_singleton v0 v1 x) hv0v1 hx0.symm hx1.symm
        (fun w => f w • w)]
      simp only [f, ↓reduceIte, hx0.symm, hv0v1, hx1.symm]
      rw [show y = (y - v0) + v0 from (sub_add_cancel y v0).symm, hy]
      module
    · rintro w rfl
      simpa [f] using hc
    · rw [sum_triple_eq hfin (union_pair_singleton v0 v1 x) hv0v1 hx0.symm hx1.symm f]
      simp [f, hx0.symm, hv0v1, hx1.symm]

/--
Single dot <unk> single dot the mass/ vector and decomposition.
-/
theorem sum_insert_single_s {f : V3 → ℝ} {x v : V3}
    (hfin : ({x} ∪ {v} : Set V3).Finite) (hxv : x ≠ v) :
    ∑ w ∈ hfin.toFinset, f w = f x + f v :=
  sum_pair_eq hfin (union_singleton_singleton x v) hxv f

theorem sum_insert_single_v {f : V3 → ℝ} {x v : V3}
    (hfin : ({x} ∪ {v} : Set V3).Finite) (hxv : x ≠ v) :
    ∑ w ∈ hfin.toFinset, f w • w = f x • x + f v • v :=
  sum_pair_eq hfin (union_singleton_singleton x v) hxv (fun w => f w • w)

/--
Single dot <unk> 2-point set of the mass/ vector and decomposition.
-/
theorem sum_insert_pair_s {f : V3 → ℝ} {x v u : V3}
    (hfin : ({x} ∪ {v, u} : Set V3).Finite) (hxv : x ≠ v) (hxu : x ≠ u)
    (hvu : v ≠ u) :
    ∑ w ∈ hfin.toFinset, f w = f x + f v + f u :=
  sum_triple_eq hfin (union_singleton_pair x v u) hxv hxu hvu f

theorem sum_insert_pair_v {f : V3 → ℝ} {x v u : V3}
    (hfin : ({x} ∪ {v, u} : Set V3).Finite) (hxv : x ≠ v) (hxu : x ≠ u)
    (hvu : v ≠ u) :
    ∑ w ∈ hfin.toFinset, f w • w = f x • x + f v • v + f u • u :=
  sum_triple_eq hfin (union_singleton_pair x v u) hxv hxu hvu (fun w => f w • w)

/--
Three-point combination of ffsign testimony (constructive direction).
-/
theorem Affsign.of_triple {sgn : ℝ → Prop} {x v u y : V3} (t1 t2 : ℝ)
    (h1 : sgn t1) (h2 : sgn t2)
    (hy : y = (1 - t1 - t2) • x + t1 • v + t2 • u)
    (hxv : x ≠ v) (hxu : x ≠ u) (hvu : v ≠ u) :
    Affsign sgn {x} {v, u} y := by
  have hfin2 : ({x} ∪ {v, u} : Set V3).Finite :=
    (Set.finite_singleton x).union ((Set.finite_singleton u).insert v)
  let f : V3 → ℝ := fun z => if z = v then t1 else if z = u then t2 else 1 - t1 - t2
  refine ⟨f, hfin2, ?_, ?_, ?_⟩
  · rw [sum_insert_pair_v hfin2 hxv hxu hvu]
    simp [f, hxv, hxu, hvu.symm, hy]
  · rintro z (rfl | rfl)
    · simpa [f] using h1
    · simpa [f, hvu.symm] using h2
  · rw [sum_insert_pair_s hfin2 hxv hxu hvu]
    simp [f, hxv, hxu, hvu.symm]
    ring

/--
aff_ge{x}{v} for radio extraction.
-/
theorem affGe_ray {x v y : V3} (hxv : x ≠ v) (hmem : y ∈ affGe {x} {v}) :
    ∃ t : ℝ, y - x = t • (v - x) := by
  obtain ⟨f, hfin, hsum, -, hone⟩ := hmem
  rw [sum_insert_single_s hfin hxv] at hone
  rw [sum_insert_single_v hfin hxv] at hsum
  refine ⟨f v, ?_⟩
  have hfx : f x = 1 - f v := by linarith
  rw [hsum, hfx]
  module

end Kepler.Geom
end

/-! ### Section: `AzimLemmas` -/
section
open Classical
open Complex

namespace Kepler.Geom

/-! ## Linearity of `zOf` -/

theorem zOf_add (e1 e2 p q : V3) :
    zOf e1 e2 (p + q) = zOf e1 e2 p + zOf e1 e2 q := by
  simp only [zOf, WithLp.ofLp_add, add_dotProduct]
  push_cast
  ring

theorem zOf_smul (e1 e2 : V3) (c : ℝ) (x : V3) :
    zOf e1 e2 (c • x) = ((c : ℝ) : ℂ) * zOf e1 e2 x := by
  simp only [zOf, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
  push_cast
  ring

theorem zOf_axis {v w e1 e2 e3 : V3} (hax : (w - v : V3) = dist w v • e3)
    (he : Orthonormal3 e1 e2 e3) : zOf e1 e2 (w - v) = 0 := by
  obtain ⟨hp1, hp2⟩ := axis_perp hax he
  rw [zOf, hp1, hp2]
  norm_num

/-! ## Exponential Periodicity Tools -/

theorem exp_unit_norm (t : ℝ) : ‖Complex.exp (t * I)‖ = 1 := by
  rw [Complex.norm_exp, show ((t : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero]

/-- is the only unit phase with a multiple of the actual. -/
theorem exp_pos_mul_eq {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ((a : ℝ) : ℂ) * Complex.exp (α * I)
      = ((b : ℝ) : ℂ) * Complex.exp (β * I)) :
    Complex.exp (α * I) = Complex.exp (β * I) := by
  have hn := congrArg (fun z : ℂ => ‖z‖) h
  rw [Complex.norm_mul, Complex.norm_mul, exp_unit_norm, exp_unit_norm,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos ha, abs_of_pos hb, mul_one, mul_one] at hn
  rw [← hn] at h
  exact mul_left_cancel₀ (by exact_mod_cast ha.ne') h

private theorem eq_of_mul_I_eq {a b : ℝ} (h : (a : ℂ) * I = (b : ℂ) * I) : a = b := by
  simpa using congrArg Complex.im h

/--
Angle is determined by the unit phase within the interval [0,2 gills].
-/
theorem angle_eq_of_exp_eq {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 2 * Real.pi)
    (hβ0 : 0 ≤ β) (hβ1 : β < 2 * Real.pi)
    (h : Complex.exp (α * I) = Complex.exp (β * I)) : α = β := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hα2 : α = β + (n : ℝ) * (2 * Real.pi) :=
    eq_of_mul_I_eq (by rw [hn]; push_cast; ring)
  have habs : |(n : ℝ)| < 1 := by
    rw [← mul_lt_mul_iff_right₀ h2pi, mul_one, ← abs_of_pos h2pi, ← abs_mul, abs_lt, abs_of_pos
      h2pi]
    constructor <;> linarith
  have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
  simp [hα2, hn0]

theorem exp_add_I (a b : ℝ) :
    Complex.exp (((a + b : ℝ) : ℂ) * I)
      = Complex.exp (((a : ℝ) : ℂ) * I) * Complex.exp (((b : ℝ) : ℂ) * I) := by
  push_cast
  rw [add_mul, Complex.exp_add]

/-! ## Polar Frame Representation of `azim` -/

/--
AzimSpec spreads the polar coordinates at the frame (z1 = r1 e<unk>i<unk>, z2 = r2 e<unk>i}).
-/
theorem azim_frame_spec {v w w1 w2 e1 e2 e3 : V3} (h1 : ¬ Collinear3 v w w1) (h2 : ¬ Collinear3 v w
  w2)
    (he : Orthonormal3 e1 e2 e3) (hax : (w - v : V3) = dist w v • e3)
    (hw : w ≠ v) :
    ∃ psi r1 r2 : ℝ, 0 < r1 ∧ 0 < r2 ∧
      zOf e1 e2 (w1 - v) = ((r1 : ℝ) : ℂ) * Complex.exp (((psi : ℝ) : ℂ) * I) ∧
      zOf e1 e2 (w2 - v) = ((r2 : ℝ) : ℂ) * Complex.exp
        ((((psi + azim v w w1 w2 : ℝ) : ℂ)) * I) := by
  have hspec : AzimSpec v w w1 w2 (azim v w w1 w2) := by
    unfold azim
    split_ifs with h
    · exfalso; rcases h with h | h; exacts [h1 h, h2 h]
    · exact Classical.epsilon_spec (azimSpec_exists h1 h2)
  obtain ⟨_, _, _, _, hframes⟩ := hspec
  obtain ⟨psi, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 he hax hw
  exact ⟨psi, r1, r2, hr1, hr2, zOf_of_rep he hax hrep1, zOf_of_rep he hax hrep2⟩

/--
z the coordinates are several times the size of the light.
-/
theorem rep_smul_of_zOf {e1 e2 e3 w v : V3} (he : Orthonormal3 e1 e2 e3)
    (hax : (w - v : V3) = dist w v • e3) (hw : w ≠ v) (x y : V3) (c : ℝ)
    (hzy : zOf e1 e2 (y - v) = ((c : ℝ) : ℂ) * zOf e1 e2 (x - v)) :
    ∃ h : ℝ, y - v = c • (x - v) + h • (w - v) := by
  have hd : 0 < dist w v := dist_pos.mpr hw
  have hre : (y - v : V3) ⬝ᵥ e1 = c * ((x - v : V3) ⬝ᵥ e1) := by
    simpa [zOf] using congrArg Complex.re hzy
  have him : (y - v : V3) ⬝ᵥ e2 = c * ((x - v : V3) ⬝ᵥ e2) := by
    simpa [zOf] using congrArg Complex.im hzy
  set b1 := ((x - v : V3) ⬝ᵥ e1)
  set b2 := ((x - v : V3) ⬝ᵥ e2)
  set b3 := ((x - v : V3) ⬝ᵥ e3)
  set a3 := ((y - v : V3) ⬝ᵥ e3)
  have hexpY := on3_expand he (y - v)
  have hexpX := on3_expand he (x - v)
  rw [hre, him] at hexpY
  refine ⟨(a3 - c * b3) / dist w v, ?_⟩
  rw [hax, smul_smul, div_mul_cancel₀ _ hd.ne', hexpY, hexpX]
  module

/-! ## `AZIM_EQ` Lemma Family -/

theorem collinear3_pair_left {v0 v1 x : V3} (h : x = v0) : Collinear3 v0 v1 x := by
  subst h
  show Collinear ℝ ({x, v1, x} : Set V3)
  rw [show ({x, v1, x} : Set V3) = {x, v1} by ext z; simp [or_comm]]
  exact collinear_pair ℝ x v1

theorem collinear3_pair_right {v0 v1 x : V3} (h : x = v1) : Collinear3 v0 v1 x := by
  subst h
  show Collinear ℝ ({v0, x, x} : Set V3)
  rw [show ({v0, x, x} : Set V3) = {v0, x} by ext z; simp]
  exact collinear_pair ℝ v0 x

/--
Positive multiple elimination: `a p = b q → ∃ c > 0, p = c q`.
-/
private theorem z_eq_of_pos_mul {p q : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ((a : ℝ) : ℂ) * p = ((b : ℝ) : ℂ) * q) :
    ∃ c : ℝ, 0 < c ∧ p = ((c : ℝ) : ℂ) * q := by
  refine ⟨b / a, by positivity, ?_⟩
  refine mul_left_cancel₀ (a := ((a : ℝ) : ℂ)) (by exact_mod_cast ha.ne') ?_
  calc ((a : ℝ) : ℂ) * p = ((b : ℝ) : ℂ) * q := h
    _ = ((a : ℝ) : ℂ) * (((b / a : ℝ) : ℂ) * q) := by
      push_cast
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp [ha']

/-- HOL AZIM_EQ(flyspeck.ml:2522):
`azim v0 v1 w x = azim v0 v1 w y ↔ y ∈ aff_gt {v0,v1} {x}`. -/
theorem azim_eq_azim_iff {v0 v1 w x y : V3} (hw : ¬ Collinear3 v0 v1 w) (hx : ¬ Collinear3 v0 v1 x)
    (hy : ¬ Collinear3 v0 v1 y) :
    azim v0 v1 w x = azim v0 v1 w y ↔ y ∈ affGt {v0, v1} {x} := by
  have hwv : v1 ≠ v0 := fun he => hw (collinear3_of_eq he)
  have hx0 : x ≠ v0 := fun he => hx (collinear3_pair_left he)
  have hx1 : x ≠ v1 := fun he => hx (collinear3_pair_right he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v1 - v0) (sub_ne_zero.mpr hwv)
  have hax : (v1 - v0 : V3) = dist v1 v0 • f3 := by rwa [dist_eq_norm]
  obtain ⟨ψx, r1, rx, hr1, hrx, hzw1, hzx⟩ := azim_frame_spec hw hx hon hax hwv
  obtain ⟨ψy, r1', ry, hr1', hry, hzw2, hzy⟩ := azim_frame_spec hw hy hon hax hwv
  have hunit : Complex.exp (((ψx : ℝ) : ℂ) * I) = Complex.exp (((ψy : ℝ) : ℂ) * I) :=
    exp_pos_mul_eq hr1 hr1' (hzw1.symm.trans hzw2)
  have hzxd : zOf f1 f2 (x - v0)
      = ((rx : ℝ) : ℂ) * (Complex.exp (((ψx : ℝ) : ℂ) * I)
        * Complex.exp (((azim v0 v1 w x : ℝ) : ℂ) * I)) := by
    rw [← exp_add_I]; exact hzx
  have hzyd : zOf f1 f2 (y - v0)
      = ((ry : ℝ) : ℂ) * (Complex.exp (((ψy : ℝ) : ℂ) * I)
        * Complex.exp (((azim v0 v1 w y : ℝ) : ℂ) * I)) := by
    rw [← exp_add_I]; exact hzy
  constructor
  · intro heq
    rw [← heq] at hzyd
    have hkey : ((rx : ℝ) : ℂ) * zOf f1 f2 (y - v0)
        = ((ry : ℝ) : ℂ) * zOf f1 f2 (x - v0) := by
      rw [hzyd, hzxd, hunit]; ring
    obtain ⟨c, hcpos, hzy2⟩ := z_eq_of_pos_mul hrx hry hkey
    exact (affGt_pair_iff (v0 := v0) (v1 := v1) (x := x) (y := y) hwv.symm hx0 hx1).mpr
      ⟨c, hcpos, rep_smul_of_zOf hon hax hwv x y c hzy2⟩
  · intro hmem
    obtain ⟨c, hc, _, hcoeq⟩ :=
      (affGt_pair_iff (v0 := v0) (v1 := v1) (x := x) (y := y) hwv.symm hx0 hx1).mp hmem
    have hzy2 : zOf f1 f2 (y - v0) = ((c : ℝ) : ℂ) * zOf f1 f2 (x - v0) := by
      rw [hcoeq, zOf_add, zOf_smul, zOf_smul, zOf_axis hax hon, mul_zero, add_zero]
    have hnorm : (ry : ℝ) = c * rx := by
      have norm_polar : ∀ {z : ℂ} {r t1 t2 : ℝ}, 0 < r →
          z = (r : ℂ) * (Complex.exp ((t1 : ℂ) * I) * Complex.exp ((t2 : ℂ) * I)) → ‖z‖ = r := by
        intro z r t1 t2 hr hz
        rw [hz, Complex.norm_mul, Complex.norm_mul, exp_unit_norm, exp_unit_norm,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one, mul_one]
      have hny := norm_polar hry hzyd
      have hnx := norm_polar hrx hzxd
      rw [hzy2, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, hnx] at hny
      exact hny.symm
    have hzyc : zOf f1 f2 (y - v0)
        = ((ry : ℝ) : ℂ) * (Complex.exp (((ψx : ℝ) : ℂ) * I)
          * Complex.exp (((azim v0 v1 w x : ℝ) : ℂ) * I)) := by
      rw [hzy2, hzxd, hnorm]
      push_cast
      ring
    have hpp : Complex.exp (((ψy : ℝ) : ℂ) * I)
          * Complex.exp (((azim v0 v1 w y : ℝ) : ℂ) * I)
        = Complex.exp (((ψx : ℝ) : ℂ) * I)
          * Complex.exp (((azim v0 v1 w x : ℝ) : ℂ) * I) :=
      mul_left_cancel₀ (by exact_mod_cast hry.ne') (hzyd.symm.trans hzyc)
    have hθeq : Complex.exp (((azim v0 v1 w y : ℝ) : ℂ) * I)
        = Complex.exp (((azim v0 v1 w x : ℝ) : ℂ) * I) := by
      rw [hunit] at hpp
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) hpp
    exact (angle_eq_of_exp_eq (azim_nonneg v0 v1 w y) (azim_lt_two_pi v0 v1 w y)
      (azim_nonneg v0 v1 w x) (azim_lt_two_pi v0 v1 w x) hθeq).symm

/-- HOL AZIM_EQ_ALT(flyspeck.ml:2571). -/
theorem azim_eq_azim_iff_alt {v0 v1 w x y : V3} (hw : ¬ Collinear3 v0 v1 w) (hx : ¬ Collinear3 v0 v1
  x)
    (hy : ¬ Collinear3 v0 v1 y) :
    azim v0 v1 w x = azim v0 v1 w y ↔ x ∈ affGt {v0, v1} {y} := by
  rw [eq_comm]
  exact azim_eq_azim_iff hw hy hx

/-- HOL AZIM_EQ_0(flyspeck.ml:2577). -/
theorem azim_eq_zero_iff {v0 v1 w x : V3} (hw : ¬ Collinear3 v0 v1 w) (hx : ¬ Collinear3 v0 v1 x) :
    azim v0 v1 w x = 0 ↔ w ∈ affGt {v0, v1} {x} := by
  simpa [azim_self] using azim_eq_azim_iff hw hx hw

/-- HOL AZIM_EQ_0_ALT(flyspeck.ml:2586). -/
theorem azim_eq_zero_iff_alt {v0 v1 w x : V3} (hw : ¬ Collinear3 v0 v1 w) (hx : ¬ Collinear3 v0 v1
  x) :
    azim v0 v1 w x = 0 ↔ x ∈ affGt {v0, v1} {w} := by
  simpa [azim_self, eq_comm] using azim_eq_azim_iff hw hw hx

/-- HOL AZIM_COMPL(flyspeck.ml:2632). -/
theorem azim_compl {z w w1 w2 : V3} (h1 : ¬ Collinear3 z w w1) (h2 : ¬ Collinear3 z w w2) :
    azim z w w2 w1 = if azim z w w1 w2 = 0 then 0
      else 2 * Real.pi - azim z w w1 w2 := by
  have hwz : w ≠ z := fun he => h1 (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (w - z) (sub_ne_zero.mpr hwz)
  have hax : (w - z : V3) = dist w z • f3 := by rwa [dist_eq_norm]
  obtain ⟨ψ, r1, r2, hr1, hr2, hz1, hz2⟩ := azim_frame_spec h1 h2 hon hax hwz
  obtain ⟨ψ', r1', r2', hr1', hr2', hz1', hz2'⟩ := azim_frame_spec h2 h1 hon hax hwz
  have hz2unit : Complex.exp (((ψ : ℝ) : ℂ) * I) * Complex.exp (((azim z w w1 w2 : ℝ) : ℂ) * I)
      = Complex.exp (((ψ' : ℝ) : ℂ) * I) := by
    rw [← exp_add_I]
    exact exp_pos_mul_eq hr2 hr1' (hz2.symm.trans hz1')
  have hz1unit : Complex.exp (((ψ : ℝ) : ℂ) * I)
      = Complex.exp (((ψ' : ℝ) : ℂ) * I) * Complex.exp (((azim z w w2 w1 : ℝ) : ℂ) * I) := by
    rw [← exp_add_I]
    exact exp_pos_mul_eq hr1 hr2' (hz1.symm.trans hz2')
  have hsumexp : Complex.exp (((azim z w w1 w2 + azim z w w2 w1 : ℝ) : ℂ) * I) = 1 := by
    rw [exp_add_I]
    refine mul_left_cancel₀ (Complex.exp_ne_zero ((ψ : ℝ) * I)) ?_
    rw [mul_one, ← mul_assoc, hz2unit, ← hz1unit]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hsumexp.trans Complex.exp_zero.symm)
  have hsum : azim z w w1 w2 + azim z w w2 w1 = (n : ℝ) * (2 * Real.pi) :=
    eq_of_mul_I_eq (by rw [hn]; push_cast; ring)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn_lt : (n : ℝ) < 2 := by
    by_contra h; rw [not_lt] at h
    have := mul_le_mul_of_nonneg_right h h2pi.le
    linarith [azim_lt_two_pi z w w1 w2, azim_lt_two_pi z w w2 w1]
  have hn_ge : (0 : ℝ) ≤ n := by
    by_contra h; rw [not_le] at h
    have := mul_lt_mul_of_pos_right h h2pi
    linarith [azim_nonneg z w w1 w2, azim_nonneg z w w2 w1]
  have hn01 : n = 0 ∨ n = 1 := by
    have h0 : (0 : ℤ) ≤ n := by exact_mod_cast hn_ge
    have h2' : n < 2 := by exact_mod_cast hn_lt
    omega
  split_ifs with h0
  · rcases hn01 with rfl | rfl <;> simp at hsum
    · linarith [azim_nonneg z w w2 w1]
    · linarith [azim_lt_two_pi z w w2 w1]
  · have h0' : 0 < azim z w w1 w2 := lt_of_le_of_ne (azim_nonneg z w w1 w2) (Ne.symm h0)
    rcases hn01 with rfl | rfl <;> simp at hsum
    · linarith [azim_nonneg z w w2 w1]
    · linarith

/-- HOL AZIM_COMPL_EQ_0(flyspeck.ml:2617). -/
theorem azim_compl_eq_zero {z w w1 w2 : V3} (h1 : ¬ Collinear3 z w w1) (h2 : ¬ Collinear3 z w w2)
    (h0 : azim z w w1 w2 = 0) : azim z w w2 w1 = 0 := by
  simp [azim_compl h1 h2, h0]

/-- HOL AZIM_EQ_0_SYM(flyspeck.ml:2661). -/
theorem azim_eq_zero_symm {z w w1 w2 : V3} (h1 : ¬ Collinear3 z w w1) (h2 : ¬ Collinear3 z w w2) :
    (azim z w w1 w2 = 0 ↔ azim z w w2 w1 = 0) :=
  ⟨azim_compl_eq_zero h1 h2, azim_compl_eq_zero h2 h1⟩

end Kepler.Geom
end
