/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Azimuth in three-dimensional Euclidean space

This module ports the azimuth construction used in Flyspeck. The axis points from
`v` to `w`. The specification measures the angle in `[0, 2π)` from the
projection of `w1 - v` to that of `w2 - v` in a positively oriented
orthonormal frame. The definition returns zero in the collinear cases.

The reference definitions are `orthonormal` and `azim_def` in HOL Light's
`Multivariate/flyspeck.ml` and `azim` and `AZIM_EXISTS` in Flyspeck's
`text_formalization/general/sphere.hl`.
-/

@[expose] public section

open Complex

namespace Kepler.Geom

/-- HOL `real^3`. -/
abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)

/--
HOL `orthonormal e1 e2 e3`(flyspeck.ml:1864):
Orthonormal with positive orientation (`(e1 cross e2) dot e3 > 0`).
-/
def Orthonormal3 (e1 e2 e3 : V3) : Prop :=
  e1 ⬝ᵥ e1 = 1 ∧ e2 ⬝ᵥ e2 = 1 ∧ e3 ⬝ᵥ e3 = 1 ∧
    e1 ⬝ᵥ e2 = 0 ∧ e1 ⬝ᵥ e3 = 0 ∧ e2 ⬝ᵥ e3 = 0 ∧
    0 < (crossProduct (e1 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ)) ⬝ᵥ (e3 : Fin 3 → ℝ)

/--
The vectors `v`, `w`, and `w1` are collinear, as in HOL Light's `collinear`.
-/
def Collinear3 (v w w1 : V3) : Prop := Collinear ℝ ({v, w, w1} : Set V3)

/--
Flyspeck references: `azim`, `azim_def`, `@theta`.
-/
def AzimSpec (v w w1 w2 : V3) (theta : ℝ) : Prop :=
  0 ≤ theta ∧ theta < 2 * Real.pi ∧
    ∃ h1 h2 : ℝ, ∀ e1 e2 e3 : V3, Orthonormal3 e1 e2 e3 →
      ((w - v : V3) = dist w v • e3) → w ≠ v →
      ∃ psi r1 r2 : ℝ,
        (w1 - v : V3) = (r1 * Real.cos psi) • (e1 : V3) +
            (r1 * Real.sin psi) • (e2 : V3) + h1 • ((w - v : V3)) ∧
        (w2 - v : V3) = (r2 * Real.cos (psi + theta)) • (e1 : V3) +
            (r2 * Real.sin (psi + theta)) • (e2 : V3) + h2 • ((w - v : V3)) ∧
        0 < r1 ∧ 0 < r2

open Classical in
/-- HOL `azim v w w1 w2`(flyspeck.ml:2148 `azim_def`). -/
noncomputable def azim (v w w1 w2 : V3) : ℝ :=
  if Collinear3 v w w1 ∨ Collinear3 v w w2 then 0
  else Classical.epsilon (AzimSpec v w w1 w2)

/--
HOL `wedge v0 v1 w1 w2` (flyspeck.ml:3714): Wedge shape between two azimuth rays.
-/
def wedge (v0 v1 w1 w2 : V3) : Set V3 :=
  {y | ¬ Collinear3 v0 v1 y ∧ 0 < azim v0 v1 w1 y ∧ azim v0 v1 w1 y < azim v0 v1 w1 w2}

/--
The C-coordinate coordinates of the frame.
-/
def zOf (a b x : V3) : ℂ := (x ⬝ᵥ a) + (x ⬝ᵥ b) * I

/-! ## Pi-Type Bridge (`EuclideanSpace` and `Fin 3 → ℝ`)

Unifies the dot product (`⬝ᵥ`, defined on the Pi side), inner product, and `crossProduct` on `V3`.
-/

theorem inner_eq_dot (x y : V3) : inner ℝ x y = x ⬝ᵥ y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem norm_sq_eq_dot (x : V3) : ‖x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]

theorem coe_toLp (p : Fin 3 → ℝ) : ((WithLp.toLp 2 p : V3) : Fin 3 → ℝ) = p :=
  WithLp.ofLp_toLp 2 p

theorem inner_toLp (p q : Fin 3 → ℝ) :
    inner ℝ (WithLp.toLp 2 p : V3) (WithLp.toLp 2 q : V3) = p ⬝ᵥ q := by
  rw [inner_eq_dot, coe_toLp, coe_toLp]

theorem dot_toLp (p : Fin 3 → ℝ) (y : V3) :
    (WithLp.toLp 2 p : V3) ⬝ᵥ y = p ⬝ᵥ (y : Fin 3 → ℝ) := by
  rw [← inner_eq_dot, ← WithLp.toLp_ofLp 2 y, inner_toLp]

/--
`v ⬝ᵥ v > 0 ↔ v ≠ 0` (Pi side).
-/
theorem dot_self_pos_iff {m : Type} [Fintype m] (v : m → ℝ) :
    0 < v ⬝ᵥ v ↔ v ≠ 0 := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, not_iff_not, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)]
  simp [funext_iff]

/-! ## Private Complex & Frame Helpers -/

private theorem zOf_re (a b x : V3) : (zOf a b x).re = x ⬝ᵥ a := by simp [zOf]

private theorem zOf_im (a b x : V3) : (zOf a b x).im = x ⬝ᵥ b := by simp [zOf]

private theorem norm_exp_ofReal_mul_I (t : ℝ) : ‖Complex.exp ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp, show ((t : ℂ) * I).re = 0 by simp, Real.exp_zero]

private theorem eq_of_mul_I_eq {a b : ℝ} (h : (a : ℂ) * I = (b : ℂ) * I) : a = b := by
  simpa using congrArg Complex.im h

private theorem int_eq_zero_of_mul_two_pi {a b : ℝ} {k : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 2 * Real.pi) (hb0 : 0 ≤ b) (hb1 : b < 2 * Real.pi)
    (hk : a - b = 2 * Real.pi * (k : ℝ)) : k = 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have habs : |(k : ℝ)| < 1 := by
    rw [← mul_lt_mul_iff_right₀ h2pi, mul_one, ← abs_of_pos h2pi, ← abs_mul, ← hk, abs_lt]
    rw [abs_of_pos h2pi]
    constructor <;> linarith
  have hkz : |k| < 1 := by exact_mod_cast habs
  exact Int.abs_lt_one_iff.mp hkz

private theorem align_e3_eq {v w e3 f3 : V3} (hwv : w ≠ v)
    (h1 : (w - v : V3) = dist w v • e3) (h2 : (w - v : V3) = dist w v • f3) :
    e3 = f3 :=
  smul_right_injective V3 (dist_ne_zero.mpr hwv) (h1.symm.trans h2)

/-! ## Three-Point Collinearity Characterization -/

theorem collinear3_iff_smul {w v w1 : V3} (hw : w ≠ v) :
    Collinear3 v w w1 ↔ ∃ c : ℝ, w1 - v = c • (w - v) := by
  constructor
  · intro h
    obtain ⟨p₀, vec, hall⟩ :=
      (collinear_iff_exists_forall_eq_smul_vadd ({v, w, w1} : Set V3)).mp h
    obtain ⟨r1, h1⟩ := hall v (by simp)
    obtain ⟨r2, h2⟩ := hall w (by simp)
    obtain ⟨r3, h3⟩ := hall w1 (by simp)
    have hvw : w - v = (r2 - r1) • vec := by rw [h2, h1, vadd_eq_add, vadd_eq_add]; module
    have hw1 : w1 - v = (r3 - r1) • vec := by rw [h3, h1, vadd_eq_add, vadd_eq_add]; module
    have hr : r2 - r1 ≠ 0 := by
      intro he
      exact hw (sub_eq_zero.mp (by rw [hvw, he, zero_smul]))
    refine ⟨(r3 - r1) / (r2 - r1), ?_⟩
    rw [hw1, hvw, smul_smul, div_mul_cancel₀ _ hr]
  · rintro ⟨c, hc⟩
    refine (collinear_iff_exists_forall_eq_smul_vadd ({v, w, w1} : Set V3)).mpr ⟨v, w - v, ?_⟩
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨c, by rw [vadd_eq_add, ← hc]; abel⟩

theorem collinear3_of_eq {w v w1 : V3} (he : w = v) : Collinear3 v w w1 := by
  subst he
  change Collinear ℝ ({w, w, w1} : Set V3)
  rw [show ({w, w, w1} : Set V3) = {w, w1} by ext x; simp]
  exact collinear_pair ℝ w w1

/-! ## Basic Properties of Orthonormal Frames -/

theorem on3_linearIndependent {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) :
    LinearIndependent ℝ (![e1, e2, e3] : Fin 3 → V3) := by
  obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := h
  have h21 : (e2 : Fin 3 → ℝ) ⬝ᵥ e1 = 0 := by rwa [dotProduct_comm]
  have h31 : (e3 : Fin 3 → ℝ) ⬝ᵥ e1 = 0 := by rwa [dotProduct_comm]
  have h32 : (e3 : Fin 3 → ℝ) ⬝ᵥ e2 = 0 := by rwa [dotProduct_comm]
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  rw [Fin.sum_univ_three] at hg
  have hdot := congrArg (fun x : V3 => x ⬝ᵥ (![e1, e2, e3] : Fin 3 → V3) j) hg
  fin_cases j <;>
    simpa [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
      h11, h22, h33, h12, h13, h23, h21, h31, h32] using hdot

/-- The Euclidean basis determined by an orthonormal frame of three vectors. -/
noncomputable def on3_basis {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) : Module.Basis (Fin 3) ℝ V3
  :=
  basisOfLinearIndependentOfCardEqFinrank (on3_linearIndependent h) (by simp)

theorem on3_expand {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (u : V3) :
    u = (u ⬝ᵥ e1) • e1 + (u ⬝ᵥ e2) • e2 + (u ⬝ᵥ e3) • e3 := by
  have hcopy := h
  obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := h
  have h21 : (e2 : Fin 3 → ℝ) ⬝ᵥ e1 = 0 := by rwa [dotProduct_comm]
  have h31 : (e3 : Fin 3 → ℝ) ⬝ᵥ e1 = 0 := by rwa [dotProduct_comm]
  have h32 : (e3 : Fin 3 → ℝ) ⬝ᵥ e2 = 0 := by rwa [dotProduct_comm]
  have hb : ((on3_basis hcopy : Module.Basis (Fin 3) ℝ V3) : Fin 3 → V3) =
      (![e1, e2, e3] : Fin 3 → V3) := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hsum : ∑ i, ((on3_basis hcopy).repr u i) • (![e1, e2, e3] : Fin 3 → V3) i = u := by
    have hs := (on3_basis hcopy).sum_repr u
    rwa [hb] at hs
  have hrep : ∀ j : Fin 3, ((on3_basis hcopy).repr u) j =
      u ⬝ᵥ (![e1, e2, e3] : Fin 3 → V3) j := by
    intro j
    have hcong := congrArg (fun x : V3 => x ⬝ᵥ (![e1, e2, e3] : Fin 3 → V3) j) hsum
    fin_cases j <;>
      simpa [Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct,
        smul_dotProduct, h11, h22, h33, h12, h13, h23, h21, h31, h32] using hcong
  conv_lhs => rw [← hsum]
  simp [Fin.sum_univ_three, hrep 0, hrep 1, hrep 2]

/-! ## Cross-Product Identities for Right-Handed Frames -/

/--
The ON right hand frame meets the `e1 × e2 = e3` (Pi side).
-/
theorem on3_cross {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) :
    crossProduct (e1 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ) = (e3 : Fin 3 → ℝ) := by
  have hcopy := h
  obtain ⟨h11, h22, h33, h12, -, -, hpos⟩ := h
  set X : V3 := WithLp.toLp 2 (crossProduct (e1 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ))
  have hx1 : X ⬝ᵥ e1 = 0 := by
    rw [dot_toLp, dotProduct_comm, dot_self_cross]
  have hx2 : X ⬝ᵥ e2 = 0 := by
    rw [dot_toLp, dotProduct_comm, dot_cross_self]
  have hrpos : 0 < X ⬝ᵥ e3 := by rwa [dot_toLp]
  have he3n : ‖e3‖ ^ 2 = 1 := by rw [norm_sq_eq_dot, h33]
  have hnormsq : ‖X‖ ^ 2 = 1 := by
    rw [norm_sq_eq_dot, dot_toLp, coe_toLp, cross_dot_cross,
      dotProduct_comm (e2 : Fin 3 → ℝ) (e1 : Fin 3 → ℝ), h11, h22, h12]
    norm_num
  have hexp : X = (X ⬝ᵥ e3) • e3 := by
    have hex := on3_expand hcopy X
    rwa [hx1, hx2, zero_smul, zero_smul, zero_add, zero_add] at hex
  have hcoe : (X ⬝ᵥ e3) ^ 2 = 1 := by
    have h2 : ‖X‖ ^ 2 = ‖(X ⬝ᵥ e3) • e3‖ ^ 2 := by rw [← hexp]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, mul_pow, he3n, hnormsq, mul_one] at h2
    exact h2.symm
  have hval : X ⬝ᵥ e3 = 1 := (sq_eq_one_iff.mp hcoe).resolve_right (by linarith)
  have hXe3 : X = e3 := by rw [hexp, hval, one_smul]
  simpa [X, coe_toLp] using congrArg (fun x : V3 => (x : Fin 3 → ℝ)) hXe3

/--
There is a right-hand ON frame on either non-zero vector to make its third axis equal to that
vector.
-/
theorem exists_on3_eq_smul (u : V3) (hu : u ≠ 0) :
    ∃ e1 e2 e3 : V3, Orthonormal3 e1 e2 e3 ∧ u = ‖u‖ • e3 := by
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set v0 : Fin 3 → ℝ :=
    if (u : Fin 3 → ℝ) 1 = 0 ∧ (u : Fin 3 → ℝ) 2 = 0 then ![0, 1, 0] else ![1, 0, 0]
  set c : Fin 3 → ℝ := crossProduct (u : Fin 3 → ℝ) v0
  have hcz : c ≠ 0 := by
    by_cases hz : (u : Fin 3 → ℝ) 1 = 0 ∧ (u : Fin 3 → ℝ) 2 = 0
    · have hu0 : (u : Fin 3 → ℝ) 0 ≠ 0 := by
        intro h0
        apply hu
        ext i
        fin_cases i
        · exact h0
        · exact hz.1
        · exact hz.2
      intro he
      have h2 := congrFun he 2
      simp only [cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, hz, and_self,
        ↓reduceIte, Matrix.cons_val, mul_zero, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one,
        sub_self, sub_zero, Pi.zero_apply, c, v0] at h2
      exact hu0 h2
    · intro he
      have h2 := congrFun he 1
      have h3 := congrFun he 2
      simp only [cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, hz, ↓reduceIte,
        Matrix.cons_val, mul_zero, Matrix.cons_val_one, Matrix.cons_val_zero, sub_self, mul_one,
        sub_zero, zero_sub, Pi.zero_apply, c, v0] at h2
      simp only [cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, hz, ↓reduceIte,
        Matrix.cons_val, mul_zero, Matrix.cons_val_one, Matrix.cons_val_zero, sub_self, mul_one,
        sub_zero, zero_sub, Pi.zero_apply, neg_eq_zero, c, v0] at h3
      exact hz ⟨h3, h2⟩
  have hcu : (u : Fin 3 → ℝ) ⬝ᵥ c = 0 := dot_self_cross _ _
  have hx1u : inner ℝ (WithLp.toLp 2 c : V3) u = 0 := by
    rw [inner_eq_dot, dot_toLp, dotProduct_comm, hcu]
  have hx1n : 0 < ‖(WithLp.toLp 2 c : V3)‖ :=
    norm_pos_iff.mpr fun h => hcz (by simpa [coe_toLp] using congrArg WithLp.ofLp h)
  set e1 : V3 := ‖(WithLp.toLp 2 c : V3)‖⁻¹ • (WithLp.toLp 2 c : V3)
  set e3 : V3 := ‖u‖⁻¹ • u
  have he1n : ‖e1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx1n), inv_mul_cancel₀ hx1n.ne']
  have he3n : ‖e3‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  have he11 : e1 ⬝ᵥ e1 = 1 := by rw [← norm_sq_eq_dot, he1n, one_pow]
  have he33 : e3 ⬝ᵥ e3 = 1 := by rw [← norm_sq_eq_dot, he3n, one_pow]
  have he13 : e1 ⬝ᵥ e3 = 0 := by
    rw [← inner_eq_dot, real_inner_smul_left, real_inner_smul_right, hx1u, mul_zero, mul_zero]
  set e2 : V3 := WithLp.toLp 2 (crossProduct (e3 : Fin 3 → ℝ) (e1 : Fin 3 → ℝ))
  have he22 : e2 ⬝ᵥ e2 = 1 := by
    rw [dot_toLp, coe_toLp, cross_dot_cross, he33, he11,
      dotProduct_comm (e3 : Fin 3 → ℝ) (e1 : Fin 3 → ℝ), he13]
    norm_num
  have he12 : e1 ⬝ᵥ e2 = 0 := by rw [coe_toLp, dot_cross_self]
  have he23 : e2 ⬝ᵥ e3 = 0 := by rw [dot_toLp, dotProduct_comm, dot_self_cross]
  have hpos : 0 < crossProduct (e1 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ) ⬝ᵥ (e3 : Fin 3 → ℝ) := by
    have hq := cross_cross_eq_smul_sub_smul' (e1 : Fin 3 → ℝ) (e3 : Fin 3 → ℝ) (e1 : Fin 3 → ℝ)
    rw [coe_toLp, hq, sub_dotProduct, smul_dotProduct, smul_dotProduct, he11, he33, he13,
      smul_eq_mul, smul_eq_mul, mul_zero, sub_zero, mul_one]
    norm_num
  exact ⟨e1, e2, e3, ⟨he11, he22, he33, he12, he13, he23, hpos⟩, by
    rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]⟩

/-! ## Frame Changes and `ℂ` Coordinates -/

/--
The C-coordinate of the two right-hand ON frames of the same axis (e3 = f3) is multiple in one unit.
-/
theorem on3_axis_change {e1 e2 e3 f1 f2 f3 : V3} (he : Orthonormal3 e1 e2 e3) (hf : Orthonormal3 f1
  f2 f3)
    (h3 : e3 = f3) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x : V3,
      ((x ⬝ᵥ e1) + (x ⬝ᵥ e2) * I = u * ((x ⬝ᵥ f1) + (x ⬝ᵥ f2) * I)) := by
  have heC := he
  have hfC := hf
  obtain ⟨hee11, hee22, hee33, hee12, hee13, hee23, -⟩ := he
  obtain ⟨hff11, hff22, hff33, hff12, hff13, hff23, -⟩ := hf
  set a := f1 ⬝ᵥ e1
  set b := f1 ⬝ᵥ e2
  set c := f2 ⬝ᵥ e1
  set d := f2 ⬝ᵥ e2
  have hf1exp : f1 = a • e1 + b • e2 := by
    have hexp := on3_expand heC f1
    rwa [show f1 ⬝ᵥ e3 = 0 by rw [h3]; exact hff13, zero_smul, add_zero] at hexp
  have hf2exp : f2 = c • e1 + d • e2 := by
    have hexp := on3_expand heC f2
    rwa [show f2 ⬝ᵥ e3 = 0 by rw [h3]; exact hff23, zero_smul, add_zero] at hexp
  have hdot : ∀ x1 y1 x2 y2 : ℝ,
      ((x1 • e1 + y1 • e2 : V3) : Fin 3 → ℝ) ⬝ᵥ ((x2 • e1 + y2 • e2 : V3) : Fin 3 → ℝ) =
        x1 * x2 + y1 * y2 := by
    intro x1 y1 x2 y2
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (e2 : Fin 3 → ℝ) (e1 : Fin 3 → ℝ), hee11, hee22, hee12,
      mul_zero, add_zero]
    ring
  have hab : a * a + b * b = 1 := by
    rw [← hff11, hf1exp, hdot]
  have hacbd : a * c + b * d = 0 := by
    rw [← hff12, hf1exp, hf2exp, hdot]
  have hE1E2 : crossProduct (e1 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ) = (e3 : Fin 3 → ℝ) := on3_cross heC
  have h3coe : (e3 : Fin 3 → ℝ) = (f3 : Fin 3 → ℝ) := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) h3
  have hf12cross : crossProduct (f1 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ) = (f3 : Fin 3 → ℝ) := on3_cross
    hfC
  have hcoe1 : (f1 : Fin 3 → ℝ) = a • (e1 : Fin 3 → ℝ) + b • (e2 : Fin 3 → ℝ) :=
    congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hf1exp
  have hcoe2 : (f2 : Fin 3 → ℝ) = c • (e1 : Fin 3 → ℝ) + d • (e2 : Fin 3 → ℝ) :=
    congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hf2exp
  have hexp2 : crossProduct (f1 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ) = (a * d - b * c) • (e3 : Fin 3 → ℝ)
    := by
    rw [hcoe1, hcoe2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cross_self (e1 : Fin 3 → ℝ), cross_self (e2 : Fin 3 → ℝ), hE1E2,
      ← cross_anticomm (e1 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ)]
    module
  have hdet : a * d - b * c = 1 := by
    have w1 : crossProduct (f1 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ) ⬝ᵥ (e3 : Fin 3 → ℝ) = 1 := by
      rw [hf12cross, h3coe, hff33]
    rw [hexp2, smul_dotProduct, hee33, smul_eq_mul, mul_one] at w1
    exact w1
  have hc_eq : c = -b := by linear_combination c * hab.symm + a * hacbd - b * hdet
  have hd_eq : d = a := by linear_combination d * hab.symm + b * hacbd + a * hdet
  have hf3e1 : inner ℝ f3 e1 = 0 := by
    rw [← h3, inner_eq_dot, dotProduct_comm, hee13]
  have hf3e2 : inner ℝ f3 e2 = 0 := by
    rw [← h3, inner_eq_dot, dotProduct_comm, hee23]
  refine ⟨a + b * I, ?_, ?_⟩
  · have hsq : ‖a + b * I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa using hab
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (a + b * I)])
  · intro x
    have hxexp := on3_expand hfC x
    have hxe1 : x ⬝ᵥ e1 = (x ⬝ᵥ f1) * a + (x ⬝ᵥ f2) * c := by
      have hin : inner ℝ x e1 = (x ⬝ᵥ f1) * inner ℝ f1 e1 + (x ⬝ᵥ f2) * inner ℝ f2 e1 := by
        conv_lhs => rw [hxexp]
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hf3e1, mul_zero, add_zero]
      rwa [inner_eq_dot, inner_eq_dot, inner_eq_dot] at hin
    have hxe2 : x ⬝ᵥ e2 = (x ⬝ᵥ f1) * b + (x ⬝ᵥ f2) * d := by
      have hin : inner ℝ x e2 = (x ⬝ᵥ f1) * inner ℝ f1 e2 + (x ⬝ᵥ f2) * inner ℝ f2 e2 := by
        conv_lhs => rw [hxexp]
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hf3e2, mul_zero, add_zero]
      rwa [inner_eq_dot, inner_eq_dot, inner_eq_dot] at hin
    rw [hxe1, hxe2, hc_eq, hd_eq]
    apply Complex.ext <;> simp <;> ring

/-! ## Principal Value of Complex Angle Differences -/

/--
The phase differential main value (the 2D core of AZIM_EXISTS).
-/
theorem exists_angle_diff (a b : ℂ) (ha : a ≠ 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧
      ∀ ψ : ℝ, a = ‖a‖ * Complex.exp (ψ * I) → b = ‖b‖ * Complex.exp ((ψ + θ) * I) := by
  by_cases hb : b = 0
  · refine ⟨0, le_refl 0, by positivity, ?_⟩
    intro ψ _
    simp [hb]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set k : ℤ := Int.floor ((Complex.arg b - Complex.arg a) / (2 * Real.pi))
  set θ : ℝ := Complex.arg b - Complex.arg a - (k : ℝ) * (2 * Real.pi)
  refine ⟨θ, ?_, ?_, ?_⟩
  · have hkx := (le_div_iff₀ h2pi).mp (Int.floor_le ((Complex.arg b - Complex.arg a) / (2 *
    Real.pi)))
    linarith
  · have hxk := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((Complex.arg b - Complex.arg a) / (2 *
    Real.pi)))
    linarith
  · intro ψ hψ
    have hca : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
    have hexp : Complex.exp (ψ * I) = Complex.exp (Complex.arg a * I) :=
      mul_left_cancel₀ hca (hψ.symm.trans (Complex.norm_mul_exp_arg_mul_I a).symm)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hpsi : ψ = Complex.arg a + (n : ℝ) * (2 * Real.pi) :=
      eq_of_mul_I_eq (by rw [hn]; push_cast; ring)
    have hfin : Complex.exp ((↑ψ + ↑θ) * I) = Complex.exp (Complex.arg b * I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n - k, ?_⟩
      rw [hpsi]
      dsimp only [θ]
      push_cast
      ring
    rw [hfin, Complex.norm_mul_exp_arg_mul_I b]

/-! ## Satisfaction of `AzimSpec` -/

/-- The plane mass of the axis vector is positive. -/
theorem axis_perp {w v e3 e1 e2 : V3} (hax : (w - v : V3) = dist w v • e3) (he : Orthonormal3 e1 e2
  e3) :
    (w - v : V3) ⬝ᵥ e1 = 0 ∧ (w - v : V3) ⬝ᵥ e2 = 0 := by
  obtain ⟨-, -, -, -, he13, he23, -⟩ := he
  constructor
  · rw [← inner_eq_dot, hax, real_inner_smul_left, inner_eq_dot, dotProduct_comm, he13, mul_zero]
  · rw [← inner_eq_dot, hax, real_inner_smul_left, inner_eq_dot, dotProduct_comm, he23, mul_zero]

/--
C Coordinate Equivalent V3 (the tectonic direction of the body of AzimSpec).
-/
theorem rep_of_zOf {e1 e2 e3 v w : V3} (he : Orthonormal3 e1 e2 e3)
    (hax : (w - v : V3) = dist w v • e3) (hw : w ≠ v)
    (y : V3) (τ ρ : ℝ) (hy : zOf e1 e2 (y - v) = ρ * Complex.exp (τ * I)) :
    y - v = (ρ * Real.cos τ) • e1 + (ρ * Real.sin τ) • e2
      + (((y - v : V3) ⬝ᵥ e3) / dist w v) • (w - v) := by
  have hd : 0 < dist w v := dist_pos.mpr hw
  have h1 : (y - v : V3) ⬝ᵥ e1 = ρ * Real.cos τ := by
    have h := congrArg Complex.re hy
    rw [zOf, Complex.exp_mul_I] at h
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h
  have h2 : (y - v : V3) ⬝ᵥ e2 = ρ * Real.sin τ := by
    have h := congrArg Complex.im hy
    rw [zOf, Complex.exp_mul_I] at h
    simpa [Complex.cos_ofReal_im, Complex.sin_ofReal_re] using h
  have hexp := on3_expand he (y - v)
  rw [h1, h2] at hexp
  rwa [hax, smul_smul, div_mul_cancel₀ _ hd.ne']

/--
The orthonormal-frame expansion gives the complex coordinate.
-/
theorem zOf_of_rep {e1 e2 e3 v w : V3} (he : Orthonormal3 e1 e2 e3)
    (hax : (w - v : V3) = dist w v • e3)
    {y : V3} {τ ρ hY : ℝ}
    (hy : y - v = (ρ * Real.cos τ) • e1 + (ρ * Real.sin τ) • e2 + hY • (w - v)) :
    zOf e1 e2 (y - v) = ρ * Complex.exp (τ * I) := by
  obtain ⟨hp1, hp2⟩ := axis_perp hax he
  have h21 : (e2 : Fin 3 → ℝ) ⬝ᵥ e1 = 0 := by
    rw [dotProduct_comm]
    exact he.2.2.2.1
  have hd1 : (y - v : V3) ⬝ᵥ e1 = ρ * Real.cos τ := by
    rw [← inner_eq_dot, hy, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot,
      hp1, h21, he.1]
    ring
  have hd2 : (y - v : V3) ⬝ᵥ e2 = ρ * Real.sin τ := by
    rw [← inner_eq_dot, hy, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot,
      hp2, he.2.2.2.1, he.2.1]
    ring
  rw [zOf, hd1, hd2, Complex.exp_mul_I]
  push_cast
  ring

/--
The complex coordinate is nonzero exactly when the points are noncollinear.
-/
theorem zOf_ne_zero_iff {e1 e2 e3 v w : V3} (he : Orthonormal3 e1 e2 e3)
    (hax : (w - v : V3) = dist w v • e3) (hw : w ≠ v) (y : V3) :
    zOf e1 e2 (y - v) ≠ 0 ↔ ¬ Collinear3 v w y := by
  have hd : 0 < dist w v := dist_pos.mpr hw
  obtain ⟨hp1, hp2⟩ := axis_perp hax he
  constructor
  · intro hz hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hw).mp hcol
    apply hz
    have hd1 : (y - v : V3) ⬝ᵥ e1 = 0 := by
      rw [← inner_eq_dot, hc, real_inner_smul_left, inner_eq_dot, hp1, mul_zero]
    have hd2 : (y - v : V3) ⬝ᵥ e2 = 0 := by
      rw [← inner_eq_dot, hc, real_inner_smul_left, inner_eq_dot, hp2, mul_zero]
    rw [zOf, hd1, hd2]
    norm_num
  · intro hcol hz0
    apply hcol
    have hre : (y - v : V3) ⬝ᵥ e1 = 0 := by
      have h := congrArg Complex.re hz0
      rw [zOf] at h
      simpa using h
    have him : (y - v : V3) ⬝ᵥ e2 = 0 := by
      have h := congrArg Complex.im hz0
      rw [zOf] at h
      simpa using h
    have hexp := on3_expand he (y - v)
    rw [hre, him, zero_smul, zero_smul, zero_add, zero_add] at hexp
    refine (collinear3_iff_smul hw).mpr ⟨((y - v : V3) ⬝ᵥ e3) / dist w v, ?_⟩
    rwa [hax, smul_smul, div_mul_cancel₀ _ hd.ne']

/--
AzimSpec may be satisfied in non-degradable situations (flyspec.ml AZIM_EXISTS).
-/
theorem azimSpec_exists {v w w1 w2 : V3} (h1 : ¬ Collinear3 v w w1) (h2 : ¬ Collinear3 v w w2) :
    ∃ θ, AzimSpec v w w1 w2 θ := by
  have hwv : w ≠ v := fun he => h1 (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hf, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hwv)
  have haxf : (w - v : V3) = dist w v • f3 := by rwa [dist_eq_norm]
  have hzf1 : zOf f1 f2 (w1 - v) ≠ 0 := (zOf_ne_zero_iff hf haxf hwv w1).mpr h1
  have hzf2 : zOf f1 f2 (w2 - v) ≠ 0 := (zOf_ne_zero_iff hf haxf hwv w2).mpr h2
  obtain ⟨θ, hθ0, hθ1, hθmain⟩ :=
    exists_angle_diff (zOf f1 f2 (w1 - v)) (zOf f1 f2 (w2 - v)) hzf1
  refine ⟨θ, hθ0, hθ1, ((w1 - v : V3) ⬝ᵥ f3) / dist w v,
    ((w2 - v : V3) ⬝ᵥ f3) / dist w v, ?_⟩
  intro e1 e2 e3 he hax hw
  have he3f : e3 = f3 := align_e3_eq hwv hax haxf
  obtain ⟨u, hu1, hu⟩ := on3_axis_change he hf he3f
  have hue : u = Complex.exp (Complex.arg u * I) := by
    have hp := (Complex.norm_mul_exp_arg_mul_I u).symm
    rwa [hu1, Complex.ofReal_one, one_mul] at hp
  have hfpol1 : zOf f1 f2 (w1 - v)
      = ‖zOf f1 f2 (w1 - v)‖ * Complex.exp (Complex.arg (zOf f1 f2 (w1 - v)) * I) :=
    (Complex.norm_mul_exp_arg_mul_I _).symm
  have hmain' := hθmain _ hfpol1
  have hz1e : zOf e1 e2 (w1 - v)
      = ‖zOf f1 f2 (w1 - v)‖ * Complex.exp
        (((Complex.arg (zOf f1 f2 (w1 - v)) + Complex.arg u : ℝ) : ℂ) * I) := by
    change (w1 - v : V3) ⬝ᵥ e1 + (w1 - v : V3) ⬝ᵥ e2 * I = _
    rw [hu (w1 - v)]
    change u * zOf f1 f2 (w1 - v) = _
    conv_lhs => rw [hue, hfpol1]
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast; ring_nf
  have hz2e : zOf e1 e2 (w2 - v)
      = ‖zOf f1 f2 (w2 - v)‖ * Complex.exp
        (((Complex.arg (zOf f1 f2 (w1 - v)) + Complex.arg u + θ : ℝ) : ℂ) * I) := by
    change (w2 - v : V3) ⬝ᵥ e1 + (w2 - v : V3) ⬝ᵥ e2 * I = _
    rw [hu (w2 - v)]
    change u * zOf f1 f2 (w2 - v) = _
    conv_lhs => rw [hue, hmain']
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast; ring_nf
  refine ⟨Complex.arg (zOf f1 f2 (w1 - v)) + Complex.arg u,
    ‖zOf f1 f2 (w1 - v)‖, ‖zOf f1 f2 (w2 - v)‖, ?_, ?_, norm_pos_iff.mpr hzf1, norm_pos_iff.mpr
      hzf2⟩
  · simpa [he3f] using rep_of_zOf he hax hwv w1 _ _ hz1e
  · simpa [he3f] using rep_of_zOf he hax hwv w2 _ _ hz2e

/--
AzimSpec witnessed the role of the only (flyspeck.ml AZIM_UNIQUE).
-/
theorem azimSpec_unique {w v w1 w2 : V3} {θ θ' : ℝ} (hwv : w ≠ v)
    (hθ : AzimSpec v w w1 w2 θ) (hθ' : AzimSpec v w w1 w2 θ') : θ = θ' := by
  obtain ⟨hb0, hb1, _, _, hframes⟩ := hθ
  obtain ⟨hb0', hb1', _, _, hframes'⟩ := hθ'
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hwv)
  have hax : (w - v : V3) = dist w v • f3 := by rwa [dist_eq_norm]
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes f1 f2 f3 hon hax hwv
  obtain ⟨ψ', r1', r2', hrep1', hrep2', hr1', hr2'⟩ := hframes' f1 f2 f3 hon hax hwv
  have hz1 : zOf f1 f2 (w1 - v) = r1 * Complex.exp (ψ * I) := zOf_of_rep hon hax hrep1
  have hz1' : zOf f1 f2 (w1 - v) = r1' * Complex.exp (ψ' * I) := zOf_of_rep hon hax hrep1'
  have hz2 : zOf f1 f2 (w2 - v) = r2 * Complex.exp (((ψ + θ : ℝ) : ℂ) * I) :=
    zOf_of_rep hon hax hrep2
  have hz2' : zOf f1 f2 (w2 - v) = r2' * Complex.exp (((ψ' + θ' : ℝ) : ℂ) * I) :=
    zOf_of_rep hon hax hrep2'
  have hnorm_eq : ∀ {z : ℂ} {a b t1 t2 : ℝ}, 0 < a → 0 < b →
      z = (a : ℂ) * Complex.exp ((t1 : ℂ) * I) →
      z = (b : ℂ) * Complex.exp ((t2 : ℂ) * I) → a = b := by
    intro z a b t1 t2 ha hb hza hzb
    have norm_side : ∀ {r t : ℝ}, 0 < r → z = (r : ℂ) * Complex.exp ((t : ℂ) * I) → ‖z‖ = r := by
      intro r t hr hzt
      rw [hzt, Complex.norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, mul_one]
    exact (norm_side ha hza).symm.trans (norm_side hb hzb)
  have key1 : r1 = r1' := hnorm_eq hr1 hr1' hz1 hz1'
  have key2 : r2 = r2' := hnorm_eq hr2 hr2' hz2 hz2'
  have hee1 : Complex.exp ((ψ : ℂ) * I) = Complex.exp ((ψ' : ℂ) * I) := by
    have h := hz1.symm.trans hz1'
    rw [← key1] at h
    exact mul_left_cancel₀ (by exact_mod_cast hr1.ne') h
  have hee2 : Complex.exp (((ψ + θ : ℝ) : ℂ) * I) = Complex.exp (((ψ' + θ' : ℝ) : ℂ) * I) := by
    have h := hz2.symm.trans hz2'
    rw [← key2] at h
    exact mul_left_cancel₀ (by exact_mod_cast hr2.ne') h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hee1
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hee2
  have hpsi : ψ = ψ' + (n : ℝ) * (2 * Real.pi) := eq_of_mul_I_eq (by rw [hn]; push_cast; ring)
  have hsum : ψ + θ = ψ' + θ' + (m : ℝ) * (2 * Real.pi) :=
    eq_of_mul_I_eq (by rw [hm]; push_cast; ring)
  have hk : θ - θ' = 2 * Real.pi * ((m - n : ℤ) : ℝ) := by
    rw [hpsi] at hsum
    push_cast
    linarith
  have hzero : (m - n : ℤ) = 0 := int_eq_zero_of_mul_two_pi hb0 hb1 hb0' hb1' hk
  rw [hzero] at hk
  simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact hk

/--
Azim in non-degradable situations is determined by spec (flyspec.ml SELECT_CONV).
-/
theorem azim_eq_of_spec {v w w1 w2 : V3} (h1 : ¬ Collinear3 v w w1) (h2 : ¬ Collinear3 v w w2)
    {θ : ℝ} (hθ : AzimSpec v w w1 w2 θ) : azim v w w1 w2 = θ := by
  classical
  have hwv : w ≠ v := fun he => h1 (collinear3_of_eq he)
  change (if Collinear3 v w w1 ∨ Collinear3 v w w2 then (0 : ℝ)
      else Classical.epsilon (AzimSpec v w w1 w2)) = θ
  split_ifs with h
  · exfalso; rcases h with h | h; exacts [h1 h, h2 h]
  · exact azimSpec_unique hwv (Classical.epsilon_spec (azimSpec_exists h1 h2)) hθ

/--
Azim takes range (lower boundary).
-/
theorem azim_nonneg (v w w1 w2 : V3) : 0 ≤ azim v w w1 w2 := by
  unfold azim
  split
  · norm_num
  · rename_i hnd
    obtain ⟨ha, hb⟩ := not_or.mp hnd
    exact (Classical.epsilon_spec (azimSpec_exists ha hb)).1

/--
Azim takes value range (upfront).
-/
theorem azim_lt_two_pi (v w w1 w2 : V3) : azim v w w1 w2 < 2 * Real.pi := by
  unfold azim
  split
  · positivity
  · rename_i hnd
    obtain ⟨ha, hb⟩ := not_or.mp hnd
    exact (Classical.epsilon_spec (azimSpec_exists ha hb)).2.1

/-- AZIM_REFL:`azim v w y y = 0`. -/
theorem azim_self (v w y : V3) : azim v w y y = 0 := by
  by_cases hcol : Collinear3 v w y
  · simp [azim, hcol]
  · have hwv : w ≠ v := fun he => hcol (collinear3_of_eq he)
    obtain ⟨f1, f2, f3, hf, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hwv)
    have haxf : (w - v : V3) = dist w v • f3 := by rwa [dist_eq_norm]
    refine azim_eq_of_spec hcol hcol ⟨le_refl 0, by positivity,
      ((y - v : V3) ⬝ᵥ f3) / dist w v, ((y - v : V3) ⬝ᵥ f3) / dist w v, ?_⟩
    intro e1 e2 e3 he hax hw
    have he3f : e3 = f3 := align_e3_eq hwv hax haxf
    have hz : zOf e1 e2 (y - v) ≠ 0 := (zOf_ne_zero_iff he hax hw y).mpr hcol
    have hpolar : zOf e1 e2 (y - v)
        = ‖zOf e1 e2 (y - v)‖ * Complex.exp (Complex.arg (zOf e1 e2 (y - v)) * I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have hrep := rep_of_zOf he hax hw y (Complex.arg (zOf e1 e2 (y - v)))
      ‖zOf e1 e2 (y - v)‖ hpolar
    refine ⟨Complex.arg (zOf e1 e2 (y - v)), ‖zOf e1 e2 (y - v)‖,
      ‖zOf e1 e2 (y - v)‖, ?_, ?_, norm_pos_iff.mpr hz, norm_pos_iff.mpr hz⟩
    · simpa [he3f] using hrep
    · simpa [he3f, add_zero] using hrep

/--
HOL flyspeck.ml: 2166 `azim` Main Theorem: Value + Full spec (r is 0 when degraded).
-/
theorem azim_master (v w w1 w2 : V3) :
    0 ≤ azim v w w1 w2 ∧ azim v w w1 w2 < 2 * Real.pi ∧
    ∃ h1 h2 : ℝ, ∀ e1 e2 e3 : V3, Orthonormal3 e1 e2 e3 →
      (w - v : V3) = dist w v • e3 → w ≠ v →
      ∃ psi r1 r2 : ℝ,
        (w1 - v : V3) = (r1 * Real.cos psi) • e1 + (r1 * Real.sin psi) • e2
          + h1 • (w - v) ∧
        (w2 - v : V3) = (r2 * Real.cos (psi + azim v w w1 w2)) • e1
          + (r2 * Real.sin (psi + azim v w w1 w2)) • e2 + h2 • (w - v) ∧
        (¬ Collinear3 v w w1 → 0 < r1) ∧ (¬ Collinear3 v w w2 → 0 < r2) := by
  refine ⟨azim_nonneg v w w1 w2, azim_lt_two_pi v w w1 w2, ?_⟩
  by_cases hwv : w = v
  · exact ⟨0, 0, fun _ _ _ _ _ hw => (hw hwv).elim⟩
  obtain ⟨f1, f2, f3, hf, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hwv)
  have haxf : (w - v : V3) = dist w v • f3 := by rwa [dist_eq_norm]
  by_cases hcol1 : Collinear3 v w w1
  · have hz : azim v w w1 w2 = 0 := by simp [azim, hcol1]
    obtain ⟨c1, hc1⟩ := (collinear3_iff_smul hwv).mp hcol1
    by_cases hcol2 : Collinear3 v w w2
    · obtain ⟨c2, hc2⟩ := (collinear3_iff_smul hwv).mp hcol2
      refine ⟨c1, c2, fun _ _ _ _ _ _ => ⟨0, 0, 0, ?_, ?_,
        fun hn => absurd hcol1 hn, fun hn => absurd hcol2 hn⟩⟩
      · simp [hc1]
      · simp [hz, hc2]
    · refine ⟨c1, ((w2 - v : V3) ⬝ᵥ f3) / dist w v, fun e1 e2 e3 he hax _ => ?_⟩
      have hzne : zOf e1 e2 (w2 - v) ≠ 0 := (zOf_ne_zero_iff he hax hwv w2).mpr hcol2
      have hrep2 := rep_of_zOf he hax hwv w2 (Complex.arg (zOf e1 e2 (w2 - v)))
        ‖zOf e1 e2 (w2 - v)‖ (Complex.norm_mul_exp_arg_mul_I _).symm
      refine ⟨Complex.arg (zOf e1 e2 (w2 - v)), 0, ‖zOf e1 e2 (w2 - v)‖, by simp [hc1], ?_,
        fun hn => absurd hcol1 hn, fun _ => norm_pos_iff.mpr hzne⟩
      simpa [hz, add_zero, align_e3_eq hwv hax haxf] using hrep2
  · by_cases hcol2 : Collinear3 v w w2
    · have hz : azim v w w1 w2 = 0 := by simp [azim, hcol2]
      obtain ⟨c2, hc2⟩ := (collinear3_iff_smul hwv).mp hcol2
      refine ⟨((w1 - v : V3) ⬝ᵥ f3) / dist w v, c2, fun e1 e2 e3 he hax _ => ?_⟩
      have hzne : zOf e1 e2 (w1 - v) ≠ 0 := (zOf_ne_zero_iff he hax hwv w1).mpr hcol1
      have hrep1 := rep_of_zOf he hax hwv w1 (Complex.arg (zOf e1 e2 (w1 - v)))
        ‖zOf e1 e2 (w1 - v)‖ (Complex.norm_mul_exp_arg_mul_I _).symm
      refine ⟨Complex.arg (zOf e1 e2 (w1 - v)), ‖zOf e1 e2 (w1 - v)‖, 0, ?_, by simp [hz, hc2],
        fun _ => norm_pos_iff.mpr hzne, fun hn => absurd hcol2 hn⟩
      simpa [align_e3_eq hwv hax haxf] using hrep1
    · have hspec : AzimSpec v w w1 w2 (azim v w w1 w2) := by
        unfold azim
        split_ifs with h
        · exfalso; rcases h with h | h; exacts [hcol1 h, hcol2 h]
        · exact Classical.epsilon_spec (azimSpec_exists hcol1 hcol2)
      obtain ⟨_, _, h1f, h2f, hframes⟩ := hspec
      exact ⟨h1f, h2f, fun e1 e2 e3 he hax hw => by
        obtain ⟨psi, r1, r2, rep1, rep2, hr1, hr2⟩ := hframes e1 e2 e3 he hax hw
        exact ⟨psi, r1, r2, rep1, rep2, fun _ => hr1, fun _ => hr2⟩⟩

end Kepler.Geom
