/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.Geometries
public import LeanPool.RegularTilings.MirrorSystem
public import LeanPool.RegularTilings.Schlafli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The triangle of the Schläfli symbol `{p, q}`

For `p, q ≠ 1`, an infinite order being written `0`, the reflections in the sides of a triangle with
the angles `π / p`, `π / 2`, `π / q` satisfy the relations of `schlafliMatrix`. The triangle is on
the sphere, in the plane or in the upper half-plane according to the sign of
`1 / p + 1 / q - 1 / 2`. Its sides are numbered `0, 1, 2`; the sides `0` and `1` make the angle
`π / p`, the sides `1` and `2` the angle `π / q`, the sides `0` and `2` a right angle. For an
infinite order the two sides are parallel in the plane, and have a common end in the upper
half-plane.

## Main results

* `sphMirrors`, `planeMirrors`, `hypMirrors`: the three systems of mirrors, and
  `sphMirrors_isTame`, `planeMirrors_isTame`, `hypMirrors_isTame`.
* `exists_mirrors`: the three cases together.
* `isSpherical_of_normals`, `isEuclidean_of_normals`: conversely, if three great circles without a
  common point, or three lines, make these angles, the symbol is spherical, or Euclidean.

The converse for the upper half-plane is in `LeanPool.RegularTilings.Uniqueness`.
-/

@[expose] public section

namespace LeanPool.RegularTilings

open Real

variable {p q : ℕ} (hp : p ≠ 1) (hq : q ≠ 1)

/-- The numbers `2 cos (π / mᵢⱼ)` for the triangle with angles `π/p`, `π/2`, `π/q`. -/
theorem two_mul_cos (i j : Fin 3) : 2 * cos (π / schlafliMatrix hp hq i j) =
    !![-2, coeff p, 0; coeff p, -2, coeff q; 0, coeff q, -2] i j := by
  fin_cases i <;> fin_cases j
  · change 2 * cos (π / (1 : ℕ)) = -2; simp
  · rfl
  · change 2 * cos (π / (2 : ℕ)) = 0; simp
  · rfl
  · change 2 * cos (π / (1 : ℕ)) = -2; simp
  · rfl
  · change 2 * cos (π / (2 : ℕ)) = 0; simp
  · rfl
  · change 2 * cos (π / (1 : ℕ)) = -2; simp

/-- The vertices of the triangle, listed. -/
theorem exists_vertex {X : Type*} {f : Fin 3 → X → ℝ}
    (h02 : ∃ x, f 0 x = 0 ∧ f 2 x = 0 ∧ 0 < f 1 x)
    (h12 : q ≠ 0 → ∃ x, f 1 x = 0 ∧ f 2 x = 0 ∧ 0 < f 0 x)
    (h01 : p ≠ 0 → ∃ x, f 0 x = 0 ∧ f 1 x = 0 ∧ 0 < f 2 x) (i j : Fin 3) (hij : i ≠ j)
    (hM : schlafliMatrix hp hq i j ≠ 0) :
    ∃ x, f i x = 0 ∧ f j x = 0 ∧ ∀ k, k ≠ i → k ≠ j → 0 < f k x := by
  have key : ∀ i j k : Fin 3, (∀ l, l ≠ i → l ≠ j → l = k) →
      (∃ x, f i x = 0 ∧ f j x = 0 ∧ 0 < f k x) →
      ∃ x, f i x = 0 ∧ f j x = 0 ∧ ∀ k, k ≠ i → k ≠ j → 0 < f k x :=
    fun i j k hk ⟨x, h1, h2, h3⟩ => ⟨x, h1, h2, fun l hl hl' => hk l hl hl' ▸ h3⟩
  have swap : ∀ i j k : Fin 3, (∃ x, f i x = 0 ∧ f j x = 0 ∧ 0 < f k x) →
      ∃ x, f j x = 0 ∧ f i x = 0 ∧ 0 < f k x :=
    fun i j k ⟨x, h1, h2, h3⟩ => ⟨x, h2, h1, h3⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key 0 1 2 (by decide) (h01 hM)
  · exact key 0 2 1 (by decide) h02
  · exact key 1 0 2 (by decide) (swap 0 1 2 (h01 hM))
  · exact absurd rfl hij
  · exact key 1 2 0 (by decide) (h12 hM)
  · exact key 2 0 1 (by decide) (swap 0 2 1 h02)
  · exact key 2 1 0 (by decide) (swap 1 2 0 (h12 hM))
  · exact absurd rfl hij

/-- Two sides of the triangle have at most one common point, listed. -/
theorem eq_of_sides {X : Type*} {f : Fin 3 → X → ℝ} {x y : X}
    (h02 : f 0 x = 0 → f 2 x = 0 → f 0 y = 0 → f 2 y = 0 → x = y)
    (h12 : f 1 x = 0 → f 2 x = 0 → f 1 y = 0 → f 2 y = 0 → x = y)
    (h01 : f 0 x = 0 → f 1 x = 0 → f 0 y = 0 → f 1 y = 0 → x = y) (i j : Fin 3) (hij : i ≠ j)
    (hi : f i x = 0) (hj : f j x = 0) (hi' : f i y = 0) (hj' : f j y = 0) : x = y := by
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h01 hi hj hi' hj', h02 hi hj hi' hj', h01 hj hi hj' hi',
    absurd rfl hij, h12 hi hj hi' hj', h02 hj hi hj' hi', h12 hj hi hj' hi', absurd rfl hij]

/-! ### The upper half-plane -/

section HalfPlane

variable (h : 4 < coeff p ^ 2 + coeff q ^ 2)

/-- `√(cos²(π/p) + cos²(π/q) - 1)`. -/
noncomputable def hypT (p q : ℕ) : ℝ := √((coeff p ^ 2 + coeff q ^ 2) / 4 - 1)

include h in
theorem hypT_pos : 0 < hypT p q := sqrt_pos.2 (by linarith)

include h in
theorem hypT_sq : hypT p q ^ 2 = (coeff p / 2) ^ 2 + (coeff q / 2) ^ 2 - 1 := by
  rw [hypT, sq_sqrt (by linarith)]
  ring

/-- The matrix entries of the three mirrors in the half-plane. -/
noncomputable def hypCoef (p q : ℕ) : Fin 3 → ℝ × ℝ × ℝ :=
  HalfPlane.coef (coeff p / 2) (coeff q / 2) (hypT p q)

include h in
theorem hypCoef_eq (i : Fin 3) :
    (hypCoef p q i).1 ^ 2 + (hypCoef p q i).2.1 * (hypCoef p q i).2.2 = 1 := by
  have ht := hypT_sq h
  fin_cases i
  · change (0 : ℝ) ^ 2 + 1 * 1 = 1; norm_num
  · change (coeff q / 2) ^ 2 + (-(coeff p / 2) - hypT p q) * (-(coeff p / 2) + hypT p q) = 1
    linear_combination -ht
  · change (-1 : ℝ) ^ 2 + 0 * 0 = 1; norm_num

/-- **The hyperbolic triangle**: three geodesics of the half-plane making the angles `π/p`, `π/2`,
`π/q` (an angle `0`, that is, a common end, for an infinite order). -/
noncomputable def hypMirrors : MirrorSystem (schlafliMatrix hp hq) UpperHalfPlane where
  f := HalfPlane.eqn (coeff p / 2) (coeff q / 2) (hypT p q)
  r i := HalfPlane.mirror (hypCoef_eq h i)
  f_r i j x := by
    rw [HalfPlane.mirror_apply, HalfPlane.eqn, HalfPlane.form_smul, two_mul_cos, sub_eq_add_neg,
      ← neg_mul]
    congr 2
    have ht := hypT_sq h
    fin_cases i <;> fin_cases j <;>
      simp only [hypCoef, HalfPlane.coef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | ring1 | linear_combination -2 * ht | linear_combination 2 * ht
  ext _ _ := HalfPlane.eqn_ext (hypT_pos h)

theorem hypMirrors_isTame : (hypMirrors hp hq h).IsTame where
  cont _ := HalfPlane.continuous_form
  nonempty := by
    refine HalfPlane.eqn_interior ?_ ?_ (hypT_pos h) ?_
    · linarith [coeff_le_two p]
    · linarith [coeff_le_two q]
    · have h1 := coeff_le_two q
      have h2 := coeff_le_two p
      have h3 := coeff_nonneg hq
      have h4 := coeff_nonneg hp
      refine (sq_le_one_iff₀ (hypT_pos h).le).1 ?_
      rw [hypT_sq h]
      nlinarith
  exists_eq_zero i := HalfPlane.exists_form_eq_zero (hypCoef_eq h i)
  nearer i _ _ := HalfPlane.dist_mirror_lt (hypCoef_eq h i)
  ne_zero := HalfPlane.eqn_ne_zero (hypT_pos h)
  vertex := exists_vertex hp hq (HalfPlane.vertex_zero_two (hypT_pos h))
    (fun h0 => HalfPlane.vertex_one_two (by linarith [coeff_nonneg hp]) (half_coeff_sq_lt h0 hq)
      (hypT_pos h) (hypT_sq h))
    (fun h0 => HalfPlane.vertex_zero_one (half_coeff_sq_lt h0 hp) (by linarith [coeff_nonneg hq])
      (hypT_pos h) (hypT_sq h))
  unique i j x y hij _ _ :=
    let ⟨h1, h2, h3⟩ := HalfPlane.eqn_unique (hypT_pos h) x y
    eq_of_sides h1 h2 h3 i j hij

end HalfPlane

/-! ### The plane -/

section Plane

variable (h : coeff p ^ 2 + coeff q ^ 2 = 4)

include h in
theorem planeCoef_eq (i : Fin 3) : (Plane.coef (coeff p / 2) (coeff q / 2) i).1 ^ 2 +
    (Plane.coef (coeff p / 2) (coeff q / 2) i).2.1 ^ 2 = 1 := by
  fin_cases i
  · change (0 : ℝ) ^ 2 + 1 ^ 2 = 1; norm_num
  · change (-(coeff q / 2)) ^ 2 + (-(coeff p / 2)) ^ 2 = 1
    linear_combination h / 4
  · change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num

/-- **The Euclidean triangle**: three lines of the plane making the angles `π/p`, `π/2`, `π/q` (two
parallel lines for an infinite order). -/
noncomputable def planeMirrors : MirrorSystem (schlafliMatrix hp hq) ℂ where
  f := Plane.eqn (coeff p / 2) (coeff q / 2)
  r i := Plane.mirror (planeCoef_eq h i) (Plane.coef (coeff p / 2) (coeff q / 2) i).2.2
  f_r i j x := by
    rw [Plane.mirror_apply, Plane.eqn, Plane.form_refl, two_mul_cos, sub_eq_add_neg, ← neg_mul]
    congr 2
    fin_cases i <;> fin_cases j <;>
      simp only [Plane.coef, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | ring1 | linear_combination -h / 2
  ext _ _ := Plane.eqn_ext

theorem planeMirrors_isTame : (planeMirrors hp hq h).IsTame where
  cont _ := Plane.continuous_form
  nonempty := Plane.eqn_interior (by linarith [coeff_le_two p]) (by linarith [coeff_le_two q])
  exists_eq_zero i := by
    fin_cases i
    · exact ⟨0, by simp [planeMirrors, Plane.eqn_zero]⟩
    · refine ⟨⟨coeff q / 2, coeff p / 2⟩, (Plane.eqn_one _ _ _).trans ?_⟩
      change 1 - coeff q / 2 * (coeff q / 2) - coeff p / 2 * (coeff p / 2) = 0
      linear_combination -h / 4
    · exact ⟨0, by simp [planeMirrors, Plane.eqn_two]⟩
  nearer i _ _ := Plane.dist_mirror_lt (planeCoef_eq h i)
  ne_zero := Plane.eqn_ne_zero
  vertex := by
    have key : ∀ x y : ℝ, 0 ≤ x → x ^ 2 + y ^ 2 = 4 → (y / 2) ^ 2 < 1 → 0 < x / 2 := by
      intro x y hx h1 h2
      rcases hx.lt_or_eq with h3 | rfl
      · linarith
      · linarith
    refine exists_vertex hp hq Plane.vertex_zero_two ?_ ?_
    · exact fun h0 => Plane.vertex_one_two (key _ _ (coeff_nonneg hp) h (half_coeff_sq_lt h0 hq))
    · exact fun h0 => Plane.vertex_zero_one
        (key _ _ (coeff_nonneg hq) ((add_comm _ _).trans h) (half_coeff_sq_lt h0 hp))
  unique i j x y hij _ _ :=
    let ⟨h1, h2, h3⟩ := Plane.eqn_unique x y
    eq_of_sides h1 h2 h3 i j hij

end Plane

/-! ### The sphere -/

section Sphere

variable (h : coeff p ^ 2 + coeff q ^ 2 < 4)

/-- `√(1 - cos²(π/p) - cos²(π/q))`. -/
noncomputable def sphT (p q : ℕ) : ℝ := √(1 - (coeff p ^ 2 + coeff q ^ 2) / 4)

include h in
theorem sphT_pos : 0 < sphT p q := sqrt_pos.2 (by linarith)

include h in
theorem sphT_sq : sphT p q ^ 2 = 1 - (coeff p / 2) ^ 2 - (coeff q / 2) ^ 2 := by
  rw [sphT, sq_sqrt (by linarith)]
  ring

/-- The unit normals of the three mirrors on the sphere. -/
noncomputable def sphCoef (p q : ℕ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  Sphere.coef (coeff p / 2) (coeff q / 2) (sphT p q)

include h in
theorem inner_sphCoef (i j : Fin 3) : 2 * inner ℝ (sphCoef p q i) (sphCoef p q j) =
    -(!![-2, coeff p, 0; coeff p, -2, coeff q; 0, coeff q, -2] i j : ℝ) := by
  have ht := sphT_sq h
  fin_cases i <;> fin_cases j <;>
    simp only [sphCoef, Sphere.coef, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | ring1 | linear_combination 2 * ht

include h in
theorem sphCoef_eq (i : Fin 3) : inner ℝ (sphCoef p q i) (sphCoef p q i) = (1 : ℝ) := by
  have h1 := inner_sphCoef h i i
  have h2 : (!![-2, coeff p, 0; coeff p, -2, coeff q; 0, coeff q, -2] i i : ℝ) = -2 := by
    fin_cases i <;> rfl
  linarith

/-- **The spherical triangle**: three great circles making the angles `π/p`, `π/2`, `π/q`. -/
noncomputable def sphMirrors : MirrorSystem (schlafliMatrix hp hq) Sphere.S2 where
  f := Sphere.eqn (coeff p / 2) (coeff q / 2) (sphT p q)
  r i := Sphere.mirror (sphCoef_eq h i)
  f_r i j x := by
    rw [Sphere.mirror_apply, Sphere.eqn, Sphere.form_refl, two_mul_cos]
    have := inner_sphCoef h i j
    rw [sphCoef] at *
    rw [this, sub_eq_add_neg, neg_mul, neg_neg]
    rfl
  ext _ _ := Sphere.eqn_ext (sphT_pos h)

theorem sphMirrors_isTame : (sphMirrors hp hq h).IsTame where
  cont _ := Sphere.continuous_form
  nonempty := Sphere.eqn_interior (sphT_pos h)
  exists_eq_zero i := by
    obtain ⟨x, h1, h2, -⟩ := Sphere.vertex_one_two (a := coeff p / 2) (b := coeff q / 2)
      (sphT_pos h)
    obtain ⟨y, h0, -, -⟩ := Sphere.vertex_zero_one (a := coeff p / 2) (b := coeff q / 2)
      (sphT_pos h)
    fin_cases i
    exacts [⟨y, h0⟩, ⟨x, h1⟩, ⟨x, h2⟩]
  nearer i _ _ := Sphere.dist_mirror_lt (sphCoef_eq h i)
  ne_zero := Sphere.eqn_ne_zero (sphT_pos h)
  vertex := exists_vertex hp hq (Sphere.vertex_zero_two (sphT_pos h))
    (fun _ => Sphere.vertex_one_two (sphT_pos h)) (fun _ => Sphere.vertex_zero_one (sphT_pos h))
  unique i j x y hij hx hy :=
    let ⟨h1, h2, h3⟩ := Sphere.eqn_unique (sphT_pos h) hx hy
    eq_of_sides h1 h2 h3 i j hij

end Sphere

/-! ### The three cases -/

/-- For `p, q ≠ 1` there are three great circles of the sphere, three lines of the plane or three
geodesics of the upper half-plane making the angles `π / p`, `π / 2`, `π / q`, according to the sign
of `1 / p + 1 / q - 1 / 2`, and the reflections in them satisfy the conditions of
`MirrorSystem.IsTame`. -/
theorem exists_mirrors (hp : p ≠ 1) (hq : q ≠ 1) :
    (IsSpherical p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) Sphere.S2, S.IsTame) ∧
      (IsEuclidean p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) ℂ, S.IsTame) ∧
      (IsHyperbolic p q →
        ∃ S : MirrorSystem (schlafliMatrix hp hq) UpperHalfPlane, S.IsTame) :=
  ⟨fun h => ⟨_, sphMirrors_isTame hp hq ((isSpherical_iff_coeff hp hq).1 h)⟩,
    fun h => ⟨_, planeMirrors_isTame hp hq ((isEuclidean_iff_coeff hp hq).1 h)⟩,
    fun h => ⟨_, hypMirrors_isTame hp hq ((isHyperbolic_iff_coeff hp hq).1 h)⟩⟩

/-- If three great circles, not all through the same point, make the
angles `π/p`, `π/2`, `π/q`, then `{p, q}` is spherical. -/
theorem isSpherical_of_normals (n : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hn : ∀ i j, inner ℝ (n i) (n j) = -cos (π / schlafliMatrix hp hq i j))
    (h0 : ∀ x : Sphere.S2, ∃ i, Sphere.form (n i) x ≠ 0) : IsSpherical p q := by
  refine (isSpherical_iff_coeff hp hq).2 ?_
  let N : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => n i j
  have hG : N * N.transpose = !![1, -(coeff p / 2), 0; -(coeff p / 2), 1, -(coeff q / 2);
      0, -(coeff q / 2), 1] := by
    ext i j
    have h1 : (N * N.transpose) i j = inner ℝ (n i) (n j) := by
      simp only [Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, N,
        Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h2 := two_mul_cos hp hq i j
    rw [h1, hn, ← mul_div_cancel_left₀ (cos _) (two_ne_zero' ℝ), h2]
    fin_cases i <;> fin_cases j <;> simp
  have hd : N.det ^ 2 = 1 - (coeff p ^ 2 + coeff q ^ 2) / 4 := by
    have h1 := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    rw [pow_two, h1, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hne : N.det ≠ 0 := by
    intro h1
    obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    have hv' : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      by_contra! h2
      have h3 := sq_nonneg (v 0)
      have h4 := sq_nonneg (v 1)
      have h5 := sq_nonneg (v 2)
      have h6 : ∀ i, v i ^ 2 = 0 := by
        intro i
        fin_cases i
        exacts [(by linarith : v 0 ^ 2 = 0), (by linarith : v 1 ^ 2 = 0),
          (by linarith : v 2 ^ 2 = 0)]
      exact hv (funext fun i => (pow_eq_zero_iff two_ne_zero).1 (h6 i))
    obtain ⟨c, -, x, hx0, hx1, hx2⟩ := Sphere.exists_pos_mul hv'
    obtain ⟨i, hi⟩ := h0 x
    refine hi ?_
    have h2 := congrFun hNv i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, N, Matrix.of_apply,
      Pi.zero_apply] at h2
    simp only [Sphere.form, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, hx0, hx1, hx2]
    linear_combination c * h2
  have := pow_pos (abs_pos.2 hne) 2
  rw [sq_abs, hd] at this
  linarith

/-- If three lines of the plane make the angles `π/p`, `π/2`, `π/q`,
then `{p, q}` is Euclidean. -/
theorem isEuclidean_of_normals (u v : Fin 3 → ℝ)
    (hn : ∀ i j, u i * u j + v i * v j = -cos (π / schlafliMatrix hp hq i j)) :
    IsEuclidean p q := by
  refine (isEuclidean_iff_coeff hp hq).2 ?_
  have key : ∀ i j, 2 * (u i * u j + v i * v j) =
      -(!![-2, coeff p, 0; coeff p, -2, coeff q; 0, coeff q, -2] i j : ℝ) := fun i j => by
    rw [hn, ← two_mul_cos hp hq]; ring
  have h00 : 2 * (u 0 * u 0 + v 0 * v 0) = -(-2) := key 0 0
  have h22 : 2 * (u 2 * u 2 + v 2 * v 2) = -(-2) := key 2 2
  have h11 : 2 * (u 1 * u 1 + v 1 * v 1) = -(-2) := key 1 1
  have h02 : 2 * (u 0 * u 2 + v 0 * v 2) = -0 := key 0 2
  have h01 : 2 * (u 0 * u 1 + v 0 * v 1) = -coeff p := key 0 1
  have h12 : 2 * (u 1 * u 2 + v 1 * v 2) = -coeff q := key 1 2
  have hN : !![u 0, v 0; u 2, v 2] * !![u 0, u 2; v 0, v 2] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, show u 0 * u 0 + v 0 * v 0 = 1 by linarith,
      show u 0 * u 2 + v 0 * v 2 = 0 by linarith, show u 2 * u 0 + v 2 * v 0 = 0 by linarith,
      show u 2 * u 2 + v 2 * v 2 = 1 by linarith]
  rw [mul_eq_one_comm, Matrix.mul_fin_two, Matrix.one_fin_two] at hN
  have h1 : u 0 * u 0 + u 2 * u 2 = 1 := congrFun (congrFun hN 0) 0
  have h2 : u 0 * v 0 + u 2 * v 2 = 0 := congrFun (congrFun hN 0) 1
  have h3 : v 0 * v 0 + v 2 * v 2 = 1 := congrFun (congrFun hN 1) 1
  rw [show coeff p = -(2 * (u 0 * u 1 + v 0 * v 1)) by linarith,
    show coeff q = -(2 * (u 1 * u 2 + v 1 * v 2)) by linarith]
  linear_combination 4 * u 1 ^ 2 * h1 + 8 * u 1 * v 1 * h2 + 4 * v 1 ^ 2 * h3 + 2 * h11

end LeanPool.RegularTilings
