/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.Geometries
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Three geodesics of the half-plane are determined by their mutual position

The geodesics `k |z|² - 2 m x - n = 0` are the triples `(m, n, k)` with `m² + n k = 1`. The form
`2 m m' + n k' + k n'` has signature `(2, 1)`, and the points of the upper half-plane are the
vectors of square `-2` of one sheet of a hyperboloid (`vec`), with
`⟨vec z, vec w⟩ = -2 cosh (dist z w)`.

## Main results

* `exists_isometry`: a linear isometry of the form, or its opposite, is an isometry of the
  half-plane.
* `exists_isometry_of_gram`: three linearly independent triples are determined by their mutual
  products, up to an isometry of the half-plane and a common change of sign. The product of two
  geodesics is given by their angle, or by their distance if they do not meet.
* `exists_meet`: two perpendicular geodesics meet.
-/

@[expose] public section

namespace LeanPool.RegularTilings

namespace HalfPlane

open Real UpperHalfPlane

/-- The triples `(m, n, k)`, which describe the geodesics `k |z|² - 2 m x - n = 0`. -/
abbrev Normal := ℝ × ℝ × ℝ

/-- The bilinear form `2 m m' + n k' + k n'`, of signature `(2, 1)`. -/
noncomputable def bil : LinearMap.BilinForm ℝ Normal :=
  LinearMap.mk₂ ℝ (fun u v => 2 * u.1 * v.1 + u.2.1 * v.2.2 + u.2.2 * v.2.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem bil_apply (u v : Normal) :
    bil u v = 2 * u.1 * v.1 + u.2.1 * v.2.2 + u.2.2 * v.2.1 := rfl

/-- The vector of a point of the half-plane. -/
noncomputable def vec (z : ℍ) : Normal :=
  (-z.re / z.im, (z.re ^ 2 + z.im ^ 2) / z.im, -1 / z.im)

theorem bil_vec (v : Normal) (z : ℍ) : bil v (vec z) = form v.1 v.2.1 v.2.2 z := by
  rw [bil_apply, vec, form]
  ring

theorem bil_vec_vec (z w : ℍ) : bil (vec z) (vec w) = -2 * cosh (dist z w) := by
  have hz := z.im_ne_zero
  have hw := w.im_ne_zero
  rw [bil_apply, vec, vec, cosh_dist_eq]
  field_simp
  ring

/-- The point of a vector of square `-2` in the sheet of the points. -/
noncomputable def point (v : Normal) (h : v.2.2 < 0) : ℍ :=
  ⟨⟨v.1 / v.2.2, -1 / v.2.2⟩, div_pos_of_neg_of_neg (by norm_num) h⟩

theorem vec_point {v : Normal} (h : v.2.2 < 0) (hv : bil v v = -2) : vec (point v h) = v := by
  have h0 := h.ne
  have hre : (point v h).re = v.1 / v.2.2 := rfl
  have him : (point v h).im = -1 / v.2.2 := rfl
  rw [bil_apply] at hv
  rw [vec, hre, him]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp
  · field_simp
    linear_combination -hv / 2
  · field_simp

theorem bil_comm (u v : Normal) : bil u v = bil v u := by rw [bil_apply, bil_apply]; ring

theorem vec_injective : Function.Injective vec := fun z w h => by
  have h1 := bil_vec_vec z w
  rw [h, bil_vec_vec, dist_self, cosh_zero] at h1
  by_contra hne
  linarith [one_lt_cosh.2 (dist_ne_zero.2 hne)]

/-- A vector of square `-2` is a point up to sign; the sign is seen by pairing with a point. -/
theorem neg_of_bil_neg {v : Normal} (hv : bil v v = -2) {z : ℍ} (h : bil v (vec z) < 0) :
    v.2.2 < 0 := by
  rw [bil_apply] at hv
  rw [bil_vec, form, div_lt_iff₀ z.im_pos, zero_mul] at h
  by_contra! h0
  rcases h0.lt_or_eq with h1 | h1
  · have h2 : v.2.2 * (v.2.2 * (z.re ^ 2 + z.im ^ 2) - 2 * v.1 * z.re - v.2.1) < 0 :=
      mul_neg_of_pos_of_neg h1 h
    nlinarith [sq_nonneg (v.2.2 * z.re - v.1), sq_nonneg (v.2.2 * z.im)]
  · rw [← h1] at hv
    nlinarith [sq_nonneg v.1]

theorem exists_isometry_of_neg (T : Normal ≃ₗ[ℝ] Normal) (hT : ∀ u v, bil (T u) (T v) = bil u v)
    (h0 : bil (T (vec .I)) (vec .I) < 0) : ∃ φ : ℍ ≃ᵢ ℍ, ∀ z, vec (φ z) = T (vec z) := by
  have hsq : ∀ z, bil (vec z) (vec z) = -2 := fun z => by
    rw [bil_vec_vec, dist_self, cosh_zero, mul_one]
  have main : ∀ T : Normal ≃ₗ[ℝ] Normal, (∀ u v, bil (T u) (T v) = bil u v) →
      bil (T (vec .I)) (vec .I) < 0 → ∀ z, (T (vec z)).2.2 < 0 := by
    intro T hT h0 z
    have hI : (T (vec .I)).2.2 < 0 := neg_of_bil_neg (by rw [hT, hsq]) h0
    refine neg_of_bil_neg (z := point _ hI) (by rw [hT, hsq]) ?_
    rw [vec_point hI (by rw [hT, hsq]), hT, bil_vec_vec]
    nlinarith [one_le_cosh (dist z .I)]
  have hS : ∀ u v, bil (T.symm u) (T.symm v) = bil u v := fun u v => by
    rw [← hT, T.apply_symm_apply, T.apply_symm_apply]
  have h1 := main T hT h0
  have h2 := main T.symm hS (by rw [← hT, T.apply_symm_apply, bil_comm]; exact h0)
  let f : ℍ → ℍ := fun z => point _ (h1 z)
  let g : ℍ → ℍ := fun z => point _ (h2 z)
  have hf : ∀ z, vec (f z) = T (vec z) := fun z => vec_point (h1 z) (by rw [hT, hsq])
  have hg : ∀ z, vec (g z) = T.symm (vec z) := fun z => vec_point (h2 z) (by rw [hS, hsq])
  refine ⟨.mk' f g (fun z => vec_injective (by rw [hf, hg, T.apply_symm_apply]))
    (.of_dist_eq fun z w => ?_), hf⟩
  refine cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
  have := hT (vec z) (vec w)
  rw [← hf, ← hf, bil_vec_vec, bil_vec_vec] at this
  linarith

/-- The linear isometries of the form act on the half-plane by isometries, up to a sign. -/
theorem exists_isometry (T : Normal ≃ₗ[ℝ] Normal) (hT : ∀ u v, bil (T u) (T v) = bil u v) :
    (∃ φ : ℍ ≃ᵢ ℍ, ∀ z, vec (φ z) = T (vec z)) ∨
      ∃ φ : ℍ ≃ᵢ ℍ, ∀ z, vec (φ z) = -T (vec z) := by
  rcases lt_trichotomy (bil (T (vec .I)) (vec .I)) 0 with h | h | h
  · exact .inl (exists_isometry_of_neg T hT h)
  · exfalso
    have h1 : bil (T (vec .I)) (T (vec .I)) = -2 := by
      rw [hT, bil_vec_vec, dist_self, cosh_zero, mul_one]
    rw [bil_vec, form] at h
    rw [bil_apply] at h1
    have h2 : (.I : ℍ).re = 0 := rfl
    have h3 : (.I : ℍ).im = 1 := rfl
    rw [h2, h3] at h
    have h4 : (T (vec .I)).2.1 = (T (vec .I)).2.2 := by linarith
    rw [h4] at h1
    nlinarith [sq_nonneg (T (vec .I)).1, sq_nonneg (T (vec .I)).2.2]
  · refine .inr ?_
    have := exists_isometry_of_neg (T.trans (LinearEquiv.neg ℝ))
      (fun u v => by simp [hT]) (by simpa using h)
    simpa using this

/-- **Three geodesics are determined by their mutual angles and distances.** -/
theorem exists_isometry_of_gram {v w : Fin 3 → Normal} (hv : LinearIndependent ℝ v)
    (hw : LinearIndependent ℝ w) (h : ∀ i j, bil (v i) (v j) = bil (w i) (w j)) :
    (∃ φ : ℍ ≃ᵢ ℍ, ∀ i z, bil (w i) (vec (φ z)) = bil (v i) (vec z)) ∨
      ∃ φ : ℍ ≃ᵢ ℍ, ∀ i z, bil (w i) (vec (φ z)) = -bil (v i) (vec z) := by
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ Normal := by simp [Normal]
  let bv := basisOfLinearIndependentOfCardEqFinrank hv hc
  let bw := basisOfLinearIndependentOfCardEqFinrank hw hc
  let T := bv.equiv bw (.refl _)
  have hb : ∀ i, T (v i) = w i := fun i => by
    have := bv.equiv_apply (b' := bw) i (.refl _)
    simpa [bv, bw] using this
  have hT : ∀ u u', bil (T u) (T u') = bil u u' := by
    have : bil.compl₁₂ T.toLinearMap T.toLinearMap = bil := by
      refine LinearMap.BilinForm.ext_basis bv fun i j => ?_
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, bv,
        coe_basisOfLinearIndependentOfCardEqFinrank, hb]
      exact (h i j).symm
    intro u u'
    exact LinearMap.congr_fun₂ this u u'
  refine (exists_isometry T hT).imp ?_ ?_ <;> rintro ⟨φ, hφ⟩ <;> refine ⟨φ, fun i z => ?_⟩
  · rw [hφ, ← hb, hT]
  · rw [hφ, map_neg, ← hb, hT]

theorem eq_zero_of_bil {u : Normal} (h : ∀ v, bil u v = 0) : u = 0 := by
  have h1 := h (1, 0, 0)
  have h2 := h (0, 1, 0)
  have h3 := h (0, 0, 1)
  simp only [bil_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
  exact Prod.ext (by simpa using h1) (Prod.ext h3 h2)

/-- Three vectors whose Gram matrix is invertible are linearly independent. -/
theorem linearIndependent_of_det {v : Fin 3 → Normal}
    (h : (Matrix.of fun i j => bil (v i) (v j)).det ≠ 0) : LinearIndependent ℝ v := by
  refine Fintype.linearIndependent_iff.2 fun g hg => congrFun ?_
  refine Matrix.eq_zero_of_vecMul_eq_zero h (funext fun j => ?_)
  have h1 := congrArg (fun u => bil u (v j)) hg
  simpa [Matrix.vecMul, dotProduct, LinearMap.sum_apply] using h1

/-- On the points, the sign of the pairing with a vector of negative square is constant. -/
theorem bil_vec_pos {u : Normal} (hu : bil u u < 0) {z : ℍ} (hz : 0 < bil u (vec z)) (w : ℍ) :
    0 < bil u (vec w) := by
  set c := √(2 / -bil u u) with hc
  have hc0 : 0 < c := sqrt_pos.2 (div_pos two_pos (neg_pos.2 hu))
  have hc2 : c ^ 2 * bil u u = -2 := by
    rw [hc, sq_sqrt (div_pos two_pos (neg_pos.2 hu)).le]
    have := hu.ne
    field_simp
  have h1 : bil (-c • u) (-c • u) = -2 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination hc2
  have h2 : ∀ w, bil (-c • u) (vec w) = -c * bil u (vec w) := fun w => by simp
  have h3 := neg_of_bil_neg h1 (z := z) (by rw [h2]; nlinarith)
  have h4 := h2 w
  rw [← vec_point h3 h1, bil_vec_vec] at h4
  have h5 := one_le_cosh (dist (point _ h3) w)
  by_contra! h6
  nlinarith

/-- Two orthogonal vectors of square `2` are orthogonal to a point, and every vector orthogonal to
them is proportional to it: two perpendicular geodesics meet. -/
theorem exists_meet {u v : Normal} (hu : bil u u = 2) (hv : bil v v = 2) (huv : bil u v = 0) :
    ∃ z, bil u (vec z) = 0 ∧ bil v (vec z) = 0 ∧
      ∀ x, bil x u = 0 → bil x v = 0 → ∃ c : ℝ, x = c • vec z := by
  let w : Normal := ((u.2.1 * v.2.2 - u.2.2 * v.2.1) / 2, u.1 * v.2.1 - u.2.1 * v.1,
    u.2.2 * v.1 - u.1 * v.2.2)
  have h1 : bil u w = 0 := by rw [bil_apply]; simp only [w]; ring
  have h2 : bil v w = 0 := by rw [bil_apply]; simp only [w]; ring
  have h3 : bil w w = -2 := by
    rw [bil_apply] at hu hv huv
    have : bil w w = -(bil u u * bil v v - bil u v ^ 2) / 2 := by
      simp only [bil_apply, w]; ring
    rw [this, bil_apply u u, bil_apply v v, bil_apply u v, hu, hv, huv]
    norm_num
  obtain ⟨z, e, he, hz⟩ : ∃ z, ∃ e : ℝ, e ≠ 0 ∧ vec z = e • w := by
    have h4 : w.2.2 ≠ 0 := by
      intro h0
      rw [bil_apply, h0] at h3
      nlinarith [sq_nonneg w.1]
    rcases h4.lt_or_gt with h4 | h4
    · exact ⟨point w h4, 1, one_ne_zero, by rw [vec_point h4 h3, one_smul]⟩
    · have h5 : (-w).2.2 < 0 := by simpa using h4
      refine ⟨point (-w) h5, -1, by norm_num, ?_⟩
      rw [vec_point h5 (by simpa using h3), neg_one_smul]
  have h4 : bil u (vec z) = 0 := by rw [hz, map_smul, h1, smul_zero]
  have h5 : bil v (vec z) = 0 := by rw [hz, map_smul, h2, smul_zero]
  have h6 : bil (vec z) (vec z) = -2 := by rw [bil_vec_vec, dist_self, cosh_zero, mul_one]
  refine ⟨z, h4, h5, fun x hxu hxv => ⟨-bil x (vec z) / 2, ?_⟩⟩
  have hli : LinearIndependent ℝ ![u, v, vec z] := by
    refine linearIndependent_of_det ?_
    have h7 : bil v u = 0 := (bil_comm v u).trans huv
    have h8 : bil (vec z) u = 0 := (bil_comm _ _).trans h4
    have h9 : bil (vec z) v = 0 := (bil_comm _ _).trans h5
    rw [Matrix.det_fin_three]
    simp [hu, hv, huv, h4, h5, h6, h7, h8, h9]
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Normal])
  rw [← sub_eq_zero]
  refine eq_zero_of_bil fun y => ?_
  have : bil (x - (-bil x (vec z) / 2) • vec z) = 0 := by
    refine b.ext fun i => ?_
    rw [LinearMap.zero_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i
    · simp [hxu, (bil_comm (vec z) u).trans h4]
    · simp [hxv, (bil_comm (vec z) v).trans h5]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, h6, smul_eq_mul]
      ring
  rw [this, LinearMap.zero_apply]

end HalfPlane

end LeanPool.RegularTilings
