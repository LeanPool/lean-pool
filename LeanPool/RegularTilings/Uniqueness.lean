/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.Hyperboloid
public import LeanPool.RegularTilings.Tiling
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The tiling of type `{p, q}` is unique

Two tilings of type `{p, q}` whose mirrors are great circles, lines or geodesics differ by an
isometry of the sphere or of the upper half-plane, and by a similarity of the plane.

## Main results

* `HalfPlane.isHyperbolic_of_normals`: if three geodesics of the upper half-plane without a common
  point make the angles `π/p`, `π/2`, `π/q`, then `{p, q}` is hyperbolic.
* `Sphere.existsUnique_isometry`, `HalfPlane.existsUnique_isometry`, `Plane.exists_similarity`: the
  isometry, or the similarity, which carries the equations of one system of mirrors to those of the
  other.
* `tiling_unique`: it carries the action, the triangles, the edges and the vertices of one tiling to
  those of the other.
* `HalfPlane.cosh_dist_mul_sin`, `HalfPlane.cosh_dist_centre_mul_sin`,
  `HalfPlane.cosh_dist_centre_vertex`, `HalfPlane.cosh_edge`: the half-edge, the radii of the
  inscribed and of the circumscribed circle of a face, and the edge in the hyperbolic case.
-/

@[expose] public section

namespace LeanPool.RegularTilings

open Real

/-! ### Transport of a system of mirrors -/

namespace MirrorSystem

variable {B W X Y : Type*} [Group W] {M : CoxeterMatrix B} [MetricSpace X] [MetricSpace Y]
  {S : MirrorSystem M X} {S' : MirrorSystem M Y} (cs : CoxeterSystem M W) {φ : X ≃ Y} {r : ℝ}
  (h : ∀ i x, S'.f i (φ x) = r * S.f i x)

include h

/-- A map which carries the equations of the mirrors to those of another system, up to a factor,
commutes with the action of the Coxeter group. -/
theorem map_act (w : W) (x : X) : φ (S.act cs w x) = S'.act cs w (φ x) := by
  induction w using cs.simple_induction generalizing x with
  | simple i =>
    rw [act_simple, act_simple]
    refine S'.ext _ _ fun j => ?_
    rw [h, S.f_r, S'.f_r, h, h]
    ring
  | one => simp
  | mul w w' h h' => rw [act_mul_apply, act_mul_apply, h, h']

theorem image_chamber (hr : 0 < r) : φ '' S.chamber = S'.chamber := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [φ.injective.mem_set_image]
  exact forall_congr' fun i => by rw [h, mul_nonneg_iff_of_pos_left hr]

theorem map_cells (hr : 0 < r) (J : Set B) : φ '' S.cells cs J = S'.cells cs J := by
  have hc : ∀ x, φ x ∈ S'.chamber ↔ x ∈ S.chamber := fun x => by
    rw [← image_chamber h hr, φ.injective.mem_set_image]
  have h0 : ∀ i x, S'.f i (φ x) = 0 ↔ S.f i x = 0 := fun i x => by simp [h, hr.ne']
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨w, y, hy, hJ, rfl⟩, rfl⟩
    exact ⟨w, φ y, (hc y).2 hy, fun j hj => (h0 j y).2 (hJ j hj), (map_act cs h w y).symm⟩
  · rintro _ ⟨w, y, hy, hJ, rfl⟩
    obtain ⟨x, rfl⟩ := φ.surjective y
    exact ⟨_, ⟨w, x, (hc x).1 hy, fun j hj => (h0 j x).1 (hJ j hj), rfl⟩, map_act cs h w x⟩

end MirrorSystem

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1}

theorem sin_pi_div_nonneg (m : ℕ) : 0 ≤ sin (π / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · exact sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self pi_pos.le (by exact_mod_cast h))

/-! ### The upper half-plane -/

namespace HalfPlane

open UpperHalfPlane

/-- The mirrors are geodesics of the upper half-plane, with their normalised equations. -/
def IsGeodesic {B : Type*} {M : CoxeterMatrix B} (S : MirrorSystem M ℍ) : Prop :=
  ∀ i, ∃ m n k : ℝ, ∃ h : m ^ 2 + n * k = 1, S.f i = form m n k ∧ S.r i = mirror h

theorem hypMirrors_isGeodesic (h : 4 < coeff p ^ 2 + coeff q ^ 2) :
    IsGeodesic (hypMirrors hp hq h) :=
  fun i => ⟨_, _, _, hypCoef_eq h i, rfl, rfl⟩

section Gram

variable {v : Fin 3 → Normal}
  (hv : ∀ i j, bil (v i) (v j) = -(2 * cos (π / schlafliMatrix hp hq i j)))

include hv

theorem gram : bil (v 0) (v 0) = 2 ∧ bil (v 1) (v 1) = 2 ∧ bil (v 2) (v 2) = 2 ∧
    bil (v 0) (v 1) = -coeff p ∧ bil (v 0) (v 2) = 0 ∧ bil (v 1) (v 2) = -coeff q := by
  simp only [hv, two_mul_cos]
  simp

/-- The vector orthogonal to the two perpendicular mirrors. -/
noncomputable def axis (p q : ℕ) (v : Fin 3 → Normal) : Normal :=
  v 1 + (coeff p / 2) • v 0 + (coeff q / 2) • v 2

theorem bil_axis : bil (axis p q v) (v 0) = 0 ∧ bil (axis p q v) (v 2) = 0 ∧
    bil (axis p q v) (axis p q v) = 2 - (coeff p ^ 2 + coeff q ^ 2) / 2 := by
  obtain ⟨h0, h1, h2, h01, h02, h12⟩ := gram hv
  have h10 := (bil_comm (v 1) (v 0)).trans h01
  have h20 := (bil_comm (v 2) (v 0)).trans h02
  have h21 := (bil_comm (v 2) (v 1)).trans h12
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [axis, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0,
      h1, h2, h01, h02, h12, h10, h20, h21] <;> ring

theorem four_lt_of_gram (h0 : ∀ z, ∃ i, bil (v i) (vec z) ≠ 0) :
    4 < coeff p ^ 2 + coeff q ^ 2 := by
  obtain ⟨g0, -, g2, -, g02, -⟩ := gram hv
  obtain ⟨a0, a2, ha⟩ := bil_axis hv
  obtain ⟨z, h1, h2, h3⟩ := exists_meet g0 g2 g02
  obtain ⟨c, hc⟩ := h3 _ a0 a2
  have hz : bil (vec z) (vec z) = -2 := by rw [bil_vec_vec, dist_self, cosh_zero, mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := h0 z
    have h4 : bil (axis p q v) (vec z) = bil (v 1) (vec z) := by
      simp only [axis, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h1, h2, mul_zero, add_zero]
    rw [hc, zero_smul, map_zero, LinearMap.zero_apply] at h4
    fin_cases i
    exacts [hi h1, hi h4.symm, hi h2]
  rw [hc] at ha
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hz] at ha
  have := pow_pos (abs_pos.2 hc0) 2
  rw [sq_abs] at this
  nlinarith

theorem linearIndependent_of_gram (h : 4 < coeff p ^ 2 + coeff q ^ 2) :
    LinearIndependent ℝ v := by
  refine linearIndependent_of_det ?_
  obtain ⟨h0, h1, h2, h01, h02, h12⟩ := gram hv
  have h10 := (bil_comm (v 1) (v 0)).trans h01
  have h20 := (bil_comm (v 2) (v 0)).trans h02
  have h21 := (bil_comm (v 2) (v 1)).trans h12
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, h0, h1, h2, h01, h02, h12, h10, h20, h21]
  intro h3
  linarith

/-- The distance in terms of the values of the equations of the mirrors. -/
theorem cosh_dist_eq_of_gram (h : 4 < coeff p ^ 2 + coeff q ^ 2) (z w : ℍ) :
    cosh (dist z w) = bil (axis p q v) (vec z) * bil (axis p q v) (vec w) /
        (coeff p ^ 2 + coeff q ^ 2 - 4) -
      (bil (v 0) (vec z) * bil (v 0) (vec w) + bil (v 2) (vec z) * bil (v 2) (vec w)) / 4 := by
  obtain ⟨g0, g1, g2, g01, g02, g12⟩ := gram hv
  obtain ⟨a0, a2, ha⟩ := bil_axis hv
  have g20 := (bil_comm (v 2) (v 0)).trans g02
  set u := axis p q v with hu
  set s := coeff p ^ 2 + coeff q ^ 2 - 4 with hs
  have hs0 : s ≠ 0 := by rw [hs]; linarith
  have hw : vec w = (bil (v 0) (vec w) / 2) • v 0 + (bil (v 2) (vec w) / 2) • v 2 -
      (2 * bil u (vec w) / s) • u := by
    rw [← sub_eq_zero]
    refine eq_zero_of_bil fun y => ?_
    have hc : Fintype.card (Fin 3) = Module.finrank ℝ Normal := by simp [Normal]
    let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_gram hv h) hc
    have h1 : v 1 = u - (coeff p / 2) • v 0 - (coeff q / 2) • v 2 := by rw [hu, axis]; module
    have a0' := (bil_comm (v 0) u).trans a0
    have a2' := (bil_comm (v 2) u).trans a2
    have ha' : bil u u = -s / 2 := by rw [ha, hs]; ring
    have e0 : bil (vec w - ((bil (v 0) (vec w) / 2) • v 0 + (bil (v 2) (vec w) / 2) • v 2 -
        (2 * bil u (vec w) / s) • u)) (v 0) = 0 := by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, g0, g20, a0, bil_comm (vec w) (v 0)]
      ring
    have e2 : bil (vec w - ((bil (v 0) (vec w) / 2) • v 0 + (bil (v 2) (vec w) / 2) • v 2 -
        (2 * bil u (vec w) / s) • u)) (v 2) = 0 := by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, g2, g02, a2, bil_comm (vec w) (v 2)]
      ring
    have eu : bil (vec w - ((bil (v 0) (vec w) / 2) • v 0 + (bil (v 2) (vec w) / 2) • v 2 -
        (2 * bil u (vec w) / s) • u)) u = 0 := by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, a0', a2', ha', bil_comm (vec w) u]
      field_simp
      ring
    generalize vec w - ((bil (v 0) (vec w) / 2) • v 0 + (bil (v 2) (vec w) / 2) • v 2 -
        (2 * bil u (vec w) / s) • u) = x at *
    have : bil x = 0 := by
      refine b.ext fun i => ?_
      rw [LinearMap.zero_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
      fin_cases i
      · exact e0
      · change bil x (v 1) = 0
        rw [h1]
        simp [e0, e2, eu]
      · exact e2
    rw [this, LinearMap.zero_apply]
  have h1 := bil_vec_vec w z
  rw [hw] at h1
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h1
  rw [dist_comm]
  field_simp at h1 ⊢
  linear_combination h1

end Gram

/-- If three geodesics of the upper half-plane, not all through the same point, make the angles
`π/p`, `π/2`, `π/q`, then `{p, q}` is hyperbolic. -/
theorem isHyperbolic_of_normals (hp : p ≠ 1) (hq : q ≠ 1) (m n k : Fin 3 → ℝ)
    (hn : ∀ i j, m i * m j + (n i * k j + k i * n j) / 2 = -cos (π / schlafliMatrix hp hq i j))
    (h0 : ∀ z : ℍ, ∃ i, form (m i) (n i) (k i) z ≠ 0) : IsHyperbolic p q := by
  refine (isHyperbolic_iff_coeff hp hq).2
    (four_lt_of_gram (hp := hp) (hq := hq) (v := fun i => (m i, n i, k i))
      (fun i j => ?_) fun z => ?_)
  · rw [bil_apply]
    linear_combination 2 * hn i j
  · simpa only [bil_vec] using h0 z

/-- The normals of a system of geodesic mirrors, with their products. -/
theorem IsGeodesic.exists_normals {B : Type*} {M : CoxeterMatrix B} {S : MirrorSystem M ℍ}
    (hS : IsGeodesic S) (hne : S.interior.Nonempty) : ∃ v : B → Normal,
      (∀ i z, S.f i z = bil (v i) (vec z)) ∧
        ∀ i j, bil (v i) (v j) = -(2 * cos (π / M i j)) := by
  choose m n k h hf hr using hS
  have hf' : ∀ i z, S.f i z = bil (m i, n i, k i) (vec z) := fun i z => by rw [bil_vec, hf]
  refine ⟨fun i => (m i, n i, k i), hf', fun i j => ?_⟩
  obtain ⟨x, hx⟩ := hne
  have h1 := S.f_r i j x
  rw [hr, mirror_apply, hf j, form_smul, ← hf i, ← hf j] at h1
  refine mul_right_cancel₀ (hx i).ne' ?_
  rw [bil_apply]
  linear_combination -h1

variable {S S' : MirrorSystem (schlafliMatrix hp hq) ℍ}

/-- **Uniqueness of the hyperbolic triangle**: for two systems of geodesic mirrors of type `{p, q}`,
one isometry of the upper half-plane carries the equations of the one to those of the other. -/
theorem existsUnique_isometry (hS : S.IsTame) (hg : IsGeodesic S) (hS' : S'.IsTame)
    (hg' : IsGeodesic S') : ∃! φ : ℍ ≃ᵢ ℍ, ∀ i z, S'.f i (φ z) = S.f i z := by
  refine existsUnique_of_exists_of_unique ?_ fun φ ψ h h' => IsometryEquiv.ext fun z =>
    S'.ext _ _ fun i => (h i z).trans (h' i z).symm
  obtain ⟨v, hv, gv⟩ := hg.exists_normals hS.nonempty
  obtain ⟨w, hw, gw⟩ := hg'.exists_normals hS'.nonempty
  have h4 := four_lt_of_gram gv fun z => by simpa only [hv] using hS.ne_zero z
  simp only [hv, hw]
  refine (exists_isometry_of_gram (linearIndependent_of_gram gv h4)
    (linearIndependent_of_gram gw h4) fun i j => (gv i j).trans (gw i j).symm).resolve_right ?_
  rintro ⟨φ, hφ⟩
  have key : ∀ {T : MirrorSystem (schlafliMatrix hp hq) ℍ} {u : Fin 3 → Normal}, T.IsTame →
      (∀ i z, T.f i z = bil (u i) (vec z)) →
      (∀ i j, bil (u i) (u j) = -(2 * cos (π / schlafliMatrix hp hq i j))) →
      ∀ z, 0 < bil (axis p q u) (vec z) := by
    intro T u hT hu gu
    obtain ⟨z, hz⟩ := hT.nonempty
    refine bil_vec_pos (z := z) (by rw [(bil_axis gu).2.2]; linarith) ?_
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    rw [hu] at h0 h1 h2
    have h5 := coeff_nonneg hp
    have h6 := coeff_nonneg hq
    simp only [axis, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    positivity
  have h1 := key hS hv gv .I
  have h2 := key hS' hw gw (φ .I)
  simp only [axis, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hφ] at h1 h2
  linarith

section Lengths

variable (hS : S.IsTame) (hg : IsGeodesic S)
include hS hg

theorem four_lt : 4 < coeff p ^ 2 + coeff q ^ 2 := by
  obtain ⟨v, hv, gv⟩ := hg.exists_normals hS.nonempty
  exact four_lt_of_gram gv fun z => by simpa only [hv] using hS.ne_zero z

/-- The distance in terms of the values of the equations of the mirrors. -/
theorem cosh_dist_eq_f (z w : ℍ) : cosh (dist z w) =
    (S.f 1 z + coeff p / 2 * S.f 0 z + coeff q / 2 * S.f 2 z) *
        (S.f 1 w + coeff p / 2 * S.f 0 w + coeff q / 2 * S.f 2 w) /
        (coeff p ^ 2 + coeff q ^ 2 - 4) -
      (S.f 0 z * S.f 0 w + S.f 2 z * S.f 2 w) / 4 := by
  obtain ⟨v, hv, gv⟩ := hg.exists_normals hS.nonempty
  rw [cosh_dist_eq_of_gram gv (four_lt hS hg)]
  simp only [hv, axis, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The equations at a vertex `x` of the tiling and at the middle `m` of an edge. -/
theorem sq_f_vertex_middle {x m : ℍ} (hx1 : S.f 1 x = 0) (hx2 : S.f 2 x = 0) (hm0 : S.f 0 m = 0)
    (hm2 : S.f 2 m = 0) : (S.f 0 x * sin (π / q)) ^ 2 = coeff p ^ 2 + coeff q ^ 2 - 4 ∧
      S.f 1 m ^ 2 = coeff p ^ 2 + coeff q ^ 2 - 4 := by
  have h4 := four_lt hS hg
  have hs : coeff p ^ 2 + coeff q ^ 2 - 4 ≠ 0 := by linarith
  have h1 := cosh_dist_eq_f hS hg x x
  have h2 := cosh_dist_eq_f hS hg m m
  rw [dist_self, cosh_zero, hx1, hx2] at h1
  rw [dist_self, cosh_zero, hm0, hm2] at h2
  have h6 : coeff q ^ 2 = 4 - 4 * sin (π / q) ^ 2 := by rw [coeff, sin_sq]; ring
  field_simp at h1 h2
  exact ⟨by linear_combination -(1 / 16) * h1 + S.f 0 x ^ 2 / 4 * h6,
    by linear_combination -(1 / 16) * h2⟩

/-- The equations at the centre `c` of a face of the tiling and at the middle `m` of an edge. -/
theorem sq_f_centre_middle {c m : ℍ} (hc0 : S.f 0 c = 0) (hc1 : S.f 1 c = 0) (hm0 : S.f 0 m = 0)
    (hm2 : S.f 2 m = 0) : (S.f 2 c * sin (π / p)) ^ 2 = coeff p ^ 2 + coeff q ^ 2 - 4 ∧
      S.f 1 m ^ 2 = coeff p ^ 2 + coeff q ^ 2 - 4 := by
  have h4 := four_lt hS hg
  have hs : coeff p ^ 2 + coeff q ^ 2 - 4 ≠ 0 := by linarith
  have h1 := cosh_dist_eq_f hS hg c c
  have h2 := cosh_dist_eq_f hS hg m m
  rw [dist_self, cosh_zero, hc0, hc1] at h1
  rw [dist_self, cosh_zero, hm0, hm2] at h2
  have h6 : coeff p ^ 2 = 4 - 4 * sin (π / p) ^ 2 := by rw [coeff, sin_sq]; ring
  field_simp at h1 h2
  exact ⟨by linear_combination -(1 / 16) * h1 + S.f 2 c ^ 2 / 4 * h6,
    by linear_combination -(1 / 16) * h2⟩

/-- Half an edge of the tiling `{p, q}`, from a vertex `x` to the middle `m`:
`cosh (x m) = cos (π/p) / sin (π/q)`. -/
theorem cosh_dist_mul_sin {x m : ℍ} (hx : x ∈ S.chamber) (hx1 : S.f 1 x = 0) (hx2 : S.f 2 x = 0)
    (hm : m ∈ S.chamber) (hm0 : S.f 0 m = 0) (hm2 : S.f 2 m = 0) :
    cosh (dist x m) * sin (π / q) = cos (π / p) := by
  have h4 := four_lt hS hg
  obtain ⟨e1, e2⟩ := sq_f_vertex_middle hS hg hx1 hx2 hm0 hm2
  have h1 : S.f 0 x * sin (π / q) = S.f 1 m :=
    (pow_left_inj₀ (mul_nonneg (hx 0) (sin_pi_div_nonneg q)) (hm 1) two_ne_zero).1
      (e1.trans e2.symm)
  rw [cosh_dist_eq_f hS hg, hx1, hx2, hm0, hm2, ← e2]
  have h3 : S.f 1 m ^ 2 ≠ 0 := by rw [e2]; linarith
  simp only [mul_zero, add_zero, zero_add, zero_div, sub_zero]
  rw [div_mul_eq_mul_div, div_eq_iff h3, coeff]
  linear_combination (cos (π / p) * S.f 1 m) * h1

/-- The radius of the inscribed circle of a face of the tiling `{p, q}`, from the centre `c` to the
middle `m` of an edge: `cosh (c m) = cos (π/q) / sin (π/p)`. -/
theorem cosh_dist_centre_mul_sin {c m : ℍ} (hc : c ∈ S.chamber) (hc0 : S.f 0 c = 0)
    (hc1 : S.f 1 c = 0) (hm : m ∈ S.chamber) (hm0 : S.f 0 m = 0) (hm2 : S.f 2 m = 0) :
    cosh (dist c m) * sin (π / p) = cos (π / q) := by
  have h4 := four_lt hS hg
  obtain ⟨e1, e2⟩ := sq_f_centre_middle hS hg hc0 hc1 hm0 hm2
  have h1 : S.f 2 c * sin (π / p) = S.f 1 m :=
    (pow_left_inj₀ (mul_nonneg (hc 2) (sin_pi_div_nonneg p)) (hm 1) two_ne_zero).1
      (e1.trans e2.symm)
  rw [cosh_dist_eq_f hS hg, hc0, hc1, hm0, hm2, ← e2]
  have h3 : S.f 1 m ^ 2 ≠ 0 := by rw [e2]; linarith
  simp only [mul_zero, add_zero, zero_add, zero_div, sub_zero]
  rw [div_mul_eq_mul_div, div_eq_iff h3, coeff]
  linear_combination (cos (π / q) * S.f 1 m) * h1

/-- The radius of the circumscribed circle of a face of the tiling `{p, q}`, from the centre `c` to
a vertex `x`: `cosh (c x) = cot (π/p) cot (π/q)`. -/
theorem cosh_dist_centre_vertex {c x : ℍ} (hc : c ∈ S.chamber) (hc0 : S.f 0 c = 0)
    (hc1 : S.f 1 c = 0) (hx : x ∈ S.chamber) (hx1 : S.f 1 x = 0) (hx2 : S.f 2 x = 0) :
    cosh (dist c x) * (sin (π / p) * sin (π / q)) = cos (π / p) * cos (π / q) := by
  have h4 := four_lt hS hg
  obtain ⟨m, hm0, hm2, hm⟩ := hS.vertex 0 2 (by decide) (show (2 : ℕ) ≠ 0 by decide)
  obtain ⟨e1, e2⟩ := sq_f_centre_middle hS hg hc0 hc1 hm0 hm2
  obtain ⟨e3, -⟩ := sq_f_vertex_middle hS hg hx1 hx2 hm0 hm2
  have h1 : S.f 2 c * sin (π / p) = S.f 0 x * sin (π / q) :=
    (pow_left_inj₀ (mul_nonneg (hc 2) (sin_pi_div_nonneg p))
      (mul_nonneg (hx 0) (sin_pi_div_nonneg q)) two_ne_zero).1 (e1.trans e3.symm)
  have h3 : coeff p ^ 2 + coeff q ^ 2 - 4 ≠ 0 := by linarith
  rw [cosh_dist_eq_f hS hg, hc0, hc1, hx1, hx2]
  simp only [mul_zero, add_zero, zero_add, zero_mul, zero_div, sub_zero]
  rw [div_mul_eq_mul_div, div_eq_iff h3, ← e1]
  simp only [coeff]
  linear_combination (-cos (π / p) * cos (π / q) * S.f 2 c * sin (π / p)) * h1

/-- The edge of the tiling `{p, q}`, from a vertex `x` to its image by `s₀`:
`cosh ℓ = 2 cos² (π/p) / sin² (π/q) - 1`. -/
theorem cosh_edge {x : ℍ} (hx1 : S.f 1 x = 0) (hx2 : S.f 2 x = 0) :
    (cosh (dist x (S.r 0 x)) + 1) * sin (π / q) ^ 2 = 2 * cos (π / p) ^ 2 := by
  have h4 := four_lt hS hg
  obtain ⟨m, hm0, hm2, hm⟩ := hS.vertex 0 2 (by decide) (show (2 : ℕ) ≠ 0 by decide)
  obtain ⟨e1, -⟩ := sq_f_vertex_middle hS hg hx1 hx2 hm0 hm2
  have h3 : coeff p ^ 2 + coeff q ^ 2 - 4 ≠ 0 := by linarith
  have h00 : S.f 0 (S.r 0 x) = -S.f 0 x := by
    rw [S.f_r, two_mul_cos]; change _ + -2 * _ = _; ring
  have h01 : S.f 1 (S.r 0 x) = coeff p * S.f 0 x := by
    rw [S.f_r, two_mul_cos, hx1]; exact zero_add _
  have h02 : S.f 2 (S.r 0 x) = 0 := by
    rw [S.f_r, two_mul_cos, hx2]; change _ + 0 * _ = _; ring
  rw [cosh_dist_eq_f hS hg, hx1, hx2, h00, h01, h02]
  have h5 : S.f 0 x ^ 2 * sin (π / q) ^ 2 = coeff p ^ 2 + coeff q ^ 2 - 4 := by rw [← e1]; ring
  have h6 : coeff q ^ 2 = 4 - 4 * sin (π / q) ^ 2 := by rw [coeff, sin_sq]; ring
  have h7 : cos (π / p) = coeff p / 2 := by rw [coeff]; ring
  rw [h7]
  field_simp
  linear_combination (4 * (2 * coeff p ^ 2 + coeff q ^ 2 - 4)) * h5 +
    (4 * (coeff p ^ 2 + coeff q ^ 2 - 4)) * h6

end Lengths

end HalfPlane

/-! ### The sphere -/

namespace Sphere

/-- The mirrors are great circles, with their normalised equations. -/
def IsGeodesic {B : Type*} {M : CoxeterMatrix B} (S : MirrorSystem M S2) : Prop :=
  ∀ i, ∃ n : EuclideanSpace ℝ (Fin 3), ∃ h : inner ℝ n n = (1 : ℝ), S.f i = form n ∧
    S.r i = mirror h

theorem sphMirrors_isGeodesic (h : coeff p ^ 2 + coeff q ^ 2 < 4) :
    IsGeodesic (sphMirrors hp hq h) :=
  fun i => ⟨_, sphCoef_eq h i, rfl, rfl⟩

/-- The normals of a system of great circles, with their products. -/
theorem IsGeodesic.exists_normals {B : Type*} {M : CoxeterMatrix B} {S : MirrorSystem M S2}
    (hS : IsGeodesic S) (hne : S.interior.Nonempty) : ∃ v : B → EuclideanSpace ℝ (Fin 3),
      (∀ i, S.f i = form (v i)) ∧ ∀ i j, inner ℝ (v i) (v j) = -cos (π / M i j) := by
  choose n h hf hr using hS
  refine ⟨n, hf, fun i j => ?_⟩
  obtain ⟨x, hx⟩ := hne
  have h1 := S.f_r i j x
  rw [hr, mirror_apply, hf j, form_refl, ← hf i, ← hf j] at h1
  refine mul_right_cancel₀ (hx i).ne' ?_
  linear_combination -h1 / 2

variable {S S' : MirrorSystem (schlafliMatrix hp hq) S2}

theorem linearIndependent {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i j, inner ℝ (v i) (v j) = -cos (π / schlafliMatrix hp hq i j))
    (h : coeff p ^ 2 + coeff q ^ 2 < 4) : LinearIndependent ℝ v := by
  refine Fintype.linearIndependent_iff.2 fun g hg => congrFun ?_
  have hd : (Matrix.of fun i j => (inner ℝ (v i) (v j) : ℝ)).det ≠ 0 := by
    have h1 : ∀ i j, (inner ℝ (v i) (v j) : ℝ) =
        -(!![-2, coeff p, 0; coeff p, -2, coeff q; 0, coeff q, -2] i j : ℝ) / 2 := fun i j => by
      rw [hv, ← two_mul_cos hp hq]; ring
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, h1, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    intro h2
    linarith
  refine Matrix.eq_zero_of_vecMul_eq_zero hd (funext fun j => ?_)
  have h1 := congrArg (fun u => (inner ℝ u (v j) : ℝ)) hg
  simpa [Matrix.vecMul, dotProduct, sum_inner, real_inner_smul_left] using h1

/-- **Uniqueness of the spherical triangle**: for two systems of great circles of type `{p, q}`,
one isometry of the sphere carries the equations of the one to those of the other. -/
theorem existsUnique_isometry (hS : S.IsTame) (hg : IsGeodesic S) (hS' : S'.IsTame)
    (hg' : IsGeodesic S') : ∃! φ : S2 ≃ᵢ S2, ∀ i z, S'.f i (φ z) = S.f i z := by
  refine existsUnique_of_exists_of_unique ?_ fun φ ψ h h' => IsometryEquiv.ext fun z =>
    S'.ext _ _ fun i => (h i z).trans (h' i z).symm
  obtain ⟨v, hv, gv⟩ := hg.exists_normals hS.nonempty
  obtain ⟨w, hw, gw⟩ := hg'.exists_normals hS'.nonempty
  have h4 := (isSpherical_iff_coeff hp hq).1
    (isSpherical_of_normals hp hq v gv fun z => by simpa only [hv] using hS.ne_zero z)
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  let bv := basisOfLinearIndependentOfCardEqFinrank (linearIndependent gv h4) hc
  let bw := basisOfLinearIndependentOfCardEqFinrank (linearIndependent gw h4) hc
  have hb : ∀ i, bv.equiv bw (.refl _) (v i) = w i := fun i => by
    have := bv.equiv_apply (b' := bw) i (.refl _)
    simpa [bv, bw] using this
  let T := (bv.equiv bw (.refl _)).isometryOfInner fun x y => by
    have h1 : (innerₗ (EuclideanSpace ℝ (Fin 3))).compl₁₂ (bv.equiv bw (.refl _)).toLinearMap
        (bv.equiv bw (.refl _)).toLinearMap = innerₗ _ := by
      refine LinearMap.ext_basis bv bv fun i j => ?_
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, bv,
        coe_basisOfLinearIndependentOfCardEqFinrank, hb, innerₗ_apply_apply]
      exact (gw i j).trans (gv i j).symm
    exact LinearMap.congr_fun₂ h1 x y
  have hT : ∀ i, T (v i) = w i := hb
  have hn : ∀ (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : S2),
      U x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun U x => by
    rw [mem_sphere_zero_iff_norm, U.norm_map, norm_eq_of_mem_sphere x]
  refine ⟨.mk' (fun x => ⟨T x.val, hn T x⟩) (fun x => ⟨T.symm x.val, hn T.symm x⟩)
    (fun x => Subtype.ext (T.apply_symm_apply _))
    (.of_dist_eq fun x y => T.dist_map _ _), fun i z => ?_⟩
  rw [hv, hw, form, form, ← hT]
  exact T.inner_map_map _ _

end Sphere

/-! ### The plane -/

namespace Plane

/-- The mirrors are lines of the plane, with their normalised equations. -/
def IsGeodesic {B : Type*} {M : CoxeterMatrix B} (S : MirrorSystem M ℂ) : Prop :=
  ∀ i, ∃ u v c : ℝ, ∃ h : u ^ 2 + v ^ 2 = 1, S.f i = form u v c ∧ S.r i = mirror h c

theorem planeMirrors_isGeodesic (h : coeff p ^ 2 + coeff q ^ 2 = 4) :
    IsGeodesic (planeMirrors hp hq h) :=
  fun i => ⟨_, _, _, planeCoef_eq h i, rfl, rfl⟩

variable {S S' : MirrorSystem (schlafliMatrix hp hq) ℂ}

/-- The equations of the perpendicular mirrors are coordinates of the plane, and the third equation
is an affine function of them. -/
theorem IsGeodesic.coordinates (hg : IsGeodesic S) (hS : S.IsTame) :
    (∀ α β, ∃ z, S.f 0 z = α ∧ S.f 2 z = β) ∧
      (∀ z w, dist z w ^ 2 = (S.f 0 z - S.f 0 w) ^ 2 + (S.f 2 z - S.f 2 w) ^ 2) ∧
      ∃ d > 0, ∀ z, S.f 1 z + coeff p / 2 * S.f 0 z + coeff q / 2 * S.f 2 z = d := by
  obtain ⟨x, hx⟩ := hS.nonempty
  choose u v c h hf hr using hg
  have gram : ∀ i j, 2 * (u i * u j + v i * v j) =
      -(!![-2, coeff p, 0; coeff p, -2, coeff q; 0, coeff q, -2] i j : ℝ) := fun i j => by
    have h1 := S.f_r i j x
    rw [hr, mirror_apply, hf j, form_refl, ← hf i, ← hf j, two_mul_cos] at h1
    refine mul_right_cancel₀ (hx i).ne' ?_
    linear_combination -h1
  have h00 := h 0
  have h22 := h 2
  have h02 : 2 * (u 0 * u 2 + v 0 * v 2) = -0 := gram 0 2
  have h01 : 2 * (u 0 * u 1 + v 0 * v 1) = -coeff p := gram 0 1
  have h12 : 2 * (u 1 * u 2 + v 1 * v 2) = -coeff q := gram 1 2
  have hN : !![u 0, v 0; u 2, v 2] * !![u 0, u 2; v 0, v 2] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, show u 0 * u 0 + v 0 * v 0 = 1 by linarith,
      show u 0 * u 2 + v 0 * v 2 = 0 by linarith, show u 2 * u 0 + v 2 * v 0 = 0 by linarith,
      show u 2 * u 2 + v 2 * v 2 = 1 by linarith]
  rw [mul_eq_one_comm, Matrix.mul_fin_two, Matrix.one_fin_two] at hN
  have h1 : u 0 * u 0 + u 2 * u 2 = 1 := congrFun (congrFun hN 0) 0
  have h2 : u 0 * v 0 + u 2 * v 2 = 0 := congrFun (congrFun hN 0) 1
  have h3 : v 0 * v 0 + v 2 * v 2 = 1 := congrFun (congrFun hN 1) 1
  have hu : u 1 + coeff p / 2 * u 0 + coeff q / 2 * u 2 = 0 := by
    linear_combination (u 0 / 2) * h01 + u 2 / 2 * h12 - u 1 * h1 - v 1 * h2
  have hv : v 1 + coeff p / 2 * v 0 + coeff q / 2 * v 2 = 0 := by
    linear_combination (v 0 / 2) * h01 + v 2 / 2 * h12 - u 1 * h2 - v 1 * h3
  have hd : ∀ z, S.f 1 z + coeff p / 2 * S.f 0 z + coeff q / 2 * S.f 2 z =
      c 1 + coeff p / 2 * c 0 + coeff q / 2 * c 2 := fun z => by
    simp only [hf, form]
    linear_combination z.re * hu + z.im * hv
  refine ⟨fun α β => ⟨⟨u 0 * (α - c 0) + u 2 * (β - c 2), v 0 * (α - c 0) + v 2 * (β - c 2)⟩,
    ?_, ?_⟩, fun z w => ?_, _, ?_, hd⟩
  · rw [hf, form]
    linear_combination (α - c 0) * h00 + (β - c 2) / 2 * h02
  · rw [hf, form]
    linear_combination (β - c 2) * h22 + (α - c 0) / 2 * h02
  · rw [dist_sq]
    simp only [hf, form]
    linear_combination (-(z.re - w.re) ^ 2) * h1 - 2 * (z.re - w.re) * (z.im - w.im) * h2 -
      (z.im - w.im) ^ 2 * h3
  · rw [← hd x]
    have h5 := coeff_nonneg hp
    have h6 := coeff_nonneg hq
    have := hx 0
    have := hx 1
    have := hx 2
    positivity

/-- **Uniqueness of the Euclidean triangle**: for two systems of lines of type `{p, q}`, a
similarity of the plane carries the equations of the one to those of the other. -/
theorem exists_similarity (hS : S.IsTame) (hg : IsGeodesic S) (hS' : S'.IsTame)
    (hg' : IsGeodesic S') : ∃ r > 0, ∃ φ : ℂ ≃ ℂ, (∀ z w, dist (φ z) (φ w) = r * dist z w) ∧
      ∀ i z, S'.f i (φ z) = r * S.f i z := by
  obtain ⟨hc, hd, d, hd0, hr⟩ := hg.coordinates hS
  obtain ⟨hc', hd', d', hd0', hr'⟩ := hg'.coordinates hS'
  have hr0 : 0 < d' / d := div_pos hd0' hd0
  choose f hf0 hf2 using fun z => hc' (d' / d * S.f 0 z) (d' / d * S.f 2 z)
  choose g hg0 hg2 using fun z => hc (d / d' * S'.f 0 z) (d / d' * S'.f 2 z)
  have hf : ∀ i z, S'.f i (f z) = d' / d * S.f i z := by
    intro i z
    fin_cases i
    · exact hf0 z
    · have h1 := hr z
      have h2 := hr' (f z)
      rw [hf0, hf2] at h2
      change S'.f 1 (f z) = d' / d * S.f 1 z
      have h3 : d' / d * d = d' := div_mul_cancel₀ _ hd0.ne'
      linear_combination h2 - d' / d * h1 - h3
    · exact hf2 z
  have hg : ∀ i z, S.f i (g z) = d / d' * S'.f i z := by
    intro i z
    fin_cases i
    · exact hg0 z
    · have h1 := hr' z
      have h2 := hr (g z)
      rw [hg0, hg2] at h2
      change S.f 1 (g z) = d / d' * S'.f 1 z
      have h3 : d / d' * d' = d := div_mul_cancel₀ _ hd0'.ne'
      linear_combination h2 - d / d' * h1 - h3
    · exact hg2 z
  refine ⟨d' / d, hr0, ⟨f, g, fun z => S.ext _ _ fun i => ?_, fun z => S'.ext _ _ fun i => ?_⟩,
    fun z w => ?_, hf⟩
  · rw [hg, hf]
    field_simp
  · rw [hf, hg]
    field_simp
  · refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    change dist (f z) (f w) ^ 2 = _
    rw [mul_pow, hd z w, hd', hf0, hf0, hf2, hf2]
    ring

end Plane

/-! ### The tilings -/

/-- The bijection `φ` carries the action of the Coxeter group on `X`, the triangle, the union of the
edges, the vertices and the centres of the faces of a tiling to those of another one. -/
structure CarriesTiling {W X Y : Type*} [Group W] [MetricSpace X] [MetricSpace Y]
    (cs : CoxeterSystem (schlafliMatrix hp hq) W) (S : MirrorSystem (schlafliMatrix hp hq) X)
    (S' : MirrorSystem (schlafliMatrix hp hq) Y) (φ : X ≃ Y) : Prop where
  /-- The map commutes with the two actions. -/
  map_act : ∀ w x, φ (S.act cs w x) = S'.act cs w (φ x)
  /-- The triangle goes to the triangle. -/
  chamber : φ '' S.chamber = S'.chamber
  /-- The edges go to the edges. -/
  edgeSet : φ '' edgeSet cs S = edgeSet cs S'
  /-- The vertices go to the vertices. -/
  vertexSet : φ '' vertexSet cs S = vertexSet cs S'
  /-- The centres of the faces go to the centres of the faces. -/
  centreSet : φ '' centreSet cs S = centreSet cs S'

theorem CarriesTiling.of_eq {W X Y : Type*} [Group W] [MetricSpace X] [MetricSpace Y]
    (cs : CoxeterSystem (schlafliMatrix hp hq) W) {S : MirrorSystem (schlafliMatrix hp hq) X}
    {S' : MirrorSystem (schlafliMatrix hp hq) Y} {φ : X ≃ Y} {r : ℝ} (hr : 0 < r)
    (h : ∀ i x, S'.f i (φ x) = r * S.f i x) : CarriesTiling cs S S' φ where
  map_act := MirrorSystem.map_act cs h
  chamber := MirrorSystem.image_chamber h hr
  edgeSet := MirrorSystem.map_cells cs h hr _
  vertexSet := MirrorSystem.map_cells cs h hr _
  centreSet := MirrorSystem.map_cells cs h hr _

/-- **Uniqueness of the tiling of type `{p, q}`.** Two tilings of type `{p, q}` by the reflections
in great circles of the sphere, or in geodesics of the upper half-plane, differ by an isometry; two
tilings of type `{p, q}` by the reflections in lines of the plane differ by a similarity. -/
theorem tiling_unique {W : Type*} [Group W] (cs : CoxeterSystem (schlafliMatrix hp hq) W) :
    (∀ S S' : MirrorSystem (schlafliMatrix hp hq) Sphere.S2, S.IsTame → Sphere.IsGeodesic S →
      S'.IsTame → Sphere.IsGeodesic S' →
        ∃ φ : Sphere.S2 ≃ᵢ Sphere.S2, CarriesTiling cs S S' φ.toEquiv) ∧
      (∀ S S' : MirrorSystem (schlafliMatrix hp hq) ℂ, S.IsTame → Plane.IsGeodesic S →
        S'.IsTame → Plane.IsGeodesic S' → ∃ r > 0, ∃ φ : ℂ ≃ ℂ,
          (∀ z w, dist (φ z) (φ w) = r * dist z w) ∧ CarriesTiling cs S S' φ) ∧
      ∀ S S' : MirrorSystem (schlafliMatrix hp hq) UpperHalfPlane, S.IsTame →
        HalfPlane.IsGeodesic S → S'.IsTame → HalfPlane.IsGeodesic S' →
          ∃ φ : UpperHalfPlane ≃ᵢ UpperHalfPlane, CarriesTiling cs S S' φ.toEquiv := by
  refine ⟨fun S S' h1 h2 h3 h4 => ?_, fun S S' h1 h2 h3 h4 => ?_, fun S S' h1 h2 h3 h4 => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := Sphere.existsUnique_isometry h1 h2 h3 h4
    exact ⟨φ, .of_eq cs one_pos fun i x => (hφ i x).trans (one_mul _).symm⟩
  · obtain ⟨r, hr, φ, hd, hφ⟩ := Plane.exists_similarity h1 h2 h3 h4
    exact ⟨r, hr, φ, hd, .of_eq cs hr hφ⟩
  · obtain ⟨φ, hφ, -⟩ := HalfPlane.existsUnique_isometry h1 h2 h3 h4
    exact ⟨φ, .of_eq cs one_pos fun i x => (hφ i x).trans (one_mul _).symm⟩

end LeanPool.RegularTilings
