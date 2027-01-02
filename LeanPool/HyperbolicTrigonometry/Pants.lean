/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.HyperbolicTrigonometry.HexagonExistence
public import LeanPool.HyperbolicTrigonometry.Reflections
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic pairs of pants

The reflections in three alternate sides of a right-angled hexagon generate a group, whose elements
of even length form a free group on two generators. The quotient of the half-plane by this free
group is a pair of pants: two copies of the domain bounded by the three geodesics, glued along them.
Cut along the three other sides of the hexagon and their images, it is the double of the hexagon,
and its three boundary curves are twice as long as these sides.

## Main results

* `Hexagon.translation_length`: the lengths of the three boundary curves;
* `exists_pants`: any three positive numbers are the lengths of the boundary of a pair of pants;
* `Hexagon.pants_conj_iff`: two pairs of pants are conjugate under an isometry if and only if their
  boundary curves have the same lengths.
-/

@[expose] public section

namespace LeanPool.HyperbolicTrigonometry

open Real UpperHalfPlane

/-! ### The product of two reflections is a translation -/

section Translation

variable {u v : V} (hu : bil u u = 2) (hv : bil v v = 2)

/-- The product of the reflections in two geodesics at the distance `s` moves every point by at
least `2 s`. -/
theorem two_mul_le_dist {s : ℝ} (hs : 0 < s) (huv : bil u v = -2 * cosh s) (z : ℍ) :
    2 * s ≤ dist z ((refl u hu * refl v hv) z) := by
  have hc := cosh_sq s
  have h1 : cosh (dist z ((refl u hu * refl v hv) z)) = 1 + (bil u (vec z) ^ 2 +
      bil v (vec z) ^ 2 + 2 * cosh s * (bil u (vec z) * bil v (vec z))) / 2 := by
    have h2 := bil_vec_vec (refl u hu z) (refl v hv z)
    rw [vec_refl, vec_refl] at h2
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      bil_vec_self, huv, bil_comm (vec z) v] at h2
    have h3 : dist z ((refl u hu * refl v hv) z) = dist (refl u hu z) (refl v hv z) := by
      rw [← (refl u hu).dist_eq, ← IsometryEquiv.mul_apply, ← mul_assoc, refl_mul_self, one_mul]
    rw [h3]
    linarith
  -- the part of `vec z` orthogonal to the two geodesics has a nonnegative square
  have h4 : 4 * sinh s ^ 2 ≤ bil u (vec z) ^ 2 + bil v (vec z) ^ 2 +
      2 * cosh s * (bil u (vec z) * bil v (vec z)) := by
    have h5 : bil (cross u v) (vec z) ^ 2 = -(2 * (bil u u * bil v (vec z) ^ 2 +
        bil v v * bil u (vec z) ^ 2 + bil (vec z) (vec z) * bil u v ^ 2 -
        2 * bil u v * bil u (vec z) * bil v (vec z) -
        bil u u * bil v v * bil (vec z) (vec z)) * -(1 / 4)) := by
      simp only [bil_apply, cross]
      ring
    rw [hu, hv, huv, bil_vec_self] at h5
    nlinarith [sq_nonneg (bil (cross u v) (vec z))]
  have h6 : cosh (2 * s) ≤ cosh (dist z ((refl u hu * refl v hv) z)) := by
    rw [h1, cosh_two_mul]
    linarith
  rwa [cosh_le_cosh, abs_of_pos (by positivity), abs_of_nonneg dist_nonneg] at h6

/-- The product of the reflections in two geodesics at the distance `s` moves the points of their
common perpendicular by `2 s`. -/
theorem dist_foot {s : ℝ} (hs : 0 < s) (huv : bil u v = -2 * cosh s) {z : ℍ}
    (hz : sinh s • vec z = -(v + cosh s • u)) :
    dist z ((refl u hu * refl v hv) z) = 2 * s := by
  have hc := cosh_sq s
  have hsh := (sinh_pos_iff.2 hs).ne'
  have a0 : bil u (vec z) = 0 := foot_zero hs hz (by rw [huv, hu]; ring)
  have b0 : bil v (vec z) = 2 * sinh s := by
    refine mul_left_cancel₀ hsh ?_
    rw [foot_mul hz, hv, (bil_comm v u).trans huv]
    linear_combination 2 * hc
  have h2 := bil_vec_vec (refl u hu z) (refl v hv z)
  rw [vec_refl, vec_refl] at h2
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    bil_vec_self, huv, bil_comm (vec z) v, a0, b0] at h2
  have h3 : dist z ((refl u hu * refl v hv) z) = dist (refl u hu z) (refl v hv z) := by
    rw [← (refl u hu).dist_eq, ← IsometryEquiv.mul_apply, ← mul_assoc, refl_mul_self, one_mul]
  rw [h3]
  refine cosh_strictMonoOn.injOn dist_nonneg (mul_nonneg two_pos.le hs.le) ?_
  rw [cosh_two_mul]
  linarith

end Translation

/-- The reflection in the image of a geodesic is the conjugate reflection. -/
theorem refl_conj {u v : V} (hu : bil u u = 2) (hv : bil v v = 2) (φ : ℍ ≃ᵢ ℍ)
    (h : ∀ z, bil v (vec (φ z)) = bil u (vec z)) : refl v hv * φ = φ * refl u hu := by
  have h1 : ∀ z w, dist (refl v hv (φ z)) (φ w) = dist (φ (refl u hu z)) (φ w) := fun z w => by
    refine cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    rw [φ.dist_eq, cosh_dist_refl, cosh_dist_refl, φ.dist_eq, h, h]
  refine IsometryEquiv.ext fun z => ?_
  have h2 := h1 z (φ.symm (refl v hv (φ z)))
  rw [φ.apply_symm_apply, dist_self] at h2
  exact (dist_eq_zero.1 h2.symm).symm

/-- The sum of points is a point, up to a positive factor. -/
theorem exists_smul_add (x y z : ℍ) :
    ∃ (w : ℍ) (c : ℝ), 0 < c ∧ vec w = c • (vec x + vec y + vec z) := by
  have h3 : ∀ x : ℍ, (vec x).2.2 < 0 := fun x => div_neg_of_neg_of_pos (by norm_num) x.im_pos
  set v := vec x + vec y + vec z with hv
  have h1 : bil v v < 0 := by
    simp only [hv, map_add, LinearMap.add_apply, bil_vec_vec]
    nlinarith [cosh_pos (dist x x), cosh_pos (dist x y), cosh_pos (dist x z), cosh_pos (dist y x),
      cosh_pos (dist y y), cosh_pos (dist y z), cosh_pos (dist z x), cosh_pos (dist z y),
      cosh_pos (dist z z)]
  have h2 : v.2.2 < 0 := by
    rw [hv]
    exact add_neg (add_neg (h3 x) (h3 y)) (h3 z)
  have hc : 0 < √(2 / -bil v v) := sqrt_pos.2 (div_pos two_pos (neg_pos.2 h1))
  have h4 : bil (√(2 / -bil v v) • v) (√(2 / -bil v v) • v) = -2 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, sq_sqrt (div_pos two_pos (neg_pos.2 h1)).le]
    have := h1.ne
    field_simp
  have h5 : (√(2 / -bil v v) • v).2.2 < 0 := mul_neg_of_pos_of_neg hc h2
  exact ⟨point _ h5, _, hc, vec_point h5 h4⟩

/-! ### The pair of pants -/

namespace Hexagon

variable (H : Hexagon)

/-- The three alternate sides of a right-angled hexagon, with the numbers `2`, `0`, `4` for `none`,
`some 0`, `some 1`. -/
def num : Option (Fin 2) → ZMod 6
  | none => 2
  | some 0 => 0
  | some 1 => 4

theorem exists_interior : ∃ w : ℍ, 0 < bil (H.n 0) (vec w) ∧ 0 < bil (H.n 2) (vec w) ∧
    0 < bil (H.n 4) (vec w) := by
  have key : ∀ i, 0 < bil (H.n i) (vec (H.P (i + 2))) ∧
      0 < bil (H.n (i + 2)) (vec (H.P (i + 1))) := fun i => by
    obtain ⟨h1, h2, h3⟩ := H.key i
    have hs := H.side_pos (i + 1)
    have hc := cosh_sq (H.side (i + 1))
    have hsh := pow_pos (sinh_pos_iff.2 hs) 2
    exact ⟨foot_pos hs h3 (by rw [h1, H.norm]; nlinarith),
      foot_pos hs h2 (by rw [bil_comm _ (H.n i), h1, H.norm]; nlinarith)⟩
  obtain ⟨w, c, hc, hw⟩ := exists_smul_add (H.P 2) (H.P 4) (H.P 0)
  have h0 : ∀ i, bil (H.n i) (vec w) = c * (bil (H.n i) (vec (H.P 2)) + bil (H.n i) (vec (H.P 4)) +
      bil (H.n i) (vec (H.P 0))) := fun i => by
    simp only [hw, map_smul, map_add, smul_eq_mul]
  have k0 : 0 < bil (H.n 0) (vec (H.P 2)) := (key 0).1
  have k2 : 0 < bil (H.n 2) (vec (H.P 4)) := (key 2).1
  have k4 : 0 < bil (H.n 4) (vec (H.P 0)) := (key 4).1
  refine ⟨w, ?_, ?_, ?_⟩ <;> rw [h0] <;> refine mul_pos hc ?_
  · linarith [H.nonneg 0 4, H.nonneg 0 0]
  · linarith [H.nonneg 2 2, H.nonneg 2 0]
  · linarith [H.nonneg 4 2, H.nonneg 4 4]

/-- The three geodesics which contain the alternate sides of the hexagon. -/
noncomputable def family : Family (Option (Fin 2)) where
  n i := H.n (num i)
  norm _ := H.norm _
  lt := by
    obtain ⟨h1, h2, h3⟩ := H.gram
    have k1 := one_lt_cosh.2 (H.side_pos 1).ne'
    have k3 := one_lt_cosh.2 (H.side_pos 3).ne'
    have k5 := one_lt_cosh.2 (H.side_pos 5).ne'
    have l : ∀ i j, i ≠ j → (i = 0 ∨ i = 2 ∨ i = 4) → (j = 0 ∨ j = 2 ∨ j = 4) →
        bil (H.n i) (H.n j) < -2 := by
      rintro i j h (rfl | rfl | rfl) (rfl | rfl | rfl)
      · exact absurd rfl h
      · linarith
      · rw [bil_comm]; linarith
      · rw [bil_comm]; linarith
      · exact absurd rfl h
      · linarith
      · linarith
      · rw [bil_comm]; linarith
      · exact absurd rfl h
    have hn : ∀ i, num i = 0 ∨ num i = 2 ∨ num i = 4 := by decide
    have hi : Function.Injective num := by decide
    exact fun i j h => l _ _ (hi.ne h) (hn i) (hn j)
  p := H.exists_interior.choose
  pos := by
    obtain ⟨h0, h2, h4⟩ := H.exists_interior.choose_spec
    have : ∀ i : Option (Fin 2), i = none ∨ i = some 0 ∨ i = some 1 := by decide
    intro i
    rcases this i with rfl | rfl | rfl
    exacts [h2, h0, h4]

/-- **The pair of pants of a right-angled hexagon**, as the action of the free group on two
generators on the half-plane: the generators are the products of the reflections in the alternate
sides `0` and `4` with the reflection in the side `2`. The quotient is the double of the domain
bounded by the three geodesics. -/
noncomputable def pants : FreeGroup (Fin 2) →* (ℍ ≃ᵢ ℍ) := H.family.even

theorem pants_zero : H.pants (.of 0) = H.family.r (some 0) * H.family.r none := H.family.even_of 0

theorem pants_one : H.pants (.of 1) = H.family.r (some 1) * H.family.r none := H.family.even_of 1

theorem pants_two : H.pants (.of 1 * (.of 0)⁻¹) =
    H.family.r (some 1) * H.family.r (some 0) := by
  rw [map_mul, map_inv, pants_zero, pants_one, mul_inv_rev,
    inv_eq_of_mul_eq_one_left (H.family.r_mul_self _),
    inv_eq_of_mul_eq_one_left (H.family.r_mul_self _), mul_assoc, ← mul_assoc (H.family.r none),
    Family.r_mul_self, one_mul]

/-- **The lengths of the boundary of the pair of pants**: the three boundary elements are
translations, whose lengths are twice the three other sides of the hexagon. -/
theorem translation_length :
    IsLeast (Set.range fun z => dist z (H.pants (.of 0) z)) (2 * H.side 1) ∧
      IsLeast (Set.range fun z => dist z (H.pants (.of 1) z)) (2 * H.side 3) ∧
      IsLeast (Set.range fun z => dist z (H.pants (.of 1 * (.of 0)⁻¹) z)) (2 * H.side 5) := by
  obtain ⟨h1, h2, h3⟩ := H.gram
  have h2' := (bil_comm (H.n 4) (H.n 2)).trans h2
  rw [pants_zero, pants_one, pants_two]
  refine ⟨⟨⟨H.P 1, ?_⟩, ?_⟩, ⟨⟨H.P 4, ?_⟩, ?_⟩, ⟨⟨H.P 5, ?_⟩, ?_⟩⟩
  · exact dist_foot (H.norm 0) (H.norm 2) (H.side_pos 1) h1 (H.key 0).2.1
  · rintro _ ⟨z, rfl⟩
    exact two_mul_le_dist (H.norm 0) (H.norm 2) (H.side_pos 1) h1 z
  · exact dist_foot (H.norm 4) (H.norm 2) (H.side_pos 3) h2' (H.key 2).2.2
  · rintro _ ⟨z, rfl⟩
    exact two_mul_le_dist (H.norm 4) (H.norm 2) (H.side_pos 3) h2' z
  · exact dist_foot (H.norm 4) (H.norm 0) (H.side_pos 5) h3 (H.key 4).2.1
  · rintro _ ⟨z, rfl⟩
    exact two_mul_le_dist (H.norm 4) (H.norm 0) (H.side_pos 5) h3 z

/-- The equation of a side from the distances to two vertices. -/
theorem sinh_mul_bil (i : ZMod 6) (z : ℍ) : sinh (H.side (i + 1)) * bil (H.n i) (vec z) =
    2 * (cosh (H.side (i + 1)) * cosh (dist (H.P (i + 1)) z) - cosh (dist (H.P (i + 2)) z)) := by
  obtain ⟨-, h1, h2⟩ := H.key i
  have hc := cosh_sq (H.side (i + 1))
  have hs := (sinh_pos_iff.2 (H.side_pos (i + 1))).ne'
  have e1 := congrArg (fun x => bil x (vec z)) h1
  have e2 := congrArg (fun x => bil x (vec z)) h2
  simp only [map_smul, map_neg, map_add, LinearMap.smul_apply, LinearMap.neg_apply,
    LinearMap.add_apply, smul_eq_mul, bil_vec_vec] at e1 e2
  refine mul_left_cancel₀ hs ?_
  linear_combination cosh (H.side (i + 1)) * e1 - e2 - bil (H.n i) (vec z) * hc

/-- An isometry which sends the vertices to the vertices sends the sides to the sides. -/
theorem bil_map {H H' : Hexagon} {φ : ℍ ≃ᵢ ℍ} (h : ∀ i, φ (H.P i) = H'.P i) (i : ZMod 6)
    (z : ℍ) :
    bil (H'.n i) (vec (φ z)) = bil (H.n i) (vec z) := by
  have h1 : H'.side (i + 1) = H.side (i + 1) := by
    rw [side, side, ← h, ← h, φ.dist_eq]
  have h2 := H'.sinh_mul_bil i (φ z)
  rw [h1, ← h, ← h, φ.dist_eq, φ.dist_eq, ← sinh_mul_bil] at h2
  exact mul_left_cancel₀ (sinh_pos_iff.2 (H.side_pos (i + 1))).ne' h2

/-- **The classification of the hyperbolic pairs of pants**: two of them are conjugate under an
isometry, with the generators, if and only if the three boundary curves have the same lengths. -/
theorem pants_conj_iff (H' : Hexagon) :
    (∃ φ : ℍ ≃ᵢ ℍ, ∀ g, H'.pants g = φ * H.pants g * φ⁻¹) ↔
      H.side 1 = H'.side 1 ∧ H.side 3 = H'.side 3 ∧ H.side 5 = H'.side 5 := by
  constructor
  · rintro ⟨φ, h⟩
    have key : ∀ g, Set.range (fun z => dist z (H'.pants g z)) =
        Set.range fun z => dist z (H.pants g z) := fun g => by
      have h1 : (fun z => dist z (H'.pants g z)) ∘ φ = fun z => dist z (H.pants g z) :=
        funext fun z => by
          have : H'.pants g (φ z) = φ (H.pants g z) := by
            rw [← IsometryEquiv.mul_apply, h, inv_mul_cancel_right, IsometryEquiv.mul_apply]
          rw [Function.comp, this, φ.dist_eq]
      rw [← h1, φ.surjective.range_comp]
    obtain ⟨h1, h2, h3⟩ := H.translation_length
    obtain ⟨k1, k2, k3⟩ := H'.translation_length
    rw [key] at k1 k2 k3
    have e1 := h1.unique k1
    have e2 := h2.unique k2
    have e3 := h3.unique k3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨φ, hφ, -⟩ := existsUnique_isometry h1 h2 h3
    have hr : ∀ i, H'.family.r i * φ = φ * H.family.r i := fun i =>
      refl_conj _ _ φ (bil_map hφ (num i))
    refine ⟨φ, fun g => ?_⟩
    have : H'.pants = (MulAut.conj φ).toMonoidHom.comp H.pants := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      change H'.family.even _ = φ * H.family.even _ * φ⁻¹
      rw [Family.even_of, Family.even_of, eq_mul_inv_iff_mul_eq, mul_assoc, hr, ← mul_assoc, hr,
        mul_assoc]
    exact congrArg (· g) this

end Hexagon

/-- **Three lengths and a pair of pants**: for all positive `a`, `b`, `c` there is a pair of pants
whose boundary curves have the lengths `a`, `b`, `c`. The group is free on two generators, it acts
freely and properly on the half-plane, and the lengths are those of the translations `x`, `y` and
`y x⁻¹`. -/
theorem exists_pants {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ H : Hexagon, Function.Injective H.pants ∧ (∀ g z, H.pants g z = z → g = 1) ∧
      (∀ K L : Set ℍ, Bornology.IsBounded K → Bornology.IsBounded L →
        {g | (H.pants g '' K ∩ L).Nonempty}.Finite) ∧
      IsLeast (Set.range fun z => dist z (H.pants (.of 0) z)) a ∧
      IsLeast (Set.range fun z => dist z (H.pants (.of 1) z)) b ∧
      IsLeast (Set.range fun z => dist z (H.pants (.of 1 * (.of 0)⁻¹) z)) c := by
  obtain ⟨H, h1, h3, h5⟩ := exists_hexagon (half_pos ha) (half_pos hb) (half_pos hc)
  have h := H.translation_length
  rw [h1, h3, h5, mul_div_cancel₀ a two_ne_zero, mul_div_cancel₀ b two_ne_zero,
    mul_div_cancel₀ c two_ne_zero] at h
  exact ⟨H, H.family.even_injective, fun _ _ h => H.family.even_free h,
    fun _ _ hK hL => H.family.even_finite_inter hK hL, h⟩

end LeanPool.HyperbolicTrigonometry
