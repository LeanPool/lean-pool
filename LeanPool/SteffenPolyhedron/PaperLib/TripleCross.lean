/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Euclidean/TripleCross.lean`.
Modified for Lean Pool: module paths. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.Gram.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Four-Dimensional Triple Cross Products and Moving-Prism Normals

Domain-agnostic 4D ternary cross products over commutative rings and bilinear space-time
triangular-prism surface geometry in $\mathbb{R}^4$, proving the closed-form integrated 4D prism
normal and the discrete Geometric Conservation Law (GCL) for closed oriented moving surfaces.

## Main declarations

* `Matrix.spaceTimeVec`, `Matrix.embedSpatial`, `Matrix.tripleCross`,
  `Matrix.tripleCrossAlternating`, `Matrix.gramMatrix3`, `Matrix.tripleCross_dotProduct_self`,
  `Matrix.tripleCross_ne_zero_iff_linearIndependent`, `Matrix.init_tripleCross_embedSpatial`,
  `Matrix.tripleCross_embedSpatial_three`.
* `EuclideanGeometry.prismBasis`, `EuclideanGeometry.prismMap`,
  `EuclideanGeometry.prismTangentZeta1`, `EuclideanGeometry.prismTangentZeta2`,
  `EuclideanGeometry.prismTangentTau`, `EuclideanGeometry.prismNormal`,
  `EuclideanGeometry.integratedPrismNormal`,
  `EuclideanGeometry.integral_prismNormal_eq_integratedPrismNormal`.
* `EuclideanGeometry.signedTetVolume`, `EuclideanGeometry.signedTriOriginVol`,
  `EuclideanGeometry.IsClosedTriSurface`,
  `EuclideanGeometry.sum_init_integratedPrismNormal_eq_zero`,
  `EuclideanGeometry.sum_integratedPrismNormal_three_add_vol_diff_eq_zero`,
  `EuclideanGeometry.moving_tetrahedron_gcl_closure`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix
section SpaceTimeVec
variable {R : Type*}

/-- Combine a spatial 3-vector `a : Fin 3 → R` and temporal scalar `t : R` into $R^4$. -/
def spaceTimeVec (a : Fin 3 → R) (t : R) : Fin 4 → R := Fin.snoc a t
/-- Definitional unfolding of `Matrix.spaceTimeVec`. -/
theorem spaceTimeVec_def (a : Fin 3 → R) (t : R) : spaceTimeVec a t = Fin.snoc a t := rfl
@[simp, grind =] theorem init_spaceTimeVec (a : Fin 3 → R) (t : R) :
    Fin.init (spaceTimeVec a t) = a := Fin.init_snoc (α := fun _ ↦ R) t a
@[simp, grind =] theorem spaceTimeVec_three (a : Fin 3 → R) (t : R) : spaceTimeVec a t 3 = t :=
  Fin.snoc_last (α := fun _ ↦ R) t a
@[simp, grind =] theorem spaceTimeVec_castSucc (a : Fin 3 → R) (t : R) (i : Fin 3) :
    spaceTimeVec a t i.castSucc = a i := Fin.snoc_castSucc (α := fun _ ↦ R) t a i
private lemma spaceTime_coords (a : Fin 3 → R) (t : R) :
    spaceTimeVec a t 0 = a 0 ∧ spaceTimeVec a t 1 = a 1 ∧ spaceTimeVec a t 2 = a 2 :=
  ⟨spaceTimeVec_castSucc a t 0, spaceTimeVec_castSucc a t 1, spaceTimeVec_castSucc a t 2⟩
private lemma update3_zero (u v w x : Fin 4 → R) : Function.update ![u, v, w] 0 x = ![x, v, w] := by
  ext k; fin_cases k <;> rfl
private lemma update3_one (u v w x : Fin 4 → R) : Function.update ![u, v, w] 1 x = ![u, x, w] := by
  ext k; fin_cases k <;> rfl
private lemma update3_two (u v w x : Fin 4 → R) : Function.update ![u, v, w] 2 x = ![u, v, x] := by
  ext k; fin_cases k <;> rfl
end SpaceTimeVec

section EmbedSpatial
variable {R : Type*} [Zero R]

/-- Embed a spatial 3-vector `a : Fin 3 → R` into space-time $R^4$ with zero temporal component. -/
def embedSpatial (a : Fin 3 → R) : Fin 4 → R := Fin.snoc a 0
/-- Definitional unfolding of `Matrix.embedSpatial`. -/
theorem embedSpatial_def (a : Fin 3 → R) : embedSpatial a = Fin.snoc a 0 := rfl
theorem embedSpatial_eq_spaceTimeVec (a : Fin 3 → R) : embedSpatial a = spaceTimeVec a 0 := rfl
@[simp, grind =] theorem init_embedSpatial (a : Fin 3 → R) : Fin.init (embedSpatial a) = a :=
  Fin.init_snoc (α := fun _ ↦ R) 0 a
@[simp, grind =] theorem embedSpatial_three (a : Fin 3 → R) : embedSpatial a 3 = 0 :=
  Fin.snoc_last (α := fun _ ↦ R) 0 a
@[simp, grind =] theorem embedSpatial_castSucc (a : Fin 3 → R) (i : Fin 3) :
    embedSpatial a i.castSucc = a i := Fin.snoc_castSucc (α := fun _ ↦ R) 0 a i
private lemma embedSpatial_coords (a : Fin 3 → R) :
    embedSpatial a 0 = a 0 ∧ embedSpatial a 1 = a 1 ∧ embedSpatial a 2 = a 2 :=
  ⟨embedSpatial_castSucc a 0, embedSpatial_castSucc a 1, embedSpatial_castSucc a 2⟩
end EmbedSpatial

section TripleCrossRing
variable {R : Type*} [CommRing R]

private lemma det3_of_fn (a b c : Fin 3 → R) :
    Matrix.det ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2
      + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 :=
  Matrix.det_fin_three (Matrix.of ![a, b, c])

private lemma det_vec4_first_row (x u v w : Fin 4 → R) :
    Matrix.det ![x, u, v, w] =
      x 0 * Matrix.det ![![u 1, u 2, u 3], ![v 1, v 2, v 3], ![w 1, w 2, w 3]]
      - x 1 * Matrix.det ![![u 0, u 2, u 3], ![v 0, v 2, v 3], ![w 0, w 2, w 3]]
      + x 2 * Matrix.det ![![u 0, u 1, u 3], ![v 0, v 1, v 3], ![w 0, w 1, w 3]]
      - x 3 * Matrix.det ![![u 0, u 1, u 2], ![v 0, v 1, v 2], ![w 0, w 1, w 2]] := by
  have hL : Matrix.det ![x, u, v, w] = Matrix.det (Matrix.of ![x, u, v, w]) := rfl
  rw [hL, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hsub (j : Fin 4) :=
    Matrix.det_fin_three ((Matrix.of ![x, u, v, w]).submatrix Fin.succ j.succAbove)
  rw [hsub 0, hsub 1, hsub 2, hsub 3, det3_of_fn, det3_of_fn, det3_of_fn, det3_of_fn]
  have hs : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
      (1 : Fin 4).succAbove 2 = 3 ∧ (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧
      (2 : Fin 4).succAbove 2 = 3 ∧ (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 ∧ Fin.succ (2 : Fin 3) = 3 ∧ ((3 : Fin 4) : ℕ) = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Fin.zero_succAbove,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs]; ring

/-- The ternary cross product of three vectors in $R^4$, whose $i$-th coordinate is the $4 \times 4$
determinant with top row equal to the $i$-th standard basis vector. -/
def tripleCross (u v w : Fin 4 → R) : Fin 4 → R :=
  fun i ↦ Matrix.det ![Pi.single i (1 : R), u, v, w]
/-- Definitional unfolding of `Matrix.tripleCross`. -/
theorem tripleCross_def (u v w : Fin 4 → R) :
    tripleCross u v w = fun i ↦ Matrix.det ![Pi.single i (1 : R), u, v, w] := rfl
@[simp, grind =] theorem tripleCross_apply (u v w : Fin 4 → R) (i : Fin 4) :
    tripleCross u v w i = Matrix.det ![Pi.single i (1 : R), u, v, w] := rfl

/-- Bundled alternating trilinear map $(R^4)^3 \to R^4$ representing `Matrix.tripleCross`. -/
def tripleCrossAlternating : AlternatingMap R (Fin 4 → R) (Fin 4 → R) (Fin 3) :=
  AlternatingMap.pi fun i ↦ Matrix.detRowAlternating.curryLeft (Pi.single i (1 : R))
/-- Definitional unfolding of `Matrix.tripleCrossAlternating`. -/
theorem tripleCrossAlternating_def : (tripleCrossAlternating (R := R)) =
    AlternatingMap.pi fun i ↦ Matrix.detRowAlternating.curryLeft (Pi.single i (1 : R)) := rfl
@[simp, grind =] theorem tripleCrossAlternating_apply (m : Fin 3 → Fin 4 → R) (i : Fin 4) :
    tripleCrossAlternating m i = Matrix.det (Matrix.vecCons (Pi.single i (1 : R)) m) := rfl
/-- Applying `Matrix.tripleCrossAlternating` to `![u, v, w]` yields `Matrix.tripleCross u v w`. -/
@[simp, grind =] theorem tripleCrossAlternating_vec3 (u v w : Fin 4 → R) :
    tripleCrossAlternating ![u, v, w] = tripleCross u v w := rfl

/-- Explicit minor formula for coordinate $0$ of `Matrix.tripleCross`. -/
theorem tripleCross_zero (u v w : Fin 4 → R) :
    tripleCross u v w 0 = Matrix.det ![![u 1, u 2, u 3], ![v 1, v 2, v 3], ![w 1, w 2, w 3]] := by
  rw [tripleCross_apply, det_vec4_first_row]; simp
/-- Explicit signed minor formula for coordinate $1$ of `Matrix.tripleCross`. -/
theorem tripleCross_one (u v w : Fin 4 → R) :
    tripleCross u v w 1 = -Matrix.det ![![u 0, u 2, u 3], ![v 0, v 2, v 3], ![w 0, w 2, w 3]] := by
  rw [tripleCross_apply, det_vec4_first_row]; simp
/-- Explicit minor formula for coordinate $2$ of `Matrix.tripleCross`. -/
theorem tripleCross_two (u v w : Fin 4 → R) :
    tripleCross u v w 2 = Matrix.det ![![u 0, u 1, u 3], ![v 0, v 1, v 3], ![w 0, w 1, w 3]] := by
  rw [tripleCross_apply, det_vec4_first_row]; simp
/-- Explicit signed minor formula for coordinate $3$ of `Matrix.tripleCross`. -/
theorem tripleCross_three (u v w : Fin 4 → R) :
    tripleCross u v w 3 = -Matrix.det ![![u 0, u 1, u 2], ![v 0, v 1, v 2], ![w 0, w 1, w 2]] := by
  rw [tripleCross_apply, det_vec4_first_row]; simp

/-- Pairing any vector `x` with `tripleCross u v w` recovers `Matrix.det ![x, u, v, w]`. -/
theorem dotProduct_tripleCross (x u v w : Fin 4 → R) :
    x ⬝ᵥ tripleCross u v w = Matrix.det ![x, u, v, w] := by
  rw [dotProduct, Fin.sum_univ_four, tripleCross_zero, tripleCross_one, tripleCross_two,
    tripleCross_three, det_vec4_first_row]; ring
/-- Symmetric dot-product identity `tripleCross u v w ⬝ᵥ x = Matrix.det ![x, u, v, w]`. -/
theorem tripleCross_dotProduct (u v w x : Fin 4 → R) :
    tripleCross u v w ⬝ᵥ x = Matrix.det ![x, u, v, w] := by
  rw [dotProduct_comm, dotProduct_tripleCross]

/-- Orthogonality of `tripleCross u v w` to its first argument `u`. -/
@[simp] theorem dotProduct_tripleCross_self_first (u v w : Fin 4 → R) :
    u ⬝ᵥ tripleCross u v w = 0 := by
  rw [dotProduct_tripleCross]
  exact Matrix.det_zero_of_row_eq (M := Matrix.of ![u, u, v, w]) (i := 0) (j := 1) (by decide) rfl
/-- Orthogonality of `tripleCross u v w` to its second argument `v`. -/
@[simp] theorem dotProduct_tripleCross_self_second (u v w : Fin 4 → R) :
    v ⬝ᵥ tripleCross u v w = 0 := by
  rw [dotProduct_tripleCross]
  exact Matrix.det_zero_of_row_eq (M := Matrix.of ![v, u, v, w]) (i := 0) (j := 2) (by decide) rfl
/-- Orthogonality of `tripleCross u v w` to its third argument `w`. -/
@[simp] theorem dotProduct_tripleCross_self_third (u v w : Fin 4 → R) :
    w ⬝ᵥ tripleCross u v w = 0 := by
  rw [dotProduct_tripleCross]
  exact Matrix.det_zero_of_row_eq (M := Matrix.of ![w, u, v, w]) (i := 0) (j := 3) (by decide) rfl
@[simp] theorem tripleCross_dotProduct_self_first (u v w : Fin 4 → R) :
    tripleCross u v w ⬝ᵥ u = 0 := by rw [dotProduct_comm, dotProduct_tripleCross_self_first]
@[simp] theorem tripleCross_dotProduct_self_second (u v w : Fin 4 → R) :
    tripleCross u v w ⬝ᵥ v = 0 := by rw [dotProduct_comm, dotProduct_tripleCross_self_second]
@[simp] theorem tripleCross_dotProduct_self_third (u v w : Fin 4 → R) :
    tripleCross u v w ⬝ᵥ w = 0 := by rw [dotProduct_comm, dotProduct_tripleCross_self_third]

/-- Additivity of `tripleCross` in the first slot. -/
theorem tripleCross_add_left (u₁ u₂ v w : Fin 4 → R) :
    tripleCross (u₁ + u₂) v w = tripleCross u₁ v w + tripleCross u₂ v w := by
  simpa only [update3_zero, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_update_add ![u₁, v, w] 0 u₁ u₂
/-- Additivity of `tripleCross` in the second slot. -/
theorem tripleCross_add_mid (u v₁ v₂ w : Fin 4 → R) :
    tripleCross u (v₁ + v₂) w = tripleCross u v₁ w + tripleCross u v₂ w := by
  simpa only [update3_one, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_update_add ![u, v₁, w] 1 v₁ v₂
/-- Additivity of `tripleCross` in the third slot. -/
theorem tripleCross_add_right (u v w₁ w₂ : Fin 4 → R) :
    tripleCross u v (w₁ + w₂) = tripleCross u v w₁ + tripleCross u v w₂ := by
  simpa only [update3_two, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_update_add ![u, v, w₁] 2 w₁ w₂
/-- Scalar linearity of `tripleCross` in the first slot. -/
theorem tripleCross_smul_left (c : R) (u v w : Fin 4 → R) :
    tripleCross (c • u) v w = c • tripleCross u v w := by
  simpa only [update3_zero, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_update_smul ![u, v, w] 0 c u
/-- Scalar linearity of `tripleCross` in the second slot. -/
theorem tripleCross_smul_mid (c : R) (u v w : Fin 4 → R) :
    tripleCross u (c • v) w = c • tripleCross u v w := by
  simpa only [update3_one, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_update_smul ![u, v, w] 1 c v
/-- Scalar linearity of `tripleCross` in the third slot. -/
theorem tripleCross_smul_right (c : R) (u v w : Fin 4 → R) :
    tripleCross u v (c • w) = c • tripleCross u v w := by
  simpa only [update3_two, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_update_smul ![u, v, w] 2 c w
@[simp] theorem tripleCross_zero_left (v w : Fin 4 → R) : tripleCross 0 v w = 0 := by
  simpa using tripleCross_smul_left (0 : R) 0 v w
@[simp] theorem tripleCross_zero_mid (u w : Fin 4 → R) : tripleCross u 0 w = 0 := by
  simpa using tripleCross_smul_mid (0 : R) u 0 w
@[simp] theorem tripleCross_zero_right (u v : Fin 4 → R) : tripleCross u v 0 = 0 := by
  simpa using tripleCross_smul_right (0 : R) u v 0
@[simp] theorem tripleCross_neg_left (u v w : Fin 4 → R) :
    tripleCross (-u) v w = -tripleCross u v w := by simpa using tripleCross_smul_left (-1 : R) u v w
@[simp] theorem tripleCross_neg_mid (u v w : Fin 4 → R) :
    tripleCross u (-v) w = -tripleCross u v w := by simpa using tripleCross_smul_mid (-1 : R) u v w
@[simp] theorem tripleCross_neg_right (u v w : Fin 4 → R) :
    tripleCross u v (-w) = -tripleCross u v w := by
  simpa using tripleCross_smul_right (-1 : R) u v w
theorem tripleCross_sub_left (u₁ u₂ v w : Fin 4 → R) :
    tripleCross (u₁ - u₂) v w = tripleCross u₁ v w - tripleCross u₂ v w := by
  rw [sub_eq_add_neg, tripleCross_add_left, tripleCross_neg_left, sub_eq_add_neg]
theorem tripleCross_sub_mid (u v₁ v₂ w : Fin 4 → R) :
    tripleCross u (v₁ - v₂) w = tripleCross u v₁ w - tripleCross u v₂ w := by
  rw [sub_eq_add_neg, tripleCross_add_mid, tripleCross_neg_mid, sub_eq_add_neg]
theorem tripleCross_sub_right (u v w₁ w₂ : Fin 4 → R) :
    tripleCross u v (w₁ - w₂) = tripleCross u v w₁ - tripleCross u v w₂ := by
  rw [sub_eq_add_neg, tripleCross_add_right, tripleCross_neg_right, sub_eq_add_neg]

/-- Antisymmetry of `tripleCross` under swapping the first two arguments. -/
theorem tripleCross_swap_left (u v w : Fin 4 → R) : tripleCross v u w = -tripleCross u v w := by
  have hvec : ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 = ![v, u, w] := by ext k; fin_cases k <;> rfl
  simpa only [hvec, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_swap ![u, v, w] (i := 0) (j := 1) (by decide)
/-- Antisymmetry of `tripleCross` under swapping the last two arguments. -/
theorem tripleCross_swap_right (u v w : Fin 4 → R) : tripleCross u w v = -tripleCross u v w := by
  have hvec : ![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2 = ![u, w, v] := by ext k; fin_cases k <;> rfl
  simpa only [hvec, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_swap ![u, v, w] (i := 1) (j := 2) (by decide)
/-- Antisymmetry of `tripleCross` under swapping the outer arguments. -/
theorem tripleCross_swap_outer (u v w : Fin 4 → R) : tripleCross w v u = -tripleCross u v w := by
  have hvec : ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 2 = ![w, v, u] := by ext k; fin_cases k <;> rfl
  simpa only [hvec, tripleCrossAlternating_vec3] using
    (tripleCrossAlternating (R := R)).map_swap ![u, v, w] (i := 0) (j := 2) (by decide)
/-- Vanishing of `tripleCross` when its first two arguments coincide. -/
@[simp] theorem tripleCross_self_left (u w : Fin 4 → R) : tripleCross u u w = 0 :=
  (tripleCrossAlternating (R := R)).map_eq_zero_of_eq ![u, u, w] (i := 0) (j := 1) rfl (by decide)
/-- Vanishing of `tripleCross` when its last two arguments coincide. -/
@[simp] theorem tripleCross_self_right (u v : Fin 4 → R) : tripleCross u v v = 0 :=
  (tripleCrossAlternating (R := R)).map_eq_zero_of_eq ![u, v, v] (i := 1) (j := 2) rfl (by decide)
/-- Vanishing of `tripleCross` when its outer arguments coincide. -/
@[simp] theorem tripleCross_self_outer (u v : Fin 4 → R) : tripleCross u v u = 0 :=
  (tripleCrossAlternating (R := R)).map_eq_zero_of_eq ![u, v, u] (i := 0) (j := 2) rfl (by decide)

private lemma tripleCross_eq_of_coords (u v w y : Fin 4 → R)
    (h0 : Matrix.det ![![u 1, u 2, u 3], ![v 1, v 2, v 3], ![w 1, w 2, w 3]] = y 0)
    (h1 : -Matrix.det ![![u 0, u 2, u 3], ![v 0, v 2, v 3], ![w 0, w 2, w 3]] = y 1)
    (h2 : Matrix.det ![![u 0, u 1, u 3], ![v 0, v 1, v 3], ![w 0, w 1, w 3]] = y 2)
    (h3 : -Matrix.det ![![u 0, u 1, u 2], ![v 0, v 1, v 2], ![w 0, w 1, w 2]] = y 3) :
    tripleCross u v w = y := by
  ext i; fin_cases i
  · exact (tripleCross_zero u v w).trans h0
  · exact (tripleCross_one u v w).trans h1
  · exact (tripleCross_two u v w).trans h2
  · exact (tripleCross_three u v w).trans h3

/-- Standard basis identity $e_1 \times e_2 \times e_3 = e_0$ in $R^4$. -/
@[simp] theorem tripleCross_basis_one_two_three :
    tripleCross (Pi.single 1 (1 : R)) (Pi.single 2 (1 : R)) (Pi.single 3 (1 : R)) =
      Pi.single 0 (1 : R) := by apply tripleCross_eq_of_coords <;> simp [det3_of_fn]
/-- Standard basis identity $e_0 \times e_2 \times e_3 = -e_1$ in $R^4$. -/
@[simp] theorem tripleCross_basis_zero_two_three :
    tripleCross (Pi.single 0 (1 : R)) (Pi.single 2 (1 : R)) (Pi.single 3 (1 : R)) =
      -Pi.single 1 (1 : R) := by apply tripleCross_eq_of_coords <;> simp [det3_of_fn]
/-- Standard basis identity $e_0 \times e_1 \times e_3 = e_2$ in $R^4$. -/
@[simp] theorem tripleCross_basis_zero_one_three :
    tripleCross (Pi.single 0 (1 : R)) (Pi.single 1 (1 : R)) (Pi.single 3 (1 : R)) =
      Pi.single 2 (1 : R) := by apply tripleCross_eq_of_coords <;> simp [det3_of_fn]
/-- Standard basis identity $e_0 \times e_1 \times e_2 = -e_3$ in $R^4$. -/
@[simp] theorem tripleCross_basis_zero_one_two :
    tripleCross (Pi.single 0 (1 : R)) (Pi.single 1 (1 : R)) (Pi.single 2 (1 : R)) =
      -Pi.single 3 (1 : R) := by apply tripleCross_eq_of_coords <;> simp [det3_of_fn]

/-- The $3 \times 3$ Gram matrix of three 4-vectors `u, v, w : Fin 4 → R`. -/
def gramMatrix3 (u v w : Fin 4 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ ![u, v, w] i ⬝ᵥ ![u, v, w] j
/-- Definitional unfolding of `Matrix.gramMatrix3`. -/
theorem gramMatrix3_def (u v w : Fin 4 → R) :
    gramMatrix3 u v w = Matrix.of fun i j ↦ ![u, v, w] i ⬝ᵥ ![u, v, w] j := rfl
@[simp, grind =] theorem gramMatrix3_apply (u v w : Fin 4 → R) (i j : Fin 3) :
    gramMatrix3 u v w i j = ![u, v, w] i ⬝ᵥ ![u, v, w] j := rfl
theorem gramMatrix3_eq_mul_transpose (u v w : Fin 4 → R) :
    gramMatrix3 u v w = Matrix.of ![u, v, w] * (Matrix.of ![u, v, w])ᵀ := by
  ext i j; simp [Matrix.mul_apply, dotProduct]

/-- **Cauchy–Binet / Gram-determinant norm identity** for `Matrix.tripleCross`:
`tripleCross u v w ⬝ᵥ tripleCross u v w = (gramMatrix3 u v w).det`. -/
theorem tripleCross_dotProduct_self (u v w : Fin 4 → R) :
    tripleCross u v w ⬝ᵥ tripleCross u v w = (gramMatrix3 u v w).det := by
  rw [dotProduct, Fin.sum_univ_four, tripleCross_zero, tripleCross_one, tripleCross_two,
    tripleCross_three, det3_of_fn, det3_of_fn, det3_of_fn, det3_of_fn, gramMatrix3_def,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    dotProduct, Fin.sum_univ_four]; ring

/-- Spatial component of `tripleCross` on two spatial vectors and a space-time vector:
`Fin.init (tripleCross (embedSpatial u) (embedSpatial v) (spaceTimeVec w dt)) = dt • (u ⨯₃ v)`. -/
theorem init_tripleCross_embedSpatial (u v w : Fin 3 → R) (dt : R) :
    Fin.init (tripleCross (embedSpatial u) (embedSpatial v) (spaceTimeVec w dt)) =
      dt • crossProduct u v := by
  ext i; fin_cases i
  · change tripleCross _ _ _ 0 = (dt • crossProduct u v) 0; rw [tripleCross_zero, det3_of_fn]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      spaceTime_coords, embedSpatial_coords, embedSpatial_three, spaceTimeVec_three, cross_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  · change tripleCross _ _ _ 1 = (dt • crossProduct u v) 1; rw [tripleCross_one, det3_of_fn]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      spaceTime_coords, embedSpatial_coords, embedSpatial_three, spaceTimeVec_three, cross_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  · change tripleCross _ _ _ 2 = (dt • crossProduct u v) 2; rw [tripleCross_two, det3_of_fn]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      spaceTime_coords, embedSpatial_coords, embedSpatial_three, spaceTimeVec_three, cross_apply,
      Pi.smul_apply, smul_eq_mul]; ring

/-- Temporal component of `tripleCross` on two spatial vectors and a space-time vector:
`tripleCross (embedSpatial u) (embedSpatial v) (spaceTimeVec w dt) 3 = -(u ⨯₃ v ⬝ᵥ w)`. -/
theorem tripleCross_embedSpatial_three (u v w : Fin 3 → R) (dt : R) :
    tripleCross (embedSpatial u) (embedSpatial v) (spaceTimeVec w dt) 3 =
      -(crossProduct u v ⬝ᵥ w) := by
  rw [tripleCross_three, det3_of_fn]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    spaceTime_coords, embedSpatial_coords, cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- Space-time decomposition of `tripleCross` on two spatial vectors and a space-time vector. -/
theorem tripleCross_embedSpatial_eq_spaceTimeVec (u v w : Fin 3 → R) (dt : R) :
    tripleCross (embedSpatial u) (embedSpatial v) (spaceTimeVec w dt) =
      spaceTimeVec (dt • crossProduct u v) (-(crossProduct u v ⬝ᵥ w)) := by
  rw [spaceTimeVec_def, ← init_tripleCross_embedSpatial u v w dt,
    ← tripleCross_embedSpatial_three u v w dt]; exact (Fin.snoc_init_self _).symm
end TripleCrossRing

section TripleCrossOrdered
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over a strictly ordered commutative ring, `(gramMatrix3 u v w).det` is nonnegative. -/
theorem det_gramMatrix3_nonneg (u v w : Fin 4 → R) : 0 ≤ (gramMatrix3 u v w).det := by
  rw [← tripleCross_dotProduct_self, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
/-- Over a strictly ordered commutative ring, `tripleCross u v w = 0` iff
`(gramMatrix3 u v w).det = 0`. -/
theorem tripleCross_eq_zero_iff_det_gramMatrix3_eq_zero {u v w : Fin 4 → R} :
    tripleCross u v w = 0 ↔ (gramMatrix3 u v w).det = 0 := by
  rw [← tripleCross_dotProduct_self]
  refine ⟨fun h ↦ by rw [h, zero_dotProduct], fun h ↦ ?_⟩
  rw [dotProduct, Fin.sum_univ_four] at h
  have h0 := mul_self_nonneg (tripleCross u v w 0); have h1 := mul_self_nonneg (tripleCross u v w 1)
  have h2 := mul_self_nonneg (tripleCross u v w 2); have h3 := mul_self_nonneg (tripleCross u v w 3)
  ext i; fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
    exact mul_self_eq_zero.mp (by linarith)
/-- Over a strictly ordered commutative ring, `tripleCross u v w ≠ 0` iff `![u, v, w]` is linearly
independent over `R`. -/
theorem tripleCross_ne_zero_iff_linearIndependent {u v w : Fin 4 → R} :
    tripleCross u v w ≠ 0 ↔ LinearIndependent R ![u, v, w] := by
  rw [ne_eq, tripleCross_eq_zero_iff_det_gramMatrix3_eq_zero, gramMatrix3_eq_mul_transpose]
  exact Matrix.det_mul_transpose_ne_zero_iff (A := Matrix.of ![u, v, w])
/-- Over a strictly ordered commutative ring, `tripleCross u v w = 0` iff `![u, v, w]` is linearly
dependent over `R`. -/
theorem tripleCross_eq_zero_iff_not_linearIndependent {u v w : Fin 4 → R} :
    tripleCross u v w = 0 ↔ ¬LinearIndependent R ![u, v, w] :=
  (not_iff_comm.mp tripleCross_ne_zero_iff_linearIndependent).symm
end TripleCrossOrdered

/-- Non-vacuity witness: over any nontrivial commutative ring, there exist three 4-vectors whose
`tripleCross` is nonzero, alongside three 4-vectors whose `tripleCross` vanishes. -/
theorem exists_tripleCross_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ u v w : Fin 4 → R, tripleCross u v w ≠ 0) ∧
      (∃ u v w : Fin 4 → R, tripleCross u v w = 0) := by
  refine ⟨⟨Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, ?_⟩, ⟨0, 0, 0, tripleCross_zero_left 0 0⟩⟩
  rw [tripleCross_basis_one_two_three]; intro h; have h0 := congr_fun h 0; simp at h0
end Matrix

namespace EuclideanGeometry
open Matrix
open scoped Matrix
section PrismBasis

/-- The six bilinear reference-prism shape functions on $(\zeta_1, \zeta_2, \tau) \in \mathbb{R}^3$.
-/
def prismBasis (k : Fin 6) (ζ₁ ζ₂ τ : ℝ) : ℝ :=
  match k with
  | 0 => (1 - ζ₁ - ζ₂) * (1 - τ) | 1 => ζ₁ * (1 - τ) | 2 => ζ₂ * (1 - τ)
  | 3 => (1 - ζ₁ - ζ₂) * τ | 4 => ζ₁ * τ | 5 => ζ₂ * τ
/-- Definitional unfolding of `EuclideanGeometry.prismBasis`. -/
theorem prismBasis_def (k : Fin 6) (ζ₁ ζ₂ τ : ℝ) :
    prismBasis k ζ₁ ζ₂ τ = match k with
      | 0 => (1 - ζ₁ - ζ₂) * (1 - τ) | 1 => ζ₁ * (1 - τ) | 2 => ζ₂ * (1 - τ)
      | 3 => (1 - ζ₁ - ζ₂) * τ | 4 => ζ₁ * τ | 5 => ζ₂ * τ := rfl
@[simp, grind =] theorem prismBasis_zero (ζ₁ ζ₂ τ : ℝ) :
    prismBasis 0 ζ₁ ζ₂ τ = (1 - ζ₁ - ζ₂) * (1 - τ) := rfl
@[simp, grind =] theorem prismBasis_one (ζ₁ ζ₂ τ : ℝ) : prismBasis 1 ζ₁ ζ₂ τ = ζ₁ * (1 - τ) := rfl
@[simp, grind =] theorem prismBasis_two (ζ₁ ζ₂ τ : ℝ) : prismBasis 2 ζ₁ ζ₂ τ = ζ₂ * (1 - τ) := rfl
@[simp, grind =] theorem prismBasis_three (ζ₁ ζ₂ τ : ℝ) :
    prismBasis 3 ζ₁ ζ₂ τ = (1 - ζ₁ - ζ₂) * τ := rfl
@[simp, grind =] theorem prismBasis_four (ζ₁ ζ₂ τ : ℝ) : prismBasis 4 ζ₁ ζ₂ τ = ζ₁ * τ := rfl
@[simp, grind =] theorem prismBasis_five (ζ₁ ζ₂ τ : ℝ) : prismBasis 5 ζ₁ ζ₂ τ = ζ₂ * τ := rfl
/-- Partition of unity for the six bilinear triangular-prism basis functions. -/
@[simp] theorem sum_prismBasis (ζ₁ ζ₂ τ : ℝ) : ∑ k : Fin 6, prismBasis k ζ₁ ζ₂ τ = 1 := by
  rw [Fin.sum_univ_six]; simp only [prismBasis]; ring

/-- The six vertices of the reference triangular prism $\widehat{T} \times [0, 1]$. -/
def prismRefVertex (k : Fin 6) : ℝ × ℝ × ℝ :=
  match k with
  | 0 => (0, 0, 0) | 1 => (1, 0, 0) | 2 => (0, 1, 0)
  | 3 => (0, 0, 1) | 4 => (1, 0, 1) | 5 => (0, 1, 1)
/-- Definitional unfolding of `EuclideanGeometry.prismRefVertex`. -/
theorem prismRefVertex_def (k : Fin 6) : prismRefVertex k = match k with
    | 0 => (0, 0, 0) | 1 => (1, 0, 0) | 2 => (0, 1, 0)
    | 3 => (0, 0, 1) | 4 => (1, 0, 1) | 5 => (0, 1, 1) := rfl
/-- Kronecker-delta interpolation property of `prismBasis` at the six reference-prism vertices. -/
@[simp] theorem prismBasis_prismRefVertex (k j : Fin 6) :
    prismBasis k (prismRefVertex j).1 (prismRefVertex j).2.1 (prismRefVertex j).2.2 =
      if k = j then 1 else 0 := by fin_cases k <;> fin_cases j <;> norm_num [prismRefVertex]
/-- Nonnegativity of `prismBasis` on the reference triangular prism. -/
theorem prismBasis_nonneg (k : Fin 6) {ζ₁ ζ₂ τ : ℝ}
    (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂) (hζ : ζ₁ + ζ₂ ≤ 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    0 ≤ prismBasis k ζ₁ ζ₂ τ := by
  have h1ζ : 0 ≤ 1 - ζ₁ - ζ₂ := by linarith
  have h1τ : 0 ≤ 1 - τ := by linarith
  fin_cases k <;> dsimp [prismBasis] <;> exact mul_nonneg (by assumption) (by assumption)
/-- Upper bound `prismBasis k ζ₁ ζ₂ τ ≤ 1` on the reference triangular prism. -/
theorem prismBasis_le_one (k : Fin 6) {ζ₁ ζ₂ τ : ℝ}
    (hζ₁ : 0 ≤ ζ₁) (hζ₂ : 0 ≤ ζ₂) (hζ : ζ₁ + ζ₂ ≤ 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    prismBasis k ζ₁ ζ₂ τ ≤ 1 := by
  have hle := Finset.single_le_sum (fun j _ ↦ prismBasis_nonneg j hζ₁ hζ₂ hζ hτ₀ hτ₁)
    (Finset.mem_univ k)
  linarith [sum_prismBasis ζ₁ ζ₂ τ]

end PrismBasis

section PrismSurface

/-- Linearly interpolated first edge vector $(1 - \tau)(A_1 - A_0) + \tau(B_1 - B_0)$. -/
def prismEdge1 (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) : Fin 3 → ℝ :=
  (1 - τ) • (A 1 - A 0) + τ • (B 1 - B 0)
/-- Definitional unfolding of `EuclideanGeometry.prismEdge1`. -/
theorem prismEdge1_def (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) :
    prismEdge1 A B τ = (1 - τ) • (A 1 - A 0) + τ • (B 1 - B 0) := rfl
@[simp, grind =] theorem prismEdge1_apply (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) (i : Fin 3) :
    prismEdge1 A B τ i = (1 - τ) * (A 1 i - A 0 i) + τ * (B 1 i - B 0 i) := rfl
/-- Linearly interpolated second edge vector $(1 - \tau)(A_2 - A_0) + \tau(B_2 - B_0)$. -/
def prismEdge2 (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) : Fin 3 → ℝ :=
  (1 - τ) • (A 2 - A 0) + τ • (B 2 - B 0)
/-- Definitional unfolding of `EuclideanGeometry.prismEdge2`. -/
theorem prismEdge2_def (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) :
    prismEdge2 A B τ = (1 - τ) • (A 2 - A 0) + τ • (B 2 - B 0) := rfl
@[simp, grind =] theorem prismEdge2_apply (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) (i : Fin 3) :
    prismEdge2 A B τ i = (1 - τ) * (A 2 i - A 0 i) + τ * (B 2 i - B 0 i) := rfl

/-- Bilinear space-time parameterization $\Phi \colon \mathbb{R}^3 \to \mathbb{R}^4$ of a moving
spatial triangle with vertices `A` at $t_0$ and `B` at $t_0 + \Delta t$. -/
def prismMap (A B : Fin 3 → Fin 3 → ℝ) (t₀ dt ζ₁ ζ₂ τ : ℝ) : Fin 4 → ℝ :=
  spaceTimeVec
    (prismBasis 0 ζ₁ ζ₂ τ • A 0 + prismBasis 1 ζ₁ ζ₂ τ • A 1 + prismBasis 2 ζ₁ ζ₂ τ • A 2
      + prismBasis 3 ζ₁ ζ₂ τ • B 0 + prismBasis 4 ζ₁ ζ₂ τ • B 1 + prismBasis 5 ζ₁ ζ₂ τ • B 2)
    (t₀ + τ * dt)
/-- Definitional unfolding of `EuclideanGeometry.prismMap`. -/
theorem prismMap_def (A B : Fin 3 → Fin 3 → ℝ) (t₀ dt ζ₁ ζ₂ τ : ℝ) :
    prismMap A B t₀ dt ζ₁ ζ₂ τ = spaceTimeVec
      (prismBasis 0 ζ₁ ζ₂ τ • A 0 + prismBasis 1 ζ₁ ζ₂ τ • A 1 + prismBasis 2 ζ₁ ζ₂ τ • A 2
        + prismBasis 3 ζ₁ ζ₂ τ • B 0 + prismBasis 4 ζ₁ ζ₂ τ • B 1 + prismBasis 5 ζ₁ ζ₂ τ • B 2)
      (t₀ + τ * dt) := rfl
@[simp, grind =] theorem init_prismMap (A B : Fin 3 → Fin 3 → ℝ) (t₀ dt ζ₁ ζ₂ τ : ℝ) :
    Fin.init (prismMap A B t₀ dt ζ₁ ζ₂ τ) =
      prismBasis 0 ζ₁ ζ₂ τ • A 0 + prismBasis 1 ζ₁ ζ₂ τ • A 1 + prismBasis 2 ζ₁ ζ₂ τ • A 2
        + prismBasis 3 ζ₁ ζ₂ τ • B 0 + prismBasis 4 ζ₁ ζ₂ τ • B 1 + prismBasis 5 ζ₁ ζ₂ τ • B 2 :=
  init_spaceTimeVec _ _
@[simp, grind =] theorem prismMap_three (A B : Fin 3 → Fin 3 → ℝ) (t₀ dt ζ₁ ζ₂ τ : ℝ) :
    prismMap A B t₀ dt ζ₁ ζ₂ τ 3 = t₀ + τ * dt := spaceTimeVec_three _ _

/-- First spatial tangent vector $\partial_{\zeta_1} \Phi$ of `prismMap`. -/
def prismTangentZeta1 (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) : Fin 4 → ℝ :=
  embedSpatial (prismEdge1 A B τ)
/-- Definitional unfolding of `EuclideanGeometry.prismTangentZeta1`. -/
theorem prismTangentZeta1_def (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) :
    prismTangentZeta1 A B τ = embedSpatial (prismEdge1 A B τ) := rfl
/-- Second spatial tangent vector $\partial_{\zeta_2} \Phi$ of `prismMap`. -/
def prismTangentZeta2 (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) : Fin 4 → ℝ :=
  embedSpatial (prismEdge2 A B τ)
/-- Definitional unfolding of `EuclideanGeometry.prismTangentZeta2`. -/
theorem prismTangentZeta2_def (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) :
    prismTangentZeta2 A B τ = embedSpatial (prismEdge2 A B τ) := rfl
/-- Temporal-direction tangent vector $\partial_\tau \Phi$ of `prismMap`. -/
def prismTangentTau (A B : Fin 3 → Fin 3 → ℝ) (dt ζ₁ ζ₂ : ℝ) : Fin 4 → ℝ :=
  spaceTimeVec ((1 - ζ₁ - ζ₂) • (B 0 - A 0) + ζ₁ • (B 1 - A 1) + ζ₂ • (B 2 - A 2)) dt
/-- Definitional unfolding of `EuclideanGeometry.prismTangentTau`. -/
theorem prismTangentTau_def (A B : Fin 3 → Fin 3 → ℝ) (dt ζ₁ ζ₂ : ℝ) :
    prismTangentTau A B dt ζ₁ ζ₂ =
      spaceTimeVec ((1 - ζ₁ - ζ₂) • (B 0 - A 0) + ζ₁ • (B 1 - A 1) + ζ₂ • (B 2 - A 2)) dt := rfl

private lemma hasDerivAt_affine (c₁ c₀ x : ℝ) : HasDerivAt (fun s : ℝ ↦ c₁ * s + c₀) c₁ x := by
  simpa using ((hasDerivAt_id x).const_mul c₁).add_const c₀
private lemma hasDerivAt_spaceTimeVec {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {g : ℝ → ℝ} {g' x : ℝ}
    (hf : ∀ k : Fin 3, HasDerivAt (fun s ↦ f s k) (f' k) x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ spaceTimeVec (f s) (g s)) (spaceTimeVec f' g') x := by
  rw [hasDerivAt_pi]; intro i; refine Fin.lastCases (by simpa [Fin.last] using hg) (fun k ↦ ?_) i
  simpa [spaceTimeVec_castSucc] using hf k

/-- `prismTangentZeta1` is the exact coordinate partial derivative of `prismMap` in $\zeta_1$. -/
theorem hasDerivAt_prismMap_zeta1 (A B : Fin 3 → Fin 3 → ℝ) (t₀ dt ζ₁ ζ₂ τ : ℝ) :
    HasDerivAt (fun s ↦ prismMap A B t₀ dt s ζ₂ τ) (prismTangentZeta1 A B τ) ζ₁ := by
  refine hasDerivAt_spaceTimeVec (fun k ↦ ?_) (hasDerivAt_const ζ₁ (t₀ + τ * dt))
  convert hasDerivAt_affine (prismEdge1 A B τ k)
    ((1 - ζ₂) * ((1 - τ) * A 0 k + τ * B 0 k) + ζ₂ * ((1 - τ) * A 2 k + τ * B 2 k)) ζ₁ using 1
  ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, prismBasis, prismEdge1_apply]; ring
/-- `prismTangentZeta2` is the exact coordinate partial derivative of `prismMap` in $\zeta_2$. -/
theorem hasDerivAt_prismMap_zeta2 (A B : Fin 3 → Fin 3 → ℝ) (t₀ dt ζ₁ ζ₂ τ : ℝ) :
    HasDerivAt (fun s ↦ prismMap A B t₀ dt ζ₁ s τ) (prismTangentZeta2 A B τ) ζ₂ := by
  refine hasDerivAt_spaceTimeVec (fun k ↦ ?_) (hasDerivAt_const ζ₂ (t₀ + τ * dt))
  convert hasDerivAt_affine (prismEdge2 A B τ k)
    ((1 - ζ₁) * ((1 - τ) * A 0 k + τ * B 0 k) + ζ₁ * ((1 - τ) * A 1 k + τ * B 1 k)) ζ₂ using 1
  ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, prismBasis, prismEdge2_apply]; ring
/-- `prismTangentTau` is the exact coordinate partial derivative of `prismMap` in $\tau$. -/
theorem hasDerivAt_prismMap_tau (A B : Fin 3 → Fin 3 → ℝ) (t₀ dt ζ₁ ζ₂ τ : ℝ) :
    HasDerivAt (fun s ↦ prismMap A B t₀ dt ζ₁ ζ₂ s) (prismTangentTau A B dt ζ₁ ζ₂) τ := by
  refine hasDerivAt_spaceTimeVec (fun k ↦ ?_)
    (by convert hasDerivAt_affine dt t₀ τ using 1; ext; ring)
  convert hasDerivAt_affine (((1 - ζ₁ - ζ₂) • (B 0 - A 0) + ζ₁ • (B 1 - A 1) + ζ₂ • (B 2 - A 2)) k)
    ((1 - ζ₁ - ζ₂) * A 0 k + ζ₁ * A 1 k + ζ₂ * A 2 k) τ using 1
  ext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, prismBasis]; ring

/-- Pointwise 4D space-time surface normal of `prismMap`. -/
def prismNormal (A B : Fin 3 → Fin 3 → ℝ) (dt ζ₁ ζ₂ τ : ℝ) : Fin 4 → ℝ :=
  tripleCross (prismTangentZeta1 A B τ) (prismTangentZeta2 A B τ) (prismTangentTau A B dt ζ₁ ζ₂)
/-- Definitional unfolding of `EuclideanGeometry.prismNormal`. -/
theorem prismNormal_def (A B : Fin 3 → Fin 3 → ℝ) (dt ζ₁ ζ₂ τ : ℝ) :
    prismNormal A B dt ζ₁ ζ₂ τ = tripleCross (prismTangentZeta1 A B τ) (prismTangentZeta2 A B τ)
      (prismTangentTau A B dt ζ₁ ζ₂) := rfl
/-- Spatial part of `prismNormal`: independent of $(\zeta_1, \zeta_2)$ and quadratic in $\tau$. -/
@[simp, grind =] theorem init_prismNormal (A B : Fin 3 → Fin 3 → ℝ) (dt ζ₁ ζ₂ τ : ℝ) :
    Fin.init (prismNormal A B dt ζ₁ ζ₂ τ) =
      dt • crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) :=
  init_tripleCross_embedSpatial _ _ _ _
/-- Polynomial expansion in $\tau$ of `prismEdge1 A B τ ⨯₃ prismEdge2 A B τ`. -/
theorem crossProduct_prismEdge1_prismEdge2 (A B : Fin 3 → Fin 3 → ℝ) (τ : ℝ) :
    crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) =
      (1 - τ) ^ 2 • crossProduct (A 1 - A 0) (A 2 - A 0)
        + ((1 - τ) * τ) •
            (crossProduct (A 1 - A 0) (B 2 - B 0) + crossProduct (B 1 - B 0) (A 2 - A 0))
        + τ ^ 2 • crossProduct (B 1 - B 0) (B 2 - B 0) := by
  rw [prismEdge1_def, prismEdge2_def]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Temporal part of `prismNormal`: affine in $(\zeta_1, \zeta_2)$ and quadratic in $\tau$. -/
@[simp, grind =] theorem prismNormal_three (A B : Fin 3 → Fin 3 → ℝ) (dt ζ₁ ζ₂ τ : ℝ) :
    prismNormal A B dt ζ₁ ζ₂ τ 3 =
      -(crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) ⬝ᵥ
        ((1 - ζ₁ - ζ₂) • (B 0 - A 0) + ζ₁ • (B 1 - A 1) + ζ₂ • (B 2 - A 2))) :=
  tripleCross_embedSpatial_three _ _ _ _

/-- Exact closed-form integrated 4D normal vector of a bilinear moving triangular prism over
$\widehat{T} \times [0, 1]$. -/
noncomputable def integratedPrismNormal (A B : Fin 3 → Fin 3 → ℝ) (dt : ℝ) : Fin 4 → ℝ :=
  let nAvg := crossProduct (A 1 - A 0) (A 2 - A 0)
    + (1 / 2 : ℝ) • (crossProduct (A 1 - A 0) (B 2 - B 0) + crossProduct (B 1 - B 0) (A 2 - A 0))
    + crossProduct (B 1 - B 0) (B 2 - B 0)
  spaceTimeVec ((dt / 6) • nAvg)
    (-(1 / 18 : ℝ) * (nAvg ⬝ᵥ ((B 0 - A 0) + (B 1 - A 1) + (B 2 - A 2))))
/-- Definitional unfolding of `EuclideanGeometry.integratedPrismNormal`. -/
theorem integratedPrismNormal_def (A B : Fin 3 → Fin 3 → ℝ) (dt : ℝ) :
    integratedPrismNormal A B dt =
      let nAvg := crossProduct (A 1 - A 0) (A 2 - A 0)
        + (1 / 2 : ℝ) •
            (crossProduct (A 1 - A 0) (B 2 - B 0) + crossProduct (B 1 - B 0) (A 2 - A 0))
        + crossProduct (B 1 - B 0) (B 2 - B 0)
      spaceTimeVec ((dt / 6) • nAvg)
        (-(1 / 18 : ℝ) * (nAvg ⬝ᵥ ((B 0 - A 0) + (B 1 - A 1) + (B 2 - A 2)))) := rfl
/-- Spatial part of `integratedPrismNormal`. -/
@[simp, grind =] theorem init_integratedPrismNormal (A B : Fin 3 → Fin 3 → ℝ) (dt : ℝ) :
    Fin.init (integratedPrismNormal A B dt) =
      (dt / 6) • (crossProduct (A 1 - A 0) (A 2 - A 0)
        + (1 / 2 : ℝ) •
            (crossProduct (A 1 - A 0) (B 2 - B 0) + crossProduct (B 1 - B 0) (A 2 - A 0))
        + crossProduct (B 1 - B 0) (B 2 - B 0)) := init_spaceTimeVec _ _
/-- Temporal part of `integratedPrismNormal`, independent of the time-step `dt`. -/
@[simp, grind =] theorem integratedPrismNormal_three (A B : Fin 3 → Fin 3 → ℝ) (dt : ℝ) :
    integratedPrismNormal A B dt 3 =
      -(1 / 18 : ℝ) * ((crossProduct (A 1 - A 0) (A 2 - A 0)
        + (1 / 2 : ℝ) •
            (crossProduct (A 1 - A 0) (B 2 - B 0) + crossProduct (B 1 - B 0) (A 2 - A 0))
        + crossProduct (B 1 - B 0) (B 2 - B 0)) ⬝ᵥ
        ((B 0 - A 0) + (B 1 - A 1) + (B 2 - A 2))) := spaceTimeVec_three _ _

private lemma integral_quad (q₂ q₁ q₀ a b : ℝ) :
    ∫ x in a..b, (q₂ * x ^ 2 + q₁ * x + q₀) =
      q₂ * (b ^ 3 / 3 - a ^ 3 / 3) + q₁ * (b ^ 2 / 2 - a ^ 2 / 2) + q₀ * (b - a) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ q₂ * (s ^ 3 / 3) + q₁ * (s ^ 2 / 2) + q₀ * s)
        (q₂ * x ^ 2 + q₁ * x + q₀) x := fun x _ ↦ by
    have h3 : HasDerivAt (fun s : ℝ ↦ q₂ * (s ^ 3 / 3)) (q₂ * x ^ 2) x := by
      convert ((hasDerivAt_pow 3 x).div_const 3).const_mul q₂ using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ q₁ * (s ^ 2 / 2)) (q₁ * x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).const_mul q₁ using 1; ring
    exact (h3.add h2).add (by simpa using (hasDerivAt_id x).const_mul q₀)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const).intervalIntegrable a b)]; ring

private lemma integral_ref_triangle_affine (α β γ : ℝ) :
    (∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁),
      ((1 - ζ₁ - ζ₂) * α + ζ₁ * β + ζ₂ * γ)) = (α + β + γ) / 6 := by
  have hinner (ζ₁ : ℝ) :
      (∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), ((1 - ζ₁ - ζ₂) * α + ζ₁ * β + ζ₂ * γ)) =
        ((α + γ) / 2 - β) * ζ₁ ^ 2 + (β - α - γ) * ζ₁ + (α + γ) / 2 := by
    have hrew : (fun ζ₂ : ℝ ↦ (1 - ζ₁ - ζ₂) * α + ζ₁ * β + ζ₂ * γ) =
        fun ζ₂ ↦ 0 * ζ₂ ^ 2 + (γ - α) * ζ₂ + ((1 - ζ₁) * α + ζ₁ * β) := by ext ζ₂; ring
    rw [hrew, integral_quad]; ring
  simp_rw [hinner]; rw [integral_quad]; ring

private lemma integral_prismNormal_spatial (A B : Fin 3 → Fin 3 → ℝ) (dt : ℝ) (k : Fin 3) :
    (∫ τ in (0 : ℝ)..1, ∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁),
      prismNormal A B dt ζ₁ ζ₂ τ k.castSucc) = integratedPrismNormal A B dt k.castSucc := by
  have hcoord (ζ₁ ζ₂ τ : ℝ) : prismNormal A B dt ζ₁ ζ₂ τ k.castSucc =
      dt * crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) k := by
    simpa [Fin.init] using congr_fun (init_prismNormal A B dt ζ₁ ζ₂ τ) k
  simp_rw [hcoord]
  have htri (τ : ℝ) : (∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁),
      dt * crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) k) =
      (dt / 2) * crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) k := by
    let c := dt * crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) k
    have hc := integral_ref_triangle_affine c c c
    have heq : (fun ζ₁ : ℝ ↦ ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), ((1 - ζ₁ - ζ₂) * c + ζ₁ * c + ζ₂ * c)) =
        fun ζ₁ ↦ ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), c := by ext ζ₁; congr 1; ext ζ₂; ring
    rw [heq] at hc; dsimp [c] at hc; linarith
  simp_rw [htri]
  let cA := crossProduct (A 1 - A 0) (A 2 - A 0) k
  let cM := crossProduct (A 1 - A 0) (B 2 - B 0) k + crossProduct (B 1 - B 0) (A 2 - A 0) k
  let cB := crossProduct (B 1 - B 0) (B 2 - B 0) k
  have hpoly : (fun τ : ℝ ↦ (dt / 2) * crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) k) =
      fun τ ↦ ((dt / 2) * (cA - cM + cB)) * τ ^ 2 +
        ((dt / 2) * (-2 * cA + cM)) * τ + (dt / 2) * cA := by
    ext τ; have hcp := congr_fun (crossProduct_prismEdge1_prismEdge2 A B τ) k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcp; rw [hcp]; dsimp [cA, cM, cB]; ring
  rw [hpoly, integral_quad, integratedPrismNormal_def, spaceTimeVec_castSucc]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp [cA, cM, cB]; ring

/-- **Exact Prism-Normal Integration Theorem**: the iterated interval integral of
`prismNormal A B dt ζ₁ ζ₂ τ i` over $\widehat{T} \times [0, 1]$ equals
`integratedPrismNormal A B dt i` for every `i : Fin 4`. -/
theorem integral_prismNormal_eq_integratedPrismNormal (A B : Fin 3 → Fin 3 → ℝ) (dt : ℝ)
    (i : Fin 4) :
    (∫ τ in (0 : ℝ)..1, ∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁),
      prismNormal A B dt ζ₁ ζ₂ τ i) = integratedPrismNormal A B dt i := by
  refine Fin.lastCases ?_ (fun k ↦ integral_prismNormal_spatial A B dt k) i
  change (∫ τ in (0 : ℝ)..1, ∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁),
      prismNormal A B dt ζ₁ ζ₂ τ 3) = integratedPrismNormal A B dt 3
  have htri (τ : ℝ) :
      (∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), prismNormal A B dt ζ₁ ζ₂ τ 3) =
        -(crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) ⬝ᵥ
          ((B 0 - A 0) + (B 1 - A 1) + (B 2 - A 2))) / 6 := by
    let w (j : Fin 3) := -(crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) ⬝ᵥ (B j - A j))
    have heq : (fun ζ₁ : ℝ ↦ ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), prismNormal A B dt ζ₁ ζ₂ τ 3) =
        fun ζ₁ ↦ ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), ((1 - ζ₁ - ζ₂) * w 0 + ζ₁ * w 1 + ζ₂ * w 2) := by
      ext ζ₁; congr 1; ext ζ₂; rw [prismNormal_three]; dsimp [w]
      simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [heq, integral_ref_triangle_affine]; dsimp [w]
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]; ring
  simp_rw [htri]
  let dSum := (B 0 - A 0) + (B 1 - A 1) + (B 2 - A 2)
  let pA := crossProduct (A 1 - A 0) (A 2 - A 0) ⬝ᵥ dSum
  let pM := (crossProduct (A 1 - A 0) (B 2 - B 0) + crossProduct (B 1 - B 0) (A 2 - A 0)) ⬝ᵥ dSum
  let pB := crossProduct (B 1 - B 0) (B 2 - B 0) ⬝ᵥ dSum
  have hpoly : (fun τ : ℝ ↦ -(crossProduct (prismEdge1 A B τ) (prismEdge2 A B τ) ⬝ᵥ dSum) / 6) =
      fun τ ↦ (-(pA - pM + pB) / 6) * τ ^ 2 + (-(-2 * pA + pM) / 6) * τ + (-pA / 6) := by
    ext τ; rw [crossProduct_prismEdge1_prismEdge2]; dsimp [pA, pM, pB]
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpoly, integral_quad, integratedPrismNormal_three]; dsimp [pA, pM, pB, dSum]
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

end PrismSurface

section GeometricConservationLaw

/-- Signed volume $\frac{1}{6}\det(P_1 - P_0, P_2 - P_0, P_3 - P_0)$ of a tetrahedron. -/
noncomputable def signedTetVolume (P : Fin 4 → Fin 3 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * Matrix.det ![P 1 - P 0, P 2 - P 0, P 3 - P 0]
/-- Definitional unfolding of `EuclideanGeometry.signedTetVolume`. -/
theorem signedTetVolume_def (P : Fin 4 → Fin 3 → ℝ) :
    signedTetVolume P = (1 / 6 : ℝ) * Matrix.det ![P 1 - P 0, P 2 - P 0, P 3 - P 0] := rfl
@[simp] theorem signedTetVolume_add_const (P : Fin 4 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    signedTetVolume (fun k ↦ P k + c) = signedTetVolume P := by
  simp only [signedTetVolume_def, add_sub_add_right_eq_sub]
/-- Signed volume $\frac{1}{6}\det(V_0, V_1, V_2)$ of the origin pyramid over triangle $V$. -/
noncomputable def signedTriOriginVol (V : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * Matrix.det ![V 0, V 1, V 2]
/-- Definitional unfolding of `EuclideanGeometry.signedTriOriginVol`. -/
theorem signedTriOriginVol_def (V : Fin 3 → Fin 3 → ℝ) :
    signedTriOriginVol V = (1 / 6 : ℝ) * Matrix.det ![V 0, V 1, V 2] := rfl
/-- Outward-oriented vertex-index triples for the four boundary faces of a tetrahedron. -/
def tetFaceVertices (k : Fin 4) : Fin 3 → Fin 4 :=
  match k with | 0 => ![1, 2, 3] | 1 => ![0, 3, 2] | 2 => ![0, 1, 3] | 3 => ![0, 2, 1]
/-- Definitional unfolding of `EuclideanGeometry.tetFaceVertices`. -/
theorem tetFaceVertices_def (k : Fin 4) : tetFaceVertices k =
    match k with | 0 => ![1, 2, 3] | 1 => ![0, 3, 2] | 2 => ![0, 1, 3] | 3 => ![0, 2, 1] := rfl
private lemma det3_of_fn (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2
      + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 :=
  Matrix.det_fin_three (Matrix.of ![a, b, c])
theorem signedTetVolume_smul (c : ℝ) (P : Fin 4 → Fin 3 → ℝ) :
    signedTetVolume (fun k ↦ c • P k) = c ^ 3 * signedTetVolume P := by
  rw [signedTetVolume_def, signedTetVolume_def, det3_of_fn, det3_of_fn]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Decompose `signedTetVolume P` into the signed origin-pyramid volumes of its four faces. -/
theorem sum_signedTriOriginVol_tetFaceVertices (P : Fin 4 → Fin 3 → ℝ) :
    (∑ k : Fin 4, signedTriOriginVol (P ∘ tetFaceVertices k)) = signedTetVolume P := by
  rw [Fin.sum_univ_four, signedTetVolume_def]
  simp only [signedTriOriginVol_def, Function.comp_def, tetFaceVertices, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, det3_of_fn, Pi.sub_apply]; ring

/-- Combinatorial closed-surface (2-cycle) condition: every directed edge $(a, b)$ appears the same
number of times as its reversal $(b, a)$ across the boundary edges of `faces`. -/
def IsClosedTriSurface {ι : Type*} [DecidableEq ι] (faces : List (Fin 3 → ι)) : Prop :=
  ∀ a b : ι, (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (a, b) =
    (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (b, a)
/-- Definitional unfolding of `EuclideanGeometry.IsClosedTriSurface`. -/
theorem isClosedTriSurface_def {ι : Type*} [DecidableEq ι] (faces : List (Fin 3 → ι)) :
    IsClosedTriSurface faces = ∀ a b : ι,
      (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (a, b) =
        (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (b, a) := rfl
@[simp, grind =] theorem isClosedTriSurface_iff {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} :
    IsClosedTriSurface faces ↔ ∀ a b : ι,
      (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (a, b) =
        (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (b, a) := Iff.rfl
/-- The four outward-oriented faces of a tetrahedron form a closed oriented triangulated surface. -/
theorem isClosedTriSurface_tetFaces : IsClosedTriSurface (List.ofFn tetFaceVertices) := by
  rw [isClosedTriSurface_iff]; decide

private lemma list_sum_eq_sum_toFinset_count {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (g : α → M) : (l.map g).sum = ∑ x ∈ l.toFinset, l.count x • g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, List.toFinset_cons]
    by_cases ha : a ∈ as.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      conv_rhs => rw [← Finset.add_sum_erase _ _ ha, List.count_cons_self, succ_nsmul,
        add_comm (as.count a • g a), add_assoc]
      rw [← Finset.add_sum_erase _ _ ha]; congr 2
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hx).symm]
    · rw [Finset.sum_insert ha, List.count_cons_self,
        List.count_eq_zero.mpr (mt List.mem_toFinset.mpr ha), zero_add, one_nsmul]; congr 1
      exact Finset.sum_congr rfl fun x hx ↦ by
        have hne : a ≠ x := fun h ↦ ha (h ▸ hx); rw [List.count_cons_of_ne hne]

/-- **Skew-Symmetric Edge Cancellation Lemma**: on any closed oriented triangulated surface
`IsClosedTriSurface faces`, summing a skew-symmetric real vector-valued edge function around all
face boundaries yields exact zero. -/
theorem sum_skewEdge_eq_zero_of_isClosedTriSurface {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [Module ℝ G] {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (edgeFn : ι → ι → G) (hskew : ∀ a b, edgeFn a b = -edgeFn b a) :
    (faces.map fun f ↦ edgeFn (f 0) (f 1) + edgeFn (f 1) (f 2) + edgeFn (f 2) (f 0)).sum = 0 := by
  let edges : List (ι × ι) := faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]
  have hflat : (faces.map fun f ↦ edgeFn (f 0) (f 1) + edgeFn (f 1) (f 2) + edgeFn (f 2) (f 0)).sum
      = (edges.map fun p ↦ edgeFn p.1 p.2).sum := by
    dsimp [edges]; clear hclosed edges; induction faces with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      rw [ih]; simp [add_assoc]
  rw [hflat, list_sum_eq_sum_toFinset_count]
  change ∑ p ∈ edges.toFinset, edges.count p • edgeFn p.1 p.2 = 0
  have hswap : ∑ p ∈ edges.toFinset, edges.count p • edgeFn p.1 p.2 =
      ∑ p ∈ edges.toFinset, -(edges.count p • edgeFn p.1 p.2) := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) (fun ⟨a, b⟩ hp ↦ ?_)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.swap_injective h)
      (fun ⟨a, b⟩ hp ↦ ⟨(b, a), ?_, rfl⟩) (fun ⟨a, b⟩ _ ↦ ?_)
    · rw [List.mem_toFinset, ← List.count_pos_iff] at hp ⊢; dsimp [edges] at hp ⊢; rwa [← hclosed]
    · rw [List.mem_toFinset, ← List.count_pos_iff] at hp ⊢; dsimp [edges] at hp ⊢; rwa [hclosed]
    · dsimp [edges]; rw [hclosed a b, hskew b a, smul_neg, neg_neg]
  rw [Finset.sum_neg_distrib] at hswap
  have h2 : (2 : ℝ) • ∑ p ∈ edges.toFinset, edges.count p • edgeFn p.1 p.2 = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hswap
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private noncomputable def spatialEdgeFlux {ι : Type*} (pos0 pos1 : ι → Fin 3 → ℝ) (dt : ℝ)
    (a b : ι) : Fin 3 → ℝ :=
  (dt / 6) • (crossProduct (pos0 a) (pos0 b)
    + (1 / 2 : ℝ) • (crossProduct (pos0 a) (pos1 b) + crossProduct (pos1 a) (pos0 b))
    + crossProduct (pos1 a) (pos1 b))
private lemma spatialEdgeFlux_skew {ι : Type*} (pos0 pos1 : ι → Fin 3 → ℝ) (dt : ℝ) (a b : ι) :
    spatialEdgeFlux pos0 pos1 dt a b = -spatialEdgeFlux pos0 pos1 dt b a := by
  dsimp [spatialEdgeFlux]
  rw [← cross_anticomm (pos0 b) (pos0 a), ← cross_anticomm (pos0 b) (pos1 a),
    ← cross_anticomm (pos1 b) (pos0 a), ← cross_anticomm (pos1 b) (pos1 a)]
  ext k; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma init_integratedPrismNormal_eq_sum_spatialEdgeFlux {ι : Type*}
    (pos0 pos1 : ι → Fin 3 → ℝ) (dt : ℝ) (f : Fin 3 → ι) :
    Fin.init (integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt) =
      spatialEdgeFlux pos0 pos1 dt (f 0) (f 1) + spatialEdgeFlux pos0 pos1 dt (f 1) (f 2)
        + spatialEdgeFlux pos0 pos1 dt (f 2) (f 0) := by
  have hsub (u₀ u₁ v₀ v₂ : Fin 3 → ℝ) : crossProduct (u₁ - u₀) (v₂ - v₀) =
      crossProduct u₁ v₂ - crossProduct u₁ v₀ - crossProduct u₀ v₂ + crossProduct u₀ v₀ := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  rw [init_integratedPrismNormal]; dsimp [spatialEdgeFlux, Function.comp_def]
  simp only [hsub, cross_self]
  rw [← cross_anticomm (pos0 (f 0)) (pos0 (f 1)), ← cross_anticomm (pos0 (f 2)) (pos0 (f 0)),
    ← cross_anticomm (pos1 (f 0)) (pos1 (f 1)), ← cross_anticomm (pos1 (f 2)) (pos1 (f 0)),
    ← cross_anticomm (pos1 (f 0)) (pos0 (f 1)), ← cross_anticomm (pos0 (f 0)) (pos1 (f 1)),
    ← cross_anticomm (pos1 (f 2)) (pos0 (f 0)), ← cross_anticomm (pos0 (f 2)) (pos1 (f 0)),
    ← cross_anticomm (pos1 (f 0)) (pos0 (f 0))]
  ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply,
    smul_eq_mul]; ring

/-- **Spatial GCL Closure Theorem**: on any closed oriented triangulated surface
`IsClosedTriSurface faces`, the spatial components of `integratedPrismNormal` sum to zero. -/
theorem sum_init_integratedPrismNormal_eq_zero {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (pos0 pos1 : ι → Fin 3 → ℝ) (dt : ℝ) :
    (faces.map fun f ↦ Fin.init (integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt)).sum = 0 := by
  simp_rw [init_integratedPrismNormal_eq_sum_spatialEdgeFlux]
  exact sum_skewEdge_eq_zero_of_isClosedTriSurface hclosed (spatialEdgeFlux pos0 pos1 dt)
    (spatialEdgeFlux_skew pos0 pos1 dt)

private noncomputable def temporalEdgeFlux {ι : Type*} (pos0 pos1 : ι → Fin 3 → ℝ)
    (a b : ι) : ℝ := integratedPrismNormal ![0, pos0 a, pos0 b] ![0, pos1 a, pos1 b] 0 3
private lemma temporalEdgeFlux_skew {ι : Type*} (pos0 pos1 : ι → Fin 3 → ℝ) (a b : ι) :
    temporalEdgeFlux pos0 pos1 a b = -temporalEdgeFlux pos0 pos1 b a := by
  simp only [temporalEdgeFlux, integratedPrismNormal_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_zero, zero_add, cross_apply, dotProduct,
    Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma integratedPrismNormal_three_add_vol_diff_eq_sum_temporalEdgeFlux {ι : Type*}
    (pos0 pos1 : ι → Fin 3 → ℝ) (dt : ℝ) (f : Fin 3 → ι) :
    integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt 3
      + (signedTriOriginVol (pos1 ∘ f) - signedTriOriginVol (pos0 ∘ f)) =
      temporalEdgeFlux pos0 pos1 (f 0) (f 1) + temporalEdgeFlux pos0 pos1 (f 1) (f 2)
        + temporalEdgeFlux pos0 pos1 (f 2) (f 0) := by
  simp only [integratedPrismNormal_three, signedTriOriginVol_def, temporalEdgeFlux,
    Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
    zero_add, det3_of_fn, cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Temporal GCL Closure Theorem (Exact Discrete Reynolds Transport)**: on any closed oriented
triangulated surface `IsClosedTriSurface faces`, the temporal prism-normal components plus the net
change in enclosed signed volume sum to exact zero. -/
theorem sum_integratedPrismNormal_three_add_vol_diff_eq_zero {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (pos0 pos1 : ι → Fin 3 → ℝ) (dt : ℝ) :
    (faces.map fun f ↦ integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt 3).sum
      + ((faces.map fun f ↦ signedTriOriginVol (pos1 ∘ f)).sum
          - (faces.map fun f ↦ signedTriOriginVol (pos0 ∘ f)).sum) = 0 := by
  have hcomb : (faces.map fun f ↦ integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt 3).sum
      + ((faces.map fun f ↦ signedTriOriginVol (pos1 ∘ f)).sum
          - (faces.map fun f ↦ signedTriOriginVol (pos0 ∘ f)).sum) =
      (faces.map fun f ↦ integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt 3
        + (signedTriOriginVol (pos1 ∘ f) - signedTriOriginVol (pos0 ∘ f))).sum := by
    clear hclosed; induction faces with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; linarith
  rw [hcomb]; simp_rw [integratedPrismNormal_three_add_vol_diff_eq_sum_temporalEdgeFlux]
  exact sum_skewEdge_eq_zero_of_isClosedTriSurface hclosed (temporalEdgeFlux pos0 pos1)
    (temporalEdgeFlux_skew pos0 pos1)

/-- **Full 4D GCL Normal-Closure Theorem for Closed Oriented Moving Surfaces**:
summing `integratedPrismNormal` over all lateral prisms together with bottom cap `(0, -V₀)` and
top cap `(0, V₁)` gives exact `0 : Fin 4 → ℝ`. -/
theorem sum_integratedPrismNormal_closed_surface_eq_zero {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (pos0 pos1 : ι → Fin 3 → ℝ) (dt : ℝ) :
    (faces.map fun f ↦ integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt).sum
      + spaceTimeVec 0 (-(faces.map fun f ↦ signedTriOriginVol (pos0 ∘ f)).sum)
      + spaceTimeVec 0 ((faces.map fun f ↦ signedTriOriginVol (pos1 ∘ f)).sum) = 0 := by
  have hval {n : ℕ} (l : List (Fin n → ℝ)) (j : Fin n) : l.sum j = (l.map fun v ↦ v j).sum := by
    induction l with | nil => simp | cons _ _ ih => simp [ih]
  ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
    rw [hlast, Pi.add_apply, Pi.add_apply, Pi.zero_apply, hval,
      List.map_map (g := fun v : Fin 4 → ℝ ↦ v 3), spaceTimeVec_three, spaceTimeVec_three]
    have ht := sum_integratedPrismNormal_three_add_vol_diff_eq_zero hclosed pos0 pos1 dt
    have hc : ((fun v : Fin 4 → ℝ ↦ v 3) ∘ fun f ↦ integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt)
        = fun f ↦ integratedPrismNormal (pos0 ∘ f) (pos1 ∘ f) dt 3 := rfl
    rw [hc]; linarith
  · rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, hval,
      List.map_map (g := fun v : Fin 4 → ℝ ↦ v k.castSucc), spaceTimeVec_castSucc,
      spaceTimeVec_castSucc, Pi.zero_apply, add_zero, add_zero]
    have hs := congr_fun (sum_init_integratedPrismNormal_eq_zero hclosed pos0 pos1 dt) k
    rw [hval, List.map_map, Pi.zero_apply] at hs; exact hs

/-- **Moving-Tetrahedron 4D GCL Normal-Closure Theorem**: for any moving tetrahedron `(P, Q)` and
time-step `dt`, summing `integratedPrismNormal` over the four outward-oriented faces plus bottom
normal `Fin.snoc 0 (-signedTetVolume P)` and top normal `Fin.snoc 0 (signedTetVolume Q)` is `0`. -/
theorem moving_tetrahedron_gcl_closure (P Q : Fin 4 → Fin 3 → ℝ) (dt : ℝ) :
    (∑ k : Fin 4, integratedPrismNormal (P ∘ tetFaceVertices k) (Q ∘ tetFaceVertices k) dt)
      + Fin.snoc 0 (-signedTetVolume P) + Fin.snoc 0 (signedTetVolume Q) = 0 := by
  have hclosed :=
    sum_integratedPrismNormal_closed_surface_eq_zero isClosedTriSurface_tetFaces P Q dt
  have hsum_faces :
      ((List.ofFn tetFaceVertices).map fun f ↦ integratedPrismNormal (P ∘ f) (Q ∘ f) dt).sum =
        ∑ k : Fin 4, integratedPrismNormal (P ∘ tetFaceVertices k) (Q ∘ tetFaceVertices k) dt := by
    rw [List.map_ofFn, Fin.sum_ofFn]; rfl
  have hvol (R : Fin 4 → Fin 3 → ℝ) :
      ((List.ofFn tetFaceVertices).map fun f ↦ signedTriOriginVol (R ∘ f)).sum =
        signedTetVolume R := by
    rw [List.map_ofFn, Fin.sum_ofFn]; exact sum_signedTriOriginVol_tetFaceVertices R
  rwa [hsum_faces, hvol P, hvol Q] at hclosed

end GeometricConservationLaw

section NonVacuityWitnesses

/-- Non-vacuity witness: existence of nonzero and zero `integratedPrismNormal` instances. -/
theorem exists_integratedPrismNormal_ne_zero :
    (∃ (A B : Fin 3 → Fin 3 → ℝ) (dt : ℝ), integratedPrismNormal A B dt ≠ 0) ∧
      (∃ (A B : Fin 3 → Fin 3 → ℝ) (dt : ℝ), integratedPrismNormal A B dt = 0) := by
  refine ⟨⟨![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]], ![![0, 0, 1], ![1, 0, 1], ![0, 1, 1]], 1, ?_⟩,
    ⟨0, 0, 0, ?_⟩⟩
  · intro h; have h3 := congr_fun h 3; rw [integratedPrismNormal_three] at h3
    simp [cross_apply, dotProduct, Fin.sum_univ_three] at h3; norm_num at h3
  · ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · change integratedPrismNormal 0 0 0 3 = 0; rw [integratedPrismNormal_three]; simp
    · rw [integratedPrismNormal_def, spaceTimeVec_castSucc]; simp

/-- Non-vacuity witness for `IsClosedTriSurface`: nonempty closed and non-closed surfaces. -/
theorem exists_isClosedTriSurface_and_not :
    (∃ faces : List (Fin 3 → Fin 4), faces ≠ [] ∧ IsClosedTriSurface faces) ∧
      (∃ faces : List (Fin 3 → Fin 4), faces ≠ [] ∧ ¬IsClosedTriSurface faces) := by
  refine ⟨⟨List.ofFn tetFaceVertices, by simp, isClosedTriSurface_tetFaces⟩,
    ⟨[![0, 1, 2]], by simp, ?_⟩⟩
  rw [isClosedTriSurface_iff]; intro h; have h01 := h 0 1; simp at h01

/-- Non-vacuity witness for `moving_tetrahedron_gcl_closure`: an explicit moving tetrahedron with
`signedTetVolume Q = 1 / 3 ≠ 1 / 6 = signedTetVolume P` satisfying exact 4D GCL closure. -/
theorem exists_moving_tetrahedron_gcl_nontrivial :
    ∃ (P Q : Fin 4 → Fin 3 → ℝ),
      signedTetVolume P = 1 / 6 ∧ signedTetVolume Q = 1 / 3 ∧
      signedTetVolume Q ≠ signedTetVolume P ∧
      (∑ k : Fin 4, integratedPrismNormal (P ∘ tetFaceVertices k) (Q ∘ tetFaceVertices k) 1)
        + Fin.snoc 0 (-signedTetVolume P) + Fin.snoc 0 (signedTetVolume Q) = 0 := by
  let P : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  let Q : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 2]]
  have hP : signedTetVolume P = 1 / 6 := by
    rw [signedTetVolume_def, det3_of_fn]; dsimp [P]; norm_num
  have hQ : signedTetVolume Q = 1 / 3 := by
    rw [signedTetVolume_def, det3_of_fn]; dsimp [Q]; norm_num
  exact ⟨P, Q, hP, hQ, by linarith, moving_tetrahedron_gcl_closure P Q 1⟩

end NonVacuityWitnesses

end EuclideanGeometry
