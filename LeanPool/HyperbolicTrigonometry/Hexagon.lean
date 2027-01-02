/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.HyperbolicTrigonometry.Hyperboloid
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Right-angled hexagons

A right-angled hexagon of the hyperbolic plane is determined by the lengths of three alternate
sides.

## Main results

* `Hexagon.cosh_side`: the rule of the right-angled hexagon, which gives a side from three alternate
  sides;
* `Hexagon.existsUnique_isometry`: two hexagons with the same three alternate sides correspond to
  each other by a unique isometry.
-/

@[expose] public section

namespace LeanPool.HyperbolicTrigonometry

open Real UpperHalfPlane

/-- A right-angled hexagon of the upper half-plane. The side `i` joins the vertices `i` and `i + 1`,
on the geodesic of equation `bil (n i) (vec z) = 0`; consecutive sides are perpendicular, and the
hexagon is on the positive side of every geodesic. -/
structure Hexagon where
  /-- The vertices. -/
  P : ZMod 6 → ℍ
  /-- The equations of the geodesics which contain the sides. -/
  n : ZMod 6 → V
  /-- The equations are normalised. -/
  norm : ∀ i, bil (n i) (n i) = 2
  /-- The side `i` begins at the vertex `i`. -/
  left : ∀ i, bil (n i) (vec (P i)) = 0
  /-- The side `i` ends at the vertex `i + 1`. -/
  right : ∀ i, bil (n i) (vec (P (i + 1))) = 0
  /-- Consecutive sides are perpendicular. -/
  perp : ∀ i, bil (n i) (n (i + 1)) = 0
  /-- The hexagon is convex. -/
  nonneg : ∀ i j, 0 ≤ bil (n i) (vec (P j))
  /-- The sides are not reduced to a point. -/
  ne : ∀ i, P i ≠ P (i + 1)

/-- A vector is determined by its products with two perpendicular geodesics and their common
point. -/
theorem expand {u v : V} (hu : bil u u = 2) (hv : bil v v = 2) (huv : bil u v = 0) {z : ℍ}
    (h1 : bil u (vec z) = 0) (h2 : bil v (vec z) = 0) (x : V) :
    x = (bil u x / 2) • u + (bil v x / 2) • v - (bil (vec z) x / 2) • vec z := by
  have h3 := (bil_comm v u).trans huv
  have h4 := (bil_comm (vec z) u).trans h1
  have h5 := (bil_comm (vec z) v).trans h2
  have h6 := bil_vec_self z
  have hli : LinearIndependent ℝ ![u, v, vec z] := by
    refine linearIndependent_of_det ?_
    rw [Matrix.det_fin_three]
    simp [hu, hv, huv, h1, h2, h3, h4, h5, h6]
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [V])
  rw [← sub_eq_zero]
  refine eq_zero_of_bil fun y => ?_
  have : bil (x - ((bil u x / 2) • u + (bil v x / 2) • v - (bil (vec z) x / 2) • vec z)) = 0 := by
    refine b.ext fun i => ?_
    rw [LinearMap.zero_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i
    · change bil (x - _) u = 0
      simp [hu, h3, h4, bil_comm x u]
    · change bil (x - _) v = 0
      simp [hv, huv, h5, bil_comm x v]
    · change bil (x - _) (vec z) = 0
      simp [h1, h2, h6, bil_comm x (vec z)]
  rw [this, LinearMap.zero_apply]

namespace Hexagon

variable (H : Hexagon)

/-- The length of the side `i`. -/
noncomputable def side (i : ZMod 6) : ℝ := dist (H.P i) (H.P (i + 1))

theorem side_pos (i : ZMod 6) : 0 < H.side i := dist_pos.2 (H.ne i)

/-- The two sides next to the side `i` lie on geodesics at the distance `side i`, and the vertices
of the side `i` are given by these geodesics. -/
theorem key (i : ZMod 6) : bil (H.n i) (H.n (i + 2)) = -2 * cosh (H.side (i + 1)) ∧
    sinh (H.side (i + 1)) • vec (H.P (i + 1)) =
      -(H.n (i + 2) + cosh (H.side (i + 1)) • H.n i) ∧
    sinh (H.side (i + 1)) • vec (H.P (i + 2)) =
      -(H.n i + cosh (H.side (i + 1)) • H.n (i + 2)) := by
  have e : i + 1 + 1 = i + 2 := by ring
  have hs := H.side_pos (i + 1)
  have hsh := sinh_pos_iff.2 hs
  have p1 := H.perp (i + 1)
  have r1 := H.right (i + 1)
  have hd : bil (vec (H.P (i + 1))) (vec (H.P (i + 2))) = -2 * cosh (H.side (i + 1)) := by
    rw [bil_vec_vec, side, e]
  rw [e] at p1 r1
  generalize H.side (i + 1) = s at *
  have a1 := H.right i
  have b0 := H.nonneg i (i + 2)
  have b1 := H.nonneg (i + 2) (i + 1)
  have l1 := H.left (i + 1)
  have l2 := H.left (i + 2)
  have ex := expand (H.norm i) (H.norm (i + 1)) (H.perp i) a1 l1
  have hP := ex (vec (H.P (i + 2)))
  have hN := ex (H.n (i + 2))
  rw [r1, hd] at hP
  rw [p1, bil_comm (vec _)] at hN
  have nP := bil_vec_self (H.P (i + 2))
  have nN := H.norm (i + 2)
  have o := l2
  rw [hP] at nP o
  nth_rewrite 1 [hN] at o
  rw [hN] at nN
  have c1 := (bil_comm (H.n (i + 1)) (H.n i)).trans (H.perp i)
  have c2 := (bil_comm (vec (H.P (i + 1))) (H.n i)).trans a1
  have c3 := (bil_comm (vec (H.P (i + 1))) (H.n (i + 1))).trans l1
  have c4 := bil_vec_self (H.P (i + 1))
  generalize bil (H.n i) (vec (H.P (i + 2))) = t at *
  generalize bil (H.n (i + 2)) (vec (H.P (i + 1))) = β at *
  generalize bil (H.n i) (H.n (i + 2)) = γ at *
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, H.norm, H.perp, a1, l1, c1, c2, c3, c4] at nP o nN
  have hc := cosh_sq s
  have ht : t = 2 * sinh s := by
    refine (pow_left_inj₀ b0 (by positivity) two_ne_zero).1 ?_
    linear_combination 2 * nP + 4 * hc
  subst ht
  have hγ : γ * sinh s = -β * cosh s := by linear_combination o
  have hβ : β = 2 * sinh s := by
    refine (pow_left_inj₀ b1 (by positivity) two_ne_zero).1 ?_
    linear_combination -(γ * sinh s - β * cosh s) * hγ + 2 * sinh s ^ 2 * nN - β ^ 2 * hc
  subst hβ
  have hγ' : γ = -2 * cosh s :=
    mul_right_cancel₀ hsh.ne' (by linear_combination hγ)
  subst hγ'
  refine ⟨rfl, ?_, ?_⟩
  · rw [hN]
    module
  · rw [hP, hN]
    have h6 : sinh s ^ 2 = cosh s ^ 2 - 1 := by linarith
    linear_combination (norm := module) h6 • H.n i

theorem gram : bil (H.n 0) (H.n 2) = -2 * cosh (H.side 1) ∧
    bil (H.n 2) (H.n 4) = -2 * cosh (H.side 3) ∧ bil (H.n 4) (H.n 0) = -2 * cosh (H.side 5) :=
  ⟨(H.key 0).1, (H.key 2).1, (H.key 4).1⟩

end Hexagon

/-- Three vectors of square `2` whose mutual products are less than `-2` are linearly
independent. -/
theorem linearIndependent_of_cosh {u v w : V} {a b c : ℝ} (hu : bil u u = 2) (hv : bil v v = 2)
    (hw : bil w w = 2) (huv : bil u v = -2 * cosh a) (hvw : bil v w = -2 * cosh b)
    (hwu : bil w u = -2 * cosh c) (ha : 0 < a) : LinearIndependent ℝ ![u, v, w] := by
  refine linearIndependent_of_det ?_
  have h1 := (bil_comm v u).trans huv
  have h2 := (bil_comm w v).trans hvw
  have h3 := (bil_comm u w).trans hwu
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hu, hv,
    hw, huv, hvw, hwu, h1, h2, h3]
  have ha1 := one_lt_cosh.2 ha.ne'
  have hb1 := one_le_cosh b
  have hc1 := one_le_cosh c
  have h4 : 0 < cosh a * cosh b * cosh c := by positivity
  intro h
  nlinarith [sq_nonneg (cosh b), sq_nonneg (cosh c)]

/-- Three linearly independent vectors separate the vectors. -/
theorem eq_of_bil {v : Fin 3 → V} (hv : LinearIndependent ℝ v) {x y : V}
    (h : ∀ i, bil (v i) x = bil (v i) y) : x = y := by
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simp [V])
  rw [← sub_eq_zero]
  refine eq_zero_of_bil fun z => ?_
  have : bil (x - y) = 0 := by
    refine b.ext fun i => ?_
    rw [LinearMap.zero_apply, coe_basisOfLinearIndependentOfCardEqFinrank, bil_comm, map_sub, h,
      sub_self]
  rw [this, LinearMap.zero_apply]

namespace Hexagon

theorem linearIndependent (H : Hexagon) : LinearIndependent ℝ ![H.n 0, H.n 2, H.n 4] :=
  linearIndependent_of_cosh (H.norm 0) (H.norm 2) (H.norm 4) H.gram.1 H.gram.2.1 H.gram.2.2
    (H.side_pos 1)

/-- **The rule of the right-angled hexagon**: three alternate sides determine the others. -/
theorem cosh_side (H : Hexagon) (i : ZMod 6) :
    cosh (H.side (i + 2)) * (sinh (H.side (i + 1)) * sinh (H.side (i + 3))) =
      cosh (H.side (i + 1)) * cosh (H.side (i + 3)) + cosh (H.side (i + 5)) := by
  have e1 : i + 2 + 1 = i + 3 := by ring
  have e2 : i + 2 + 2 = i + 4 := by ring
  have e3 : i + 4 + 1 = i + 5 := by ring
  have e4 : i + 4 + 2 = i := by
    have : (6 : ZMod 6) = 0 := rfl
    linear_combination this
  obtain ⟨a1, -, a2⟩ := H.key i
  obtain ⟨b1, b2, -⟩ := H.key (i + 2)
  obtain ⟨c1, -, -⟩ := H.key (i + 4)
  rw [e1, e2] at b1 b2
  rw [e3, e4] at c1
  have h1 : bil (vec (H.P (i + 2))) (vec (H.P (i + 3))) = -2 * cosh (H.side (i + 2)) := by
    rw [bil_vec_vec, side, e1]
  have h2 : bil (sinh (H.side (i + 1)) • vec (H.P (i + 2)))
      (sinh (H.side (i + 3)) • vec (H.P (i + 3))) =
      bil (-(H.n i + cosh (H.side (i + 1)) • H.n (i + 2)))
        (-(H.n (i + 4) + cosh (H.side (i + 3)) • H.n (i + 2))) := by rw [a2, b2]
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul, h1, a1, b1, H.norm, (bil_comm (H.n i) _).trans c1] at h2
  linear_combination -h2 / 2

/-- The products of the three geodesics with a vertex, in terms of the lengths. -/
theorem vertex_eq {H K : Hexagon} {ε : ℝ} (h1 : H.side 1 = K.side 1) (h3 : H.side 3 = K.side 3)
    (h5 : H.side 5 = K.side 5) (i : ZMod 6) {x : V}
    (hx : ∀ j, j = 0 ∨ j = 2 ∨ j = 4 → bil (K.n j) x = ε * bil (H.n j) (vec (H.P i))) :
    x = ε • vec (K.P i) := by
  obtain ⟨a1, a2, a3⟩ := H.gram
  obtain ⟨b1, b2, b3⟩ := K.gram
  have a1' := (bil_comm (H.n 2) (H.n 0)).trans a1
  have a2' := (bil_comm (H.n 4) (H.n 2)).trans a2
  have a3' := (bil_comm (H.n 0) (H.n 4)).trans a3
  have b1' := (bil_comm (K.n 2) (K.n 0)).trans b1
  have b2' := (bil_comm (K.n 4) (K.n 2)).trans b2
  have b3' := (bil_comm (K.n 0) (K.n 4)).trans b3
  have s1 := (sinh_pos_iff.2 (K.side_pos 1)).ne'
  have s3 := (sinh_pos_iff.2 (K.side_pos 3)).ne'
  have s5 := (sinh_pos_iff.2 (K.side_pos 5)).ne'
  have main : ∀ {s : ℝ}, s ≠ 0 → (∀ j, j = 0 ∨ j = 2 ∨ j = 4 →
      bil (H.n j) (s • vec (H.P i)) = bil (K.n j) (s • vec (K.P i))) → x = ε • vec (K.P i) := by
    intro s hs h
    have h' : ∀ j, j = 0 ∨ j = 2 ∨ j = 4 → bil (K.n j) x = bil (K.n j) (ε • vec (K.P i)) := by
      intro j hj
      have := h j hj
      simp only [map_smul, smul_eq_mul] at this
      rw [hx j hj, mul_left_cancel₀ hs this, map_smul, smul_eq_mul]
    refine eq_of_bil K.linearIndependent fun j => ?_
    fin_cases j
    exacts [h' 0 (by simp), h' 2 (by simp), h' 4 (by simp)]
  have hk : ∀ k : ZMod 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  have n1 : ∀ H : Hexagon, _ := fun H => (H.key 0).2
  have n3 : ∀ H : Hexagon, _ := fun H => (H.key 2).2
  have n5 : ∀ H : Hexagon, _ := fun H => (H.key 4).2
  rcases hk i with rfl | rfl | rfl | rfl | rfl | rfl
  · refine main s5 ?_
    have e1 := (n5 H).2
    have e2 := (n5 K).2
    change sinh (H.side 5) • vec (H.P 0) = -(H.n 4 + cosh (H.side 5) • H.n 0) at e1
    change sinh (K.side 5) • vec (K.P 0) = -(K.n 4 + cosh (K.side 5) • K.n 0) at e2
    rw [h5] at e1
    rw [e1, e2]
    rintro j (rfl | rfl | rfl) <;> simp [*, H.norm, K.norm]
  · refine main s1 ?_
    have e1 := (n1 H).1
    have e2 := (n1 K).1
    change sinh (H.side 1) • vec (H.P 1) = -(H.n 2 + cosh (H.side 1) • H.n 0) at e1
    change sinh (K.side 1) • vec (K.P 1) = -(K.n 2 + cosh (K.side 1) • K.n 0) at e2
    rw [h1] at e1
    rw [e1, e2]
    rintro j (rfl | rfl | rfl) <;> simp [*, H.norm, K.norm]
  · refine main s1 ?_
    have e1 := (n1 H).2
    have e2 := (n1 K).2
    change sinh (H.side 1) • vec (H.P 2) = -(H.n 0 + cosh (H.side 1) • H.n 2) at e1
    change sinh (K.side 1) • vec (K.P 2) = -(K.n 0 + cosh (K.side 1) • K.n 2) at e2
    rw [h1] at e1
    rw [e1, e2]
    rintro j (rfl | rfl | rfl) <;> simp [*, H.norm, K.norm]
  · refine main s3 ?_
    have e1 := (n3 H).1
    have e2 := (n3 K).1
    change sinh (H.side 3) • vec (H.P 3) = -(H.n 4 + cosh (H.side 3) • H.n 2) at e1
    change sinh (K.side 3) • vec (K.P 3) = -(K.n 4 + cosh (K.side 3) • K.n 2) at e2
    rw [h3] at e1
    rw [e1, e2]
    rintro j (rfl | rfl | rfl) <;> simp [*, H.norm, K.norm]
  · refine main s3 ?_
    have e1 := (n3 H).2
    have e2 := (n3 K).2
    change sinh (H.side 3) • vec (H.P 4) = -(H.n 2 + cosh (H.side 3) • H.n 4) at e1
    change sinh (K.side 3) • vec (K.P 4) = -(K.n 2 + cosh (K.side 3) • K.n 4) at e2
    rw [h3] at e1
    rw [e1, e2]
    rintro j (rfl | rfl | rfl) <;> simp [*, H.norm, K.norm]
  · refine main s5 ?_
    have e1 := (n5 H).1
    have e2 := (n5 K).1
    change sinh (H.side 5) • vec (H.P 5) = -(H.n 0 + cosh (H.side 5) • H.n 4) at e1
    change sinh (K.side 5) • vec (K.P 5) = -(K.n 0 + cosh (K.side 5) • K.n 4) at e2
    rw [h5] at e1
    rw [e1, e2]
    rintro j (rfl | rfl | rfl) <;> simp [*, H.norm, K.norm]

/-- **Uniqueness of the right-angled hexagon** with three alternate sides of given lengths. -/
theorem existsUnique_isometry {H K : Hexagon} (h1 : H.side 1 = K.side 1)
    (h3 : H.side 3 = K.side 3) (h5 : H.side 5 = K.side 5) :
    ∃! φ : ℍ ≃ᵢ ℍ, ∀ i, φ (H.P i) = K.P i := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨a1, a2, a3⟩ := H.gram
    obtain ⟨b1, b2, b3⟩ := K.gram
    rw [h1] at a1
    rw [h3] at a2
    rw [h5] at a3
    have hG : ∀ i j, bil (![H.n 0, H.n 2, H.n 4] i) (![H.n 0, H.n 2, H.n 4] j) =
        bil (![K.n 0, K.n 2, K.n 4] i) (![K.n 0, K.n 2, K.n 4] j) := by
      intro i j
      fin_cases i <;> fin_cases j
      exacts [(H.norm _).trans (K.norm _).symm, a1.trans b1.symm,
        (bil_comm _ _).trans (a3.trans (b3.symm.trans (bil_comm _ _))),
        (bil_comm _ _).trans (a1.trans (b1.symm.trans (bil_comm _ _))),
        (H.norm _).trans (K.norm _).symm, a2.trans b2.symm, a3.trans b3.symm,
        (bil_comm _ _).trans (a2.trans (b2.symm.trans (bil_comm _ _))),
        (H.norm _).trans (K.norm _).symm]
    rcases exists_isometry_of_gram H.linearIndependent K.linearIndependent hG with
      ⟨φ, hφ⟩ | ⟨φ, hφ⟩
    · refine ⟨φ, fun i => vec_injective ?_⟩
      refine (vertex_eq (ε := 1) h1 h3 h5 i ?_).trans (one_smul _ _)
      rintro j (rfl | rfl | rfl)
      exacts [(hφ 0 _).trans (one_mul _).symm, (hφ 1 _).trans (one_mul _).symm,
        (hφ 2 _).trans (one_mul _).symm]
    · exfalso
      have h := vertex_eq (ε := -1) h1 h3 h5 0 (x := vec (φ (H.P 0))) (by
        rintro j (rfl | rfl | rfl)
        exacts [(hφ 0 _).trans (neg_one_mul _).symm, (hφ 1 _).trans (neg_one_mul _).symm,
          (hφ 2 _).trans (neg_one_mul _).symm])
      have h2 := bil_vec_vec (φ (H.P 0)) (K.P 0)
      rw [h, map_smul, LinearMap.smul_apply, bil_vec_self, smul_eq_mul] at h2
      linarith [cosh_pos (dist (φ (H.P 0)) (K.P 0))]
  · intro φ ψ hφ hψ
    refine IsometryEquiv.ext fun z => vec_injective (eq_of_bil K.linearIndependent ?_)
    have hP : ∀ i, bil (vec (K.P i)) (vec (φ z)) = bil (vec (K.P i)) (vec (ψ z)) := fun i => by
      rw [bil_vec_vec, bil_vec_vec]
      nth_rewrite 1 [← hφ i]
      rw [← hψ i, φ.dist_eq, ψ.dist_eq]
    have hn : ∀ i, bil (K.n i) (vec (φ z)) = bil (K.n i) (vec (ψ z)) ∧
        bil (K.n (i + 2)) (vec (φ z)) = bil (K.n (i + 2)) (vec (ψ z)) := by
      intro i
      obtain ⟨-, k1, k2⟩ := K.key i
      have hs := sinh_pos_iff.2 (K.side_pos (i + 1))
      have hc := cosh_sq (K.side (i + 1))
      have e : ∀ x, sinh (K.side (i + 1)) * bil (vec (K.P (i + 1))) x =
            -(bil (K.n (i + 2)) x + cosh (K.side (i + 1)) * bil (K.n i) x) ∧
          sinh (K.side (i + 1)) * bil (vec (K.P (i + 2))) x =
            -(bil (K.n i) x + cosh (K.side (i + 1)) * bil (K.n (i + 2)) x) := fun x =>
        ⟨by simpa using congrArg (fun u => bil u x) k1,
          by simpa using congrArg (fun u => bil u x) k2⟩
      obtain ⟨p1, p2⟩ := e (vec (φ z))
      obtain ⟨q1, q2⟩ := e (vec (ψ z))
      rw [hP] at p1 p2
      have hs2 : sinh (K.side (i + 1)) ^ 2 ≠ 0 := by positivity
      constructor <;> refine mul_left_cancel₀ hs2 ?_
      · generalize sinh (K.side (i + 1)) = s at *
        generalize cosh (K.side (i + 1)) = c at *
        linear_combination c * (p1 - q1) - (p2 - q2) - (bil (K.n i) (vec (φ z)) -
          bil (K.n i) (vec (ψ z))) * hc
      · generalize sinh (K.side (i + 1)) = s at *
        generalize cosh (K.side (i + 1)) = c at *
        linear_combination c * (p2 - q2) - (p1 - q1) - (bil (K.n (i + 2)) (vec (φ z)) -
          bil (K.n (i + 2)) (vec (ψ z))) * hc
    intro j
    fin_cases j
    exacts [(hn 0).1, (hn 0).2, (hn 2).2]

end Hexagon

end LeanPool.HyperbolicTrigonometry
