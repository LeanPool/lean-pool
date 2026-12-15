/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian

/-! # The first jet of a three-factor field at a transverse crossing

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–213.
DAG node: `G03_ThreeFactorCornerLinearization`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Hilbert16Target

private theorem three_factor_derivative_at_crossing
    (F w : Fin 3 → MvPolynomial (Fin 2) ℝ) (p z : ℝ × ℝ)
    (i j l : Fin 3) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hi : MvPolynomial.eval ![p.1, p.2] (F i) = 0)
    (hj : MvPolynomial.eval ![p.1, p.2] (F j) = 0) :
    let ev := MvPolynomial.eval ![p.1, p.2]
    let G := fun r ↦ (ev (MvPolynomial.pderiv 0 (F r)), ev (MvPolynomial.pderiv 1 (F r)))
    let X : PolynomialVectorField := fun r ↦
      w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] r +
      w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] r +
      w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] r
    let V := fun z : ℝ × ℝ ↦
      (fieldValue X ![z.1, z.2] 0, fieldValue X ![z.1, z.2] 1)
    fderiv ℝ V p z =
        (ev (w i) * ev (F l) * ((G j).1 * z.1 + (G j).2 * z.2)) •
          (-(G i).2, (G i).1) +
        (ev (w j) * ev (F l) * ((G i).1 * z.1 + (G i).2 * z.2)) •
          (-(G j).2, (G j).1) := by
  dsimp only
  let ev := MvPolynomial.eval ![p.1, p.2]
  let G := fun r ↦ (ev (MvPolynomial.pderiv 0 (F r)), ev (MvPolynomial.pderiv 1 (F r)))
  let X : PolynomialVectorField := fun r ↦
    w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] r +
    w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] r +
    w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] r
  let V := fun z : ℝ × ℝ ↦
    (fieldValue X ![z.1, z.2] 0, fieldValue X ![z.1, z.2] 1)
  change fderiv ℝ V p z = _
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hd := E.hasFDerivAt.comp p
    (((polynomialJacobian X).2.1 ![p.1, p.2]).1.differentiableAt.hasFDerivAt.comp p
      E.symm.hasFDerivAt)
  change HasFDerivAt V _ p at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change ((fderiv ℝ (fieldValue X) ![p.1, p.2] ![z.1, z.2]) 0,
    (fderiv ℝ (fieldValue X) ![p.1, p.2] ![z.1, z.2]) 1) = _
  simp only [((polynomialJacobian X).2.1 ![p.1, p.2]).2.2.1, Fin.sum_univ_two]
  generalize hi' : i = ii at hi hij hli ⊢
  generalize hj' : j = jj at hj hij hlj ⊢
  generalize hl' : l = ll at hli hlj ⊢
  fin_cases ii <;> fin_cases jj <;> fin_cases ll <;> try contradiction
  all_goals
    dsimp at hi hj
    dsimp [G]
    ext <;> simp only [X, MvPolynomial.pderiv_mul,
      map_add, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue] <;>
      simp only [hi, hj, zero_mul, mul_zero, zero_add, add_zero] <;>
      (repeat' rw [map_neg]) <;> ring

private theorem three_factor_zero_at_crossing
    (F w : Fin 3 → MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ)
    (i j : Fin 3) (hij : i ≠ j)
    (hi : MvPolynomial.eval ![p.1, p.2] (F i) = 0)
    (hj : MvPolynomial.eval ![p.1, p.2] (F j) = 0) :
    let X : PolynomialVectorField := fun r ↦
      w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] r +
      w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] r +
      w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] r
    let V := fun z : ℝ × ℝ ↦
      (fieldValue X ![z.1, z.2] 0, fieldValue X ![z.1, z.2] 1)
    V p = 0 := by
  dsimp only
  let X : PolynomialVectorField := fun r ↦
    w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] r +
    w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] r +
    w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] r
  let V := fun z : ℝ × ℝ ↦
    (fieldValue X ![z.1, z.2] 0, fieldValue X ![z.1, z.2] 1)
  change V p = 0
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    dsimp at hi hj
    ext <;> simp only [V, X, fieldValue, map_add, map_mul] <;>
      simp only [hi, hj, zero_mul, mul_zero, add_zero] <;> rfl

/-- At a transverse crossing, fixed factor coordinates diagonalize every choice of weights.
Source: §2.2, lines 205–213. The product rule kills every term containing either vanishing
factor. The two surviving terms give diagonal entries `-cD*w_j,cD*w_i`. The matrix of
factor gradients is inverted by its adjugate divided by its nonzero determinant. If `cD`
is negative, swap its two rows. This also swaps the incoming and outgoing weight indices,
so the coefficient called `a` is always positive. The weights need no sign assumptions. -/
theorem threeFactorCornerLinearization
    (F : Fin 3 → MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ)
    (i j l : Fin 3) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hi : MvPolynomial.eval ![p.1, p.2] (F i) = 0)
    (hj : MvPolynomial.eval ![p.1, p.2] (F j) = 0)
    (hc : MvPolynomial.eval ![p.1, p.2] (F l) ≠ 0)
    (hD : MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (F i)) *
        MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (F j)) -
      MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (F i)) *
        MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (F j)) ≠ 0) :
    ∃ (incoming outgoing : Fin 3) (a : ℝ) (P : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      incoming ≠ outgoing ∧ 0 < a ∧
      ∀ w : Fin 3 → MvPolynomial (Fin 2) ℝ,
        let X : PolynomialVectorField := fun r ↦
          w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] r +
          w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] r +
          w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] r
        let V := fun z : ℝ × ℝ ↦
          (fieldValue X ![z.1, z.2] 0, fieldValue X ![z.1, z.2] 1)
        V p = 0 ∧ ∀ z : ℝ × ℝ, P (fderiv ℝ V p z) =
          (-a * MvPolynomial.eval ![p.1, p.2] (w incoming) * (P z).1,
            a * MvPolynomial.eval ![p.1, p.2] (w outgoing) * (P z).2) := by
  let ev := MvPolynomial.eval ![p.1, p.2]
  let G := fun r ↦ (ev (MvPolynomial.pderiv 0 (F r)), ev (MvPolynomial.pderiv 1 (F r)))
  let D := (G i).1 * (G j).2 - (G i).2 * (G j).1
  have hDn : D ≠ 0 := hD
  let P₀ : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ ((G i).1 * z.1 + (G i).2 * z.2,
        (G j).1 * z.1 + (G j).2 * z.2)
      invFun := fun z ↦ (((G j).2 * z.1 - (G i).2 * z.2) / D,
        (-(G j).1 * z.1 + (G i).1 * z.2) / D)
      map_add' := by intro x y; ext <;> dsimp <;> ring
      map_smul' := by intro c x; ext <;> dsimp <;> ring
      left_inv := by intro z; ext <;> dsimp <;> field_simp [hDn] <;> dsimp [D] <;> ring
      right_inv := by intro z; ext <;> dsimp <;> field_simp [hDn] <;> dsimp [D] <;> ring }
  let P := P₀.toContinuousLinearEquiv
  have hP (z : ℝ × ℝ) : P z =
      ((G i).1 * z.1 + (G i).2 * z.2, (G j).1 * z.1 + (G j).2 * z.2) := rfl
  have hraw (w : Fin 3 → MvPolynomial (Fin 2) ℝ) :
      let X : PolynomialVectorField := fun r ↦
        w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] r +
        w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] r +
        w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] r
      let V := fun z : ℝ × ℝ ↦
        (fieldValue X ![z.1, z.2] 0, fieldValue X ![z.1, z.2] 1)
      V p = 0 ∧ ∀ z : ℝ × ℝ, P (fderiv ℝ V p z) =
        (-(ev (F l) * D) * ev (w j) * (P z).1,
          (ev (F l) * D) * ev (w i) * (P z).2) := by
    dsimp only
    let X : PolynomialVectorField := fun r ↦
      w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] r +
      w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] r +
      w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] r
    let V := fun z : ℝ × ℝ ↦
      (fieldValue X ![z.1, z.2] 0, fieldValue X ![z.1, z.2] 1)
    change V p = 0 ∧ ∀ z, P (fderiv ℝ V p z) = _
    have hder (z : ℝ × ℝ) := three_factor_derivative_at_crossing F w p z i j l hij hli hlj hi hj
    constructor
    · exact three_factor_zero_at_crossing F w p i j hij hi hj
    · intro z
      rw [hder, hP, hP]
      ext <;> dsimp [D] <;> ring
  have ha : ev (F l) * D ≠ 0 := mul_ne_zero hc hD
  rcases lt_or_gt_of_ne ha with ha | ha
  · let Q := P.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    refine ⟨i, j, -(ev (F l) * D), Q, hij, neg_pos.mpr ha, ?_⟩
    intro w
    obtain ⟨hz, hd⟩ := hraw w
    refine ⟨hz, ?_⟩
    intro z
    have h := congrArg Prod.swap (hd z)
    simpa [Q, neg_mul, mul_neg] using h
  · exact ⟨j, i, ev (F l) * D, P, hij.symm, ha, hraw⟩

end Hilbert16
