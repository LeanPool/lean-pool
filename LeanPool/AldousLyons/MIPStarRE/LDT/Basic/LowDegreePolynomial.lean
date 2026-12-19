/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import LeanPool.AldousLyons.MIPStarRE.LDT.Basic.LinePolynomials
public import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Low-individual-degree polynomials for the low individual degree test

Multivariate low-degree polynomial objects and their restrictions.
-/

@[expose] public section

namespace MIPStarRE.LDT

/-- Global low-individual-degree polynomial outcomes. -/
structure Polynomial (params : Parameters) [FieldModel params.q] where
  /-- The polynomial in the ambient coordinates. -/
  poly : PolynomialModel params
  lowIndividualDegree : ∀ i, MvPolynomial.degreeOf i poly ≤ params.d

/-- Renaming a polynomial along the old-coordinate inclusion does not introduce
the appended last coordinate. -/
theorem degreeOf_rename_embedCoord_lastCoord (params : Parameters) [FieldModel params.q]
    (p : PolynomialModel params) :
    MvPolynomial.degreeOf (lastCoord params)
      (MvPolynomial.rename (embedCoord params) p : PolynomialModel params.next) = 0 := by
  change MvPolynomial.degreeOf (lastCoord params)
    (MvPolynomial.rename (embedCoord params) p :
      MvPolynomial (Fin params.next.m) (Scalar params)) = 0
  rw [MvPolynomial.degreeOf, MvPolynomial.degrees_rename_of_injective
    (R := Scalar params) (embedCoord_injective params)]
  simp only [Multiset.count_eq_zero, Multiset.mem_map]
  rintro ⟨b, _, hb⟩
  exact embedCoord_ne_lastCoord params b hb

namespace Polynomial

/-- Evaluation of the stored multivariate polynomial on a coded point. -/
noncomputable def toFun {params : Parameters} [FieldModel params.q] (g : Polynomial params) :
    Point params → Fq params :=
  evalPolynomialModel params g.poly

noncomputable instance {params : Parameters} [FieldModel params.q] :
    CoeFun (Polynomial params) (fun _ => Point params → Fq params) :=
  ⟨Polynomial.toFun⟩

/-- The stored polynomial indeed certifies low individual degree. -/
theorem hasLowIndividualDegree {params : Parameters} [FieldModel params.q]
    (g : Polynomial params) :
    HasLowIndividualDegree params g := by
  refine ⟨g.poly, g.lowIndividualDegree, ?_⟩
  funext u
  rfl

/-- The constant polynomial with value `a`. -/
noncomputable def const (params : Parameters) [FieldModel params.q] (a : Fq params) :
    Polynomial params where
  poly := MvPolynomial.C (decodeScalar a)
  lowIndividualDegree := fun i => (MvPolynomial.degreeOf_C _ i).trans_le (Nat.zero_le _)

noncomputable instance {params : Parameters} [FieldModel params.q] :
    Inhabited (Polynomial params) :=
  ⟨const params default⟩

/-- The constant polynomial evaluates to its prescribed value. -/
@[simp] theorem const_apply (params : Parameters) [FieldModel params.q]
    (a : Fq params) (u : Point params) :
    const params a u = a := by
  simp [const, Polynomial.toFun, evalPolynomialModel]

/-- The total degree of a low-individual-degree polynomial is bounded by
`m * d`. -/
theorem totalDegree_le_mul_degree (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) :
    g.poly.totalDegree ≤ params.m * params.d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le ?_
  intro s hs
  calc
    s.sum (fun _ e => e) = ∑ i : Fin params.m, s i := by
      rw [Finsupp.sum_fintype]
      intro i
      rfl
    _ ≤ ∑ _i : Fin params.m, params.d := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact (MvPolynomial.degreeOf_le_iff.mp (g.lowIndividualDegree i)) s hs
    _ = params.m * params.d := by
      simp [Fintype.card_fin]

/-- A low-individual-degree polynomial with degree bound `0` is constant. -/
theorem eq_C_coeff_zero_of_degree_zero (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (hd : params.d = 0) :
    g.poly = MvPolynomial.C (g.poly.coeff 0) := by
  exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero ((totalDegree_le_mul_degree params g).trans (by simp [hd])))

/-- A low-individual-degree polynomial with degree bound `0` has the same value
at every two points. -/
theorem apply_eq_apply_of_degree_zero (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (hd : params.d = 0) (u v : Point params) :
    g u = g v := by
  unfold Polynomial.toFun evalPolynomialModel
  rw [eq_C_coeff_zero_of_degree_zero params g hd]
  simp

/-- Renaming a low-degree polynomial along the coordinate embedding preserves the
low-individual-degree bound in `m + 1` variables. -/
theorem degreeOf_rename_embedCoord_le (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (i : Fin params.next.m) :
    MvPolynomial.degreeOf i
      (MvPolynomial.rename (embedCoord params) g.poly : PolynomialModel params.next) ≤
      params.d := by
  change MvPolynomial.degreeOf i
    (MvPolynomial.rename (embedCoord params) g.poly :
      MvPolynomial (Fin params.next.m) (Scalar params)) ≤ params.d
  have hinj : Function.Injective (embedCoord params) := embedCoord_injective params
  by_cases h : i.val < params.m
  · -- i is in the range of embedCoord: transfer the degree bound
    have hi : embedCoord params ⟨i.val, h⟩ = i := by
      ext; simp [embedCoord]
    rw [← hi, MvPolynomial.degreeOf_rename_of_injective (R := Scalar params) hinj]
    exact g.lowIndividualDegree _
  · -- i is not in range: degreeOf = 0
    have hi_last : i = lastCoord params := by
      apply Fin.ext
      have hle : params.m ≤ i.val := Nat.le_of_not_gt h
      have hlt : i.val < params.m + 1 := by
        simpa [Parameters.next] using i.isLt
      exact le_antisymm (Nat.le_of_lt_succ hlt) hle
    rw [hi_last, degreeOf_rename_embedCoord_lastCoord]
    omega

/-- Extend a global polynomial to the slice at height `x` by ignoring the new variable. -/
noncomputable def appendAtHeight (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (_x : Fq params) : Polynomial params.next where
  poly := MvPolynomial.rename (embedCoord params) g.poly
  lowIndividualDegree := degreeOf_rename_embedCoord_le params g

/-- Evaluating an old polynomial after appending a new coordinate ignores the
appended coordinate. -/
@[simp] theorem appendAtHeight_apply_appendPoint
    (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (x : Fq params) (u : Point params) (y : Fq params) :
    appendAtHeight params g x (appendPoint params u y) = g u := by
  change encodeScalar (params := params)
      (MvPolynomial.eval (decodePoint (appendPoint params u y))
        (MvPolynomial.rename (embedCoord params) g.poly)) =
    encodeScalar (params := params) (MvPolynomial.eval (decodePoint u) g.poly)
  rw [MvPolynomial.eval_rename (R := Scalar params)]
  have hcoords :
      decodePoint (appendPoint params u y) ∘ embedCoord params = decodePoint u := by
    funext i
    simp [decodePoint, appendPoint, embedCoord]
    rfl
  rw [hcoords]

/-- Coordinate map for restricting a polynomial in `m+1` variables to the slice `X_m = x`. -/
noncomputable def restrictAtHeightCoordinateMap (params : Parameters) [FieldModel params.q]
    (x : Fq params) :
    Fin params.next.m → PolynomialModel params :=
  fun i =>
    if h : i.val < params.m then
      MvPolynomial.X ⟨i.val, h⟩
    else
      MvPolynomial.C (decodeScalar x)

private theorem degreeOf_restrictAtHeightCoordinateMap_le
    (params : Parameters) [FieldModel params.q] (x : Fq params)
    (i : Fin params.m) (j : Fin params.next.m) :
    MvPolynomial.degreeOf i (restrictAtHeightCoordinateMap params x j) ≤
      if j = embedCoord params i then 1 else 0 := by
  classical
  by_cases hji : j = embedCoord params i
  · subst hji
    rcases subsingleton_or_nontrivial (Scalar params) with hsub | hnontriv
    · let := hsub
      have hX : (MvPolynomial.X i : PolynomialModel params) = 0 := Subsingleton.elim _ _
      simp [restrictAtHeightCoordinateMap, embedCoord, hX]
    · let := hnontriv
      simp [restrictAtHeightCoordinateMap, embedCoord]
  · by_cases hj : j.val < params.m
    · have hne : (⟨j.val, hj⟩ : Fin params.m) ≠ i := by
        intro h
        apply hji
        ext
        simpa [embedCoord] using congrArg Fin.val h
      rcases subsingleton_or_nontrivial (Scalar params) with hsub | hnontriv
      · let := hsub
        have hX : (MvPolynomial.X ⟨j.val, hj⟩ : PolynomialModel params) = 0 := Subsingleton.elim _ _
        simp [restrictAtHeightCoordinateMap, hj, hji, hX]
      · let := hnontriv
        have hne' : i ≠ ⟨j.val, hj⟩ := by
          simpa [eq_comm] using hne
        rw [restrictAtHeightCoordinateMap, dite_eq_left hj, MvPolynomial.degreeOf_X]
        simp [hne', hji]
    · simp [restrictAtHeightCoordinateMap, hj, MvPolynomial.degreeOf_C, hji]

/-- Restricting a polynomial to a coordinate slice via `eval₂Hom` preserves the
low-individual-degree bound: each variable's degree stays at most `d`. -/
theorem degreeOf_eval₂Hom_restrictAtHeightCoordinateMap_le
    (params : Parameters) [FieldModel params.q]
    (g : Polynomial params.next) (x : Fq params) (i : Fin params.m) :
    MvPolynomial.degreeOf i
      (MvPolynomial.eval₂Hom MvPolynomial.C (restrictAtHeightCoordinateMap params x) g.poly) ≤
      params.d := by
    classical
    let p : MvPolynomial (Fin params.next.m) (Scalar params) := g.poly
    change MvPolynomial.degreeOf i
      (MvPolynomial.eval₂Hom MvPolynomial.C (restrictAtHeightCoordinateMap params x) p) ≤ params.d
    rw [p.as_sum]
    rw [map_sum
      (g := MvPolynomial.eval₂Hom MvPolynomial.C (restrictAtHeightCoordinateMap params x))
      (s := p.support)
      (f := fun n => (MvPolynomial.monomial n) (p.coeff n))]
    calc
      MvPolynomial.degreeOf i
          (∑ n ∈ p.support,
            MvPolynomial.eval₂Hom MvPolynomial.C (restrictAtHeightCoordinateMap params x)
              (MvPolynomial.monomial n (p.coeff n))) ≤
          p.support.sup fun n =>
            MvPolynomial.degreeOf i
              (MvPolynomial.eval₂Hom MvPolynomial.C (restrictAtHeightCoordinateMap params x)
                (MvPolynomial.monomial n (p.coeff n))) :=
        MvPolynomial.degreeOf_sum_le i _ _
      _ ≤ params.d := by
        apply Finset.sup_le
        intro n hn
        rw [MvPolynomial.eval₂Hom_monomial]
        calc
          MvPolynomial.degreeOf i
              ((MvPolynomial.C (p.coeff n) : PolynomialModel params) *
                ∏ j ∈ n.support, restrictAtHeightCoordinateMap params x j ^ n j) ≤
              MvPolynomial.degreeOf i (MvPolynomial.C (p.coeff n)) +
                MvPolynomial.degreeOf i
                  (∏ j ∈ n.support, restrictAtHeightCoordinateMap params x j ^ n j) :=
            MvPolynomial.degreeOf_mul_le i _ _
          _ ≤ 0 +
                MvPolynomial.degreeOf i
                  (∏ j ∈ n.support, restrictAtHeightCoordinateMap params x j ^ n j) := by
            gcongr
            exact (MvPolynomial.degreeOf_C (g.poly.coeff n) i).le
          _ =
                MvPolynomial.degreeOf i
                  (∏ j ∈ n.support, restrictAtHeightCoordinateMap params x j ^ n j) := by
            simp
          _ ≤ ∑ j ∈ n.support,
                MvPolynomial.degreeOf i (restrictAtHeightCoordinateMap params x j ^ n j) :=
            MvPolynomial.degreeOf_prod_le i _ _
          _ ≤ ∑ j ∈ n.support, if j = embedCoord params i then n j else 0 := by
            apply Finset.sum_le_sum
            intro j hj
            calc
              MvPolynomial.degreeOf i (restrictAtHeightCoordinateMap params x j ^ n j) ≤
                  n j * MvPolynomial.degreeOf i (restrictAtHeightCoordinateMap params x j) :=
                MvPolynomial.degreeOf_pow_le i _ _
              _ ≤ n j * (if j = embedCoord params i then 1 else 0) := by
                exact Nat.mul_le_mul_left _ (degreeOf_restrictAtHeightCoordinateMap_le params x i j)
              _ = if j = embedCoord params i then n j else 0 := by
                split_ifs <;> simp
          _ = n (embedCoord params i) := by
            by_cases hmem : embedCoord params i ∈ n.support
            · rw [Finset.sum_eq_single (embedCoord params i)]
              · simp
              · intro j hj hne
                simp [hne]
              · intro hnot
                contradiction
            · rw [Finset.sum_eq_zero]
              · rw [Finsupp.notMem_support_iff.mp hmem]
              · intro j hj
                by_cases h : j = embedCoord params i
                · exact (hmem (h ▸ hj)).elim
                · simp [h]
          _ ≤ params.d := by
            exact
              (MvPolynomial.degreeOf_le_iff.mp
                (g.lowIndividualDegree (embedCoord params i))) n hn

/-- Restrict a global polynomial in `m + 1` variables to the slice at height `x`. -/
noncomputable def restrictAtHeight (params : Parameters) [FieldModel params.q]
    (g : Polynomial params.next) (x : Fq params) : Polynomial params where
  poly := MvPolynomial.eval₂Hom MvPolynomial.C (restrictAtHeightCoordinateMap params x) g.poly
  lowIndividualDegree := degreeOf_eval₂Hom_restrictAtHeightCoordinateMap_le params g x

/-- Coordinate polynomial for restricting to an axis-parallel affine line. -/
noncomputable def axisCoordinatePolynomial (params : Parameters) [FieldModel params.q]
    (ℓ : AxisParallelLine params) :
    Fin params.m → LinePolynomialModel params :=
  fun i =>
    if i = ℓ.direction then
      _root_.Polynomial.C (decodeScalar (ℓ.base i)) + _root_.Polynomial.X
    else
      _root_.Polynomial.C (decodeScalar (ℓ.base i))

private theorem natDegree_axisCoordinatePolynomial_le (params : Parameters) [FieldModel params.q]
    (ℓ : AxisParallelLine params) (i : Fin params.m) :
    (axisCoordinatePolynomial params ℓ i).natDegree ≤ if i = ℓ.direction then 1 else 0 := by
  classical
  by_cases hi : i = ℓ.direction
  · subst hi
    rcases subsingleton_or_nontrivial (Scalar params) with hsub | hnontriv
    · let := hsub
      have hX : (_root_.Polynomial.X : LinePolynomialModel params) = 0 := Subsingleton.elim _ _
      simp [axisCoordinatePolynomial, hX]
    · let := hnontriv
      simp [axisCoordinatePolynomial, add_comm]
  · simp [axisCoordinatePolynomial, hi, Polynomial.natDegree_C]

/-- Restricting a low-degree polynomial to an axis-parallel line via `eval₂Hom` yields a
univariate polynomial whose natural degree is at most `d`. -/
theorem natDegree_eval₂Hom_axisCoordinatePolynomial_le
    (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (ℓ : AxisParallelLine params) :
    (MvPolynomial.eval₂Hom _root_.Polynomial.C (axisCoordinatePolynomial params ℓ)
      g.poly).natDegree ≤ params.d := by
    classical
    rw [g.poly.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le
      (s := g.poly.support)
      (f := fun n =>
        MvPolynomial.eval₂Hom _root_.Polynomial.C (axisCoordinatePolynomial params ℓ)
          (MvPolynomial.monomial n (g.poly.coeff n)))
      (n := params.d) ?_
    intro n hn
    rw [MvPolynomial.eval₂Hom_monomial]
    calc
      ((_root_.Polynomial.C (g.poly.coeff n) : LinePolynomialModel params) *
          ∏ j ∈ n.support, axisCoordinatePolynomial params ℓ j ^ n j).natDegree ≤
          (∏ j ∈ n.support, axisCoordinatePolynomial params ℓ j ^ n j).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ ≤ ∑ j ∈ n.support, (axisCoordinatePolynomial params ℓ j ^ n j).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ j ∈ n.support, if j = ℓ.direction then n j else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          (axisCoordinatePolynomial params ℓ j ^ n j).natDegree ≤
              n j * (axisCoordinatePolynomial params ℓ j).natDegree :=
            Polynomial.natDegree_pow_le
          _ ≤ n j * (if j = ℓ.direction then 1 else 0) := by
            exact Nat.mul_le_mul_left _ (natDegree_axisCoordinatePolynomial_le params ℓ j)
          _ = if j = ℓ.direction then n j else 0 := by
            split_ifs <;> simp
      _ = n ℓ.direction := by
        by_cases hmem : ℓ.direction ∈ n.support
        · rw [Finset.sum_eq_single ℓ.direction]
          · simp
          · intro j hj hne
            simp [hne]
          · intro hnot
            contradiction
        · rw [Finset.sum_eq_zero]
          · rw [Finsupp.notMem_support_iff.mp hmem]
          · intro j hj
            by_cases h : j = ℓ.direction
            · exact (hmem (h ▸ hj)).elim
            · simp [h]
      _ ≤ params.d := by
        exact (MvPolynomial.degreeOf_le_iff.mp (g.lowIndividualDegree ℓ.direction)) n hn

/-- Restrict a global polynomial to an axis-parallel line. -/
noncomputable def restrictToAxisParallelLine (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (ℓ : AxisParallelLine params) : AxisLinePolynomial params where
  poly := MvPolynomial.eval₂Hom _root_.Polynomial.C (axisCoordinatePolynomial params ℓ) g.poly
  degreeBounded := natDegree_eval₂Hom_axisCoordinatePolynomial_le params g ℓ

/-- Evaluating an axis-parallel restriction agrees with evaluating the original
polynomial at the corresponding point on the line. -/
@[simp] theorem restrictToAxisParallelLine_apply
    (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (ℓ : AxisParallelLine params) (t : Fq params) :
    restrictToAxisParallelLine params g ℓ t = g (ℓ.pointAt t) := by
  unfold restrictToAxisParallelLine Polynomial.toFun AxisLinePolynomial.toFun
    evalLinePolynomialModel evalPolynomialModel
  change encodeScalar
      (Polynomial.eval (decodeScalar t)
        (MvPolynomial.eval₂ Polynomial.C
          (axisCoordinatePolynomial params ℓ) g.poly)) = _
  rw [MvPolynomial.polynomial_eval_eval₂]
  change encodeScalar
      (MvPolynomial.eval₂
        ((Polynomial.evalRingHom (decodeScalar t)).comp Polynomial.C)
        (fun s => Polynomial.eval (decodeScalar t)
          (axisCoordinatePolynomial params ℓ s)) g.poly) =
    encodeScalar (MvPolynomial.eval₂ (RingHom.id _) (decodePoint (ℓ.pointAt t)) g.poly)
  have hcoeff :
      ((Polynomial.evalRingHom (decodeScalar t)).comp Polynomial.C) =
        RingHom.id _ := by
    ext a
    simp
  rw [hcoeff]
  have hvars :
      (fun s => Polynomial.eval (decodeScalar t)
        (axisCoordinatePolynomial params ℓ s)) =
        decodePoint (ℓ.pointAt t) := by
    funext i
    by_cases h : i = ℓ.direction
    · subst h
      simp [axisCoordinatePolynomial, AxisParallelLine.pointAt, decodePoint, addCoord]
    · simp [axisCoordinatePolynomial, AxisParallelLine.pointAt, decodePoint, h]
  rw [hvars]

/-- Coordinate polynomial for restricting to a diagonal affine line. -/
noncomputable def diagonalCoordinatePolynomial (params : Parameters) [FieldModel params.q]
    (ℓ : DiagonalLine params) :
    Fin params.m → LinePolynomialModel params :=
  fun i =>
    _root_.Polynomial.C (decodeScalar (ℓ.base i)) +
      _root_.Polynomial.C (decodeScalar (ℓ.direction i)) * _root_.Polynomial.X

private theorem natDegree_diagonalCoordinatePolynomial_le (params : Parameters)
    [FieldModel params.q]
    (ℓ : DiagonalLine params) (i : Fin params.m) :
    (diagonalCoordinatePolynomial params ℓ i).natDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial (Scalar params) with hsub | hnontriv
  · let := hsub
    have hX : (_root_.Polynomial.X : LinePolynomialModel params) = 0 := Subsingleton.elim _ _
    simp [diagonalCoordinatePolynomial, hX]
  · let := hnontriv
    calc
      (diagonalCoordinatePolynomial params ℓ i).natDegree ≤
          max (_root_.Polynomial.C (decodeScalar (ℓ.base i))).natDegree
            ((_root_.Polynomial.C (decodeScalar (ℓ.direction i)) *
              _root_.Polynomial.X).natDegree) :=
        Polynomial.natDegree_add_le _ _
      _ ≤ max 0 1 := by
        gcongr
        · exact (Polynomial.natDegree_C _).le
        · exact
            (Polynomial.natDegree_C_mul_le
              _ (_root_.Polynomial.X : LinePolynomialModel params)).trans
            Polynomial.natDegree_X.le
      _ = 1 := by simp

/-- Restricting a low-degree polynomial to a diagonal line via `eval₂Hom` yields a
univariate polynomial whose natural degree is at most `m · d`. -/
theorem natDegree_eval₂Hom_diagonalCoordinatePolynomial_le
    (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (ℓ : DiagonalLine params) :
    (MvPolynomial.eval₂Hom _root_.Polynomial.C (diagonalCoordinatePolynomial params ℓ)
      g.poly).natDegree ≤ params.m * params.d := by
    classical
    rw [g.poly.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le
      (s := g.poly.support)
      (f := fun n =>
        MvPolynomial.eval₂Hom _root_.Polynomial.C (diagonalCoordinatePolynomial params ℓ)
          (MvPolynomial.monomial n (g.poly.coeff n)))
      (n := params.m * params.d) ?_
    intro n hn
    rw [MvPolynomial.eval₂Hom_monomial]
    calc
      ((_root_.Polynomial.C (g.poly.coeff n) : LinePolynomialModel params) *
          ∏ j ∈ n.support, diagonalCoordinatePolynomial params ℓ j ^ n j).natDegree ≤
          (∏ j ∈ n.support, diagonalCoordinatePolynomial params ℓ j ^ n j).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ ≤ ∑ j ∈ n.support, (diagonalCoordinatePolynomial params ℓ j ^ n j).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ j ∈ n.support, n j := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          (diagonalCoordinatePolynomial params ℓ j ^ n j).natDegree ≤
              n j * (diagonalCoordinatePolynomial params ℓ j).natDegree :=
            Polynomial.natDegree_pow_le
          _ ≤ n j * 1 := by
            exact Nat.mul_le_mul_left _ (natDegree_diagonalCoordinatePolynomial_le params ℓ j)
          _ = n j := by simp
      _ ≤ n.sum fun _ e => e := by
        simp [Finsupp.sum]
      _ ≤ ∑ j : Fin params.m, params.d := by
        simpa [Finsupp.sum_fintype] using
          (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
            (MvPolynomial.degreeOf_le_iff.mp (g.lowIndividualDegree j)) n hn)
      _ = params.m * params.d := by
        simp [Fintype.card_fin]

/-- Restrict a global polynomial to a diagonal line. -/
noncomputable def restrictToDiagonalLine (params : Parameters) [FieldModel params.q]
    (g : Polynomial params) (ℓ : DiagonalLine params) : DiagonalLinePolynomial params where
  poly := MvPolynomial.eval₂Hom _root_.Polynomial.C (diagonalCoordinatePolynomial params ℓ) g.poly
  degreeBounded := natDegree_eval₂Hom_diagonalCoordinatePolynomial_le params g ℓ

end Polynomial


end MIPStarRE.LDT
