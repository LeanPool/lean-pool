/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.ExpansionHypercubeGraph.Theorems.Foundations

/-!
# Section 7 hypercube graph: matrix-realization theorems

Translating the squared-difference expectation of the hypercube graph
operators into the `ev`-based inner-product language of the matrix
realization model.

## References

- `references/ldt-paper/expansion.tex`
- `blueprint/src/chapter/ch05_expansion.tex`
-/

@[expose] public section

namespace MIPStarRE.LDT.ExpansionHypercubeGraph

open MIPStarRE.LDT
open MIPStarRE.LDT.MakingMeasurementsProjective
open scoped BigOperators MatrixOrder Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix correlation term is symmetric under swapping the two points. -/
lemma corr_symm (params : Parameters) (model : MatrixOperatorFamilyRealization params)
    (u v : Point params) :
    ev (matrixModelState model) ((model.family v)ᴴ * model.family u) =
      ev (matrixModelState model) ((model.family u)ᴴ * model.family v) := by
  simpa [matrixModelState] using
    (ev_conjTranspose (ψ := matrixModelState model) (((model.family v)ᴴ) * model.family u)).symm

/-- Expand the matrix squared-difference expectation into diagonal and correlation terms. -/
lemma sqdiff_eq_corr (params : Parameters) (model : MatrixOperatorFamilyRealization params)
    (u v : Point params) :
    matrixSquaredDifferenceExpectation model.state (model.family u) (model.family v) =
      ev (matrixModelState model) ((model.family u)ᴴ * model.family u) +
        ev (matrixModelState model) ((model.family v)ᴴ * model.family v) -
        ev (matrixModelState model) ((model.family u)ᴴ * model.family v) -
        ev (matrixModelState model) ((model.family v)ᴴ * model.family u) := by
  change ev (matrixModelState model)
      (((model.family u - model.family v)ᴴ) * (model.family u - model.family v)) = _
  have hexpand :
      (((model.family u - model.family v)ᴴ) * (model.family u - model.family v)) =
        (model.family u)ᴴ * model.family u + (model.family v)ᴴ * model.family v -
          (model.family u)ᴴ * model.family v - (model.family v)ᴴ * model.family u := by
    simp [mul_add, add_mul, sub_eq_add_neg]
    abel
  rw [hexpand, ev_sub, ev_sub, ev_add]

private lemma orthogonalModeProjector_re_sum (params : Parameters)
    (z : Point params → Point params → ℂ) :
    Complex.re (∑ u, ∑ v, orthogonalModeProjectorMatrix params u v * z u v) =
      ∑ u, Complex.re (z u u) -
        (hypercubeVertexCount params : Error)⁻¹ * ∑ u, ∑ v, Complex.re (z u v) := by
  have hdiag :
      ∑ u, ∑ v, Complex.re (((if u = v then (1 : ℂ) else 0) * z u v)) =
        ∑ u, Complex.re (z u u) := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    calc
      ∑ v, Complex.re (((if u = v then (1 : ℂ) else 0) * z u v))
        = ∑ v, if u = v then Complex.re (z u v) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            by_cases huv : u = v <;> simp [huv]
        _ = Complex.re (z u u) := by
              rw [Finset.sum_ite_eq]
              simp
  have hconst :
      ∑ u, ∑ v, Complex.re (((hypercubeVertexCount params : ℂ)⁻¹ * z u v)) =
        (hypercubeVertexCount params : Error)⁻¹ * ∑ u, ∑ v, Complex.re (z u v) := by
    calc
      ∑ u, ∑ v, Complex.re (((hypercubeVertexCount params : ℂ)⁻¹ * z u v))
        = ∑ u, ∑ v, (hypercubeVertexCount params : Error)⁻¹ * Complex.re (z u v) := by
            simp [Complex.mul_re]
      _ = (hypercubeVertexCount params : Error)⁻¹ * ∑ u, ∑ v, Complex.re (z u v) := by
            exact sum_sum_mul_left (c := (hypercubeVertexCount params : Error)⁻¹)
              (f := fun u v => Complex.re (z u v))
  calc
    Complex.re (∑ u, ∑ v, orthogonalModeProjectorMatrix params u v * z u v)
      = ∑ u, ∑ v, Complex.re (orthogonalModeProjectorMatrix params u v * z u v) := by
          simp
    _ = ∑ u, ∑ v,
          (Complex.re (((if u = v then (1 : ℂ) else 0) * z u v)) -
            Complex.re (((hypercubeVertexCount params : ℂ)⁻¹ * z u v))) := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          refine Finset.sum_congr rfl ?_
          intro v hv
          simp [orthogonalModeProjectorMatrix, constantModeProjectorMatrix, Matrix.one_apply,
            sub_mul]
    _ = ∑ u, ∑ v, Complex.re (((if u = v then (1 : ℂ) else 0) * z u v)) -
          ∑ u, ∑ v, Complex.re (((hypercubeVertexCount params : ℂ)⁻¹ * z u v)) := by
          simp_rw [Finset.sum_sub_distrib]
    _ = ∑ u, Complex.re (z u u) -
          (hypercubeVertexCount params : Error)⁻¹ * ∑ u, ∑ v, Complex.re (z u v) := by
          rw [hdiag, hconst]

/-- Closed form for the matrix global-variance trace expression. -/
lemma matrixGlobalVarianceTraceForm_eq_closedForm (params : Parameters)
    (model : MatrixOperatorFamilyRealization params) :
    matrixGlobalVarianceTraceForm params model =
      (hypercubeVertexCount params : Error)⁻¹ *
          ∑ u, ev (matrixModelState model) ((model.family u)ᴴ * model.family u) -
        (hypercubeVertexCount params : Error)⁻¹ *
          (hypercubeVertexCount params : Error)⁻¹ *
            ∑ u, ∑ v, ev (matrixModelState model) ((model.family v)ᴴ * model.family u) := by
  unfold matrixGlobalVarianceTraceForm matrixGlobalVarianceTraceWitness
    matrixCombinedColumnOperator
  rw [normalizedTrace_combined_tensor_eq]
  rw [orthogonalModeProjector_re_sum]
  simp [matrixExpectation, ev, matrixModelState]
  ring

/-- Closed form for the matrix global variance. -/
lemma matrixGlobalVariance_eq_closedForm (params : Parameters)
    (model : MatrixOperatorFamilyRealization params) :
    matrixGlobalVariance params model =
      (hypercubeVertexCount params : Error)⁻¹ *
          ∑ u, ev (matrixModelState model) ((model.family u)ᴴ * model.family u) -
        (hypercubeVertexCount params : Error)⁻¹ *
          (hypercubeVertexCount params : Error)⁻¹ *
            ∑ u, ∑ v, ev (matrixModelState model) ((model.family v)ᴴ * model.family u) := by
  let diag : Point params → Error :=
    fun u => ev (matrixModelState model) ((model.family u)ᴴ * model.family u)
  let corr : Point params → Point params → Error :=
    fun u v => ev (matrixModelState model) ((model.family v)ᴴ * model.family u)
  have hsqdiff : ∀ u v,
      matrixSquaredDifferenceExpectation model.state (model.family u) (model.family v) =
        diag u + diag v - corr u v - corr u v := by
    intro u v
    simp [diag, corr, sqdiff_eq_corr, corr_symm]
  have hdiag_left :
      ∑ u : Point params, ∑ v : Point params, diag u =
        (hypercubeVertexCount params : Error) * ∑ u : Point params, diag u := by
    calc
      ∑ u : Point params, ∑ v : Point params, diag u =
          ∑ u : Point params, (Fintype.card (Point params) : Error) * diag u := by
            simp
      _ = (Fintype.card (Point params) : Error) * ∑ u : Point params, diag u := by
            simpa using
              (Finset.mul_sum (s := (Finset.univ : Finset (Point params)))
                (f := diag) (a := (Fintype.card (Point params) : Error))).symm
      _ = (hypercubeVertexCount params : Error) * ∑ u : Point params, diag u := by
            simp [hypercubeVertexCount]
  have hdiag_right :
      ∑ u : Point params, ∑ v : Point params, diag v =
        (hypercubeVertexCount params : Error) * ∑ u : Point params, diag u := by
    calc
      ∑ u : Point params, ∑ v : Point params, diag v =
          ∑ v : Point params, ∑ u : Point params, diag v := by
            rw [Finset.sum_comm]
      _ = (hypercubeVertexCount params : Error) * ∑ u : Point params, diag u := by
            simpa [diag] using hdiag_left
  have hM_ne : (hypercubeVertexCount params : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (pow_pos params.hq params.m))
  unfold matrixGlobalVariance avgOver independentPointPair uniformDistribution
  rw [Distribution.uniformOnFinset_support]
  simp_rw [Distribution.uniformOnFinset_weight]
  simp only [Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp_rw [hsqdiff]
  let M : Error := hypercubeVertexCount params
  have huniformWeight :
      (1 / (((Finset.univ : Finset (Point params × Point params)).card : Error))) =
        M⁻¹ * M⁻¹ := by
    have hcard :
        (((Finset.univ : Finset (Point params × Point params)).card : Error)) = M * M := by
      rw [Finset.card_univ, Fintype.card_prod]
      simp [M, hypercubeVertexCount]
    rw [hcard]
    field_simp [M, hM_ne]
  simp_rw [huniformWeight]
  let diagSum : Error := ∑ u, diag u
  let corrSum : Error := ∑ u, ∑ v, corr u v
  let diagLeft : Error := ∑ u : Point params, ∑ v : Point params, diag u
  let diagRight : Error := ∑ u : Point params, ∑ v : Point params, diag v
  have hfactor :
      ∑ u, ∑ v, (M⁻¹ * M⁻¹) * (diag u + diag v - corr u v - corr u v) =
        (M⁻¹ * M⁻¹) * ∑ u, ∑ v, (diag u + diag v - corr u v - corr u v) := by
    simpa [M, mul_comm, mul_left_comm, mul_assoc] using
      (sum_sum_mul_left
        (c := M⁻¹ * M⁻¹)
        (f := fun u v => diag u + diag v - corr u v - corr u v))
  rw [hfactor]
  have hdiagLeft : diagLeft = M * diagSum := by
    simpa [M, diagLeft, diagSum] using hdiag_left
  have hdiagRight : diagRight = M * diagSum := by
    simpa [M, diagRight, diagSum, diag] using hdiag_right
  have hsplit :
      ∑ u, ∑ v, (diag u + diag v - corr u v - corr u v) =
        diagLeft + diagRight - corrSum - corrSum := by
    unfold diagLeft diagRight corrSum
    calc
      ∑ u, ∑ v, (diag u + diag v - corr u v - corr u v)
          = ∑ u, ∑ v, (diag u + (diag v - corr u v - corr u v)) := by
              refine Finset.sum_congr rfl ?_
              intro u hu
              refine Finset.sum_congr rfl ?_
              intro v hv
              ring
      _ = ∑ u, ∑ v, diag u + ∑ u, ∑ v, (diag v - corr u v - corr u v) := by
              exact
                sum_sum_add
                  (f := fun u v => diag u)
                  (g := fun u v => diag v - corr u v - corr u v)
      _ = ∑ u, ∑ v, diag u + ((∑ u, ∑ v, diag v) - (∑ u, ∑ v, corr u v) -
              (∑ u, ∑ v, corr u v)) := by
              congr 1
              rw [sum_sum_sub, sum_sum_sub]
      _ = diagLeft + diagRight - corrSum - corrSum := by ring
  have hsum :
      ∑ u, ∑ v, (diag u + diag v - corr u v - corr u v) = 2 * (M * diagSum - corrSum) := by
    calc
      ∑ u, ∑ v, (diag u + diag v - corr u v - corr u v)
          = diagLeft + diagRight - corrSum - corrSum := hsplit
      _ = M * diagSum + M * diagSum - corrSum - corrSum := by rw [hdiagLeft, hdiagRight]
      _ = 2 * (M * diagSum - corrSum) := by ring
  rw [hsum]
  have hfinal :
      (1 / 2 : Error) * (M⁻¹ * M⁻¹) * (2 * (M * diagSum - corrSum)) =
        M⁻¹ * diagSum - M⁻¹ * M⁻¹ * corrSum := by
    field_simp [M, hM_ne]
  simpa [M, diagSum, corrSum, mul_assoc] using hfinal

/-- The rerandomized-edge weight sums to the uniform point weight across each source row. -/
lemma rerandomizeCoordWeight_rowSum (params : Parameters) (u : Point params) :
    ∑ v, rerandomizeCoordWeight params u v = (hypercubeVertexCount params : Error)⁻¹ := by
  have hcount :
      (∑ v : Point params,
        ∑ p : Fin params.m × Fq params,
          if Function.update u p.1 p.2 = v then (1 : ℕ) else 0) = params.m * params.q := by
    rw [Finset.sum_comm]
    simp [Fintype.card_fin]
  have hcount_cast :
      (∑ v : Point params,
        (((∑ p : Fin params.m × Fq params,
            if Function.update u p.1 p.2 = v then (1 : ℕ) else 0) : ℕ) : Error)) =
          (params.m * params.q : Error) := by
    simpa using congrArg (fun n : ℕ => (n : Error)) hcount
  have hM_ne : (hypercubeVertexCount params : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (pow_pos params.hq _))
  have hm_ne : (params.m : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt params.hm)
  have hq_ne : (params.q : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt params.hq)
  unfold rerandomizeCoordWeight
  simp_rw [div_eq_mul_inv]
  calc
    ∑ v : Point params,
        ↑(∑ p : Fin params.m × Fq params,
            if Function.update u p.1 p.2 = v then (1 : ℕ) else 0) *
          (↑(hypercubeVertexCount params * params.m * params.q) : Error)⁻¹
      = (∑ v : Point params,
          ↑(∑ p : Fin params.m × Fq params,
              if Function.update u p.1 p.2 = v then (1 : ℕ) else 0)) *
            (↑(hypercubeVertexCount params * params.m * params.q) : Error)⁻¹ := by
          simpa using
            (Finset.sum_mul
              (s := (Finset.univ : Finset (Point params)))
              (f := fun v : Point params =>
                ↑(∑ p : Fin params.m × Fq params,
                    if Function.update u p.1 p.2 = v then (1 : ℕ) else 0))
              (a := (↑(hypercubeVertexCount params * params.m * params.q) : Error)⁻¹)).symm
    _ = (hypercubeVertexCount params : Error)⁻¹ := by
          rw [hcount_cast]
          field_simp [hM_ne, hm_ne, hq_ne]
          rw [Nat.cast_mul, Nat.cast_mul]
          ring

private lemma update_eq_fixed_count (params : Parameters)
    (i : Fin params.m) (x : Fq params) (v : Point params) :
    (∑ u : Point params, if Function.update u i x = v then (1 : ℕ) else 0) =
      if x = v i then params.q else 0 := by
  classical
  by_cases hx : x = v i
  · let toFun : {u : Point params // Function.update u i x = v} → Fq params :=
      fun u => u.val i
    let invFun : Fq params → {u : Point params // Function.update u i x = v} := fun a =>
      ⟨Function.update v i a, by
        ext j
        by_cases hji : j = i
        · subst hji
          simp [Function.update, hx]
        · simp [Function.update, hji]⟩
    have hleft : Function.LeftInverse invFun toFun := by
      intro u
      apply Subtype.ext
      ext j
      by_cases hji : j = i
      · subst hji
        simp [toFun, invFun]
      · have huj : (u.val j).val = (v j).val := by
          simpa [Function.update, hji] using congrArg (fun f => (f j).val) u.property
        simpa [toFun, invFun, Function.update, hji] using huj.symm
    have hright : Function.RightInverse invFun toFun := by
      intro a
      simp [toFun, invFun]
    let e : {u : Point params // Function.update u i x = v} ≃ Fq params :=
      { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }
    have hcard : Fintype.card {u : Point params // Function.update u i x = v} = params.q := by
      simpa using Fintype.card_congr e
    have hfiltercard :
        (Finset.univ.filter fun u : Point params => Function.update u i x = v).card = params.q := by
      calc
        (Finset.univ.filter fun u : Point params => Function.update u i x = v).card
            = Fintype.card {u : Point params // Function.update u i x = v} := by
                simpa using
                  (Fintype.card_subtype
                    (fun u : Point params => Function.update u i x = v)).symm
        _ = params.q := hcard
    calc
      (∑ u : Point params, if Function.update u i x = v then (1 : ℕ) else 0)
          = (Finset.univ.filter fun u : Point params => Function.update u i x = v).card := by
              simp
      _ = params.q := hfiltercard
      _ = if x = v i then params.q else 0 := by simp [hx]
  · have hsum_zero :
      (∑ u : Point params, if Function.update u i x = v then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro u hu
      by_cases huv : Function.update u i x = v
      · exfalso
        have hi := congrArg (fun f => f i) huv
        simp [Function.update, hx] at hi
      · simp [huv]
    simp [hx, hsum_zero]

private lemma hypercubeAdjacencyWeight_eq_rerandomizeCoordWeight (params : Parameters)
    (u v : Point params) :
    hypercubeAdjacencyWeight params u v = (rerandomizeCoordWeight params u v : ℂ) := by
  unfold hypercubeAdjacencyWeight rerandomizeCoordWeight
  simp_rw [div_eq_mul_inv]
  rw [Nat.cast_mul, Nat.cast_mul]
  apply Complex.ext <;> simp
  ring

/-- The rerandomized-edge weight sums to the uniform point weight across each target column. -/
lemma rerandomizeCoordWeight_colSum (params : Parameters) (v : Point params) :
    ∑ u, rerandomizeCoordWeight params u v = (hypercubeVertexCount params : Error)⁻¹ := by
  have hcount :
      (∑ u : Point params,
        ∑ p : Fin params.m × Fq params,
          if Function.update u p.1 p.2 = v then (1 : ℕ) else 0) = params.m * params.q := by
    rw [Finset.sum_comm]
    calc
      (∑ p : Fin params.m × Fq params,
          ∑ u : Point params, if Function.update u p.1 p.2 = v then (1 : ℕ) else 0)
        = ∑ p : Fin params.m × Fq params, if p.2 = v p.1 then params.q else 0 := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            rcases p with ⟨i, x⟩
            simpa using update_eq_fixed_count params i x v
      _ = params.m * params.q := by
            rw [Fintype.sum_prod_type]
            simp [Fintype.card_fin]
  have hcount_cast :
      (∑ u : Point params,
        (((∑ p : Fin params.m × Fq params,
            if Function.update u p.1 p.2 = v then (1 : ℕ) else 0) : ℕ) : Error)) =
          (params.m * params.q : Error) := by
    simpa using congrArg (fun n : ℕ => (n : Error)) hcount
  have hM_ne : (hypercubeVertexCount params : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (pow_pos params.hq _))
  have hm_ne : (params.m : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt params.hm)
  have hq_ne : (params.q : Error) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt params.hq)
  unfold rerandomizeCoordWeight
  simp_rw [div_eq_mul_inv]
  calc
    ∑ u : Point params,
        ↑(∑ p : Fin params.m × Fq params,
            if Function.update u p.1 p.2 = v then (1 : ℕ) else 0) *
          (↑(hypercubeVertexCount params * params.m * params.q) : Error)⁻¹
      = (∑ u : Point params,
          ↑(∑ p : Fin params.m × Fq params,
              if Function.update u p.1 p.2 = v then (1 : ℕ) else 0)) *
            (↑(hypercubeVertexCount params * params.m * params.q) : Error)⁻¹ := by
          simpa using
            (Finset.sum_mul
              (s := (Finset.univ : Finset (Point params)))
              (f := fun u : Point params =>
                ↑(∑ p : Fin params.m × Fq params,
                    if Function.update u p.1 p.2 = v then (1 : ℕ) else 0))
              (a := (↑(hypercubeVertexCount params * params.m * params.q) : Error)⁻¹)).symm
    _ = (hypercubeVertexCount params : Error)⁻¹ := by
          rw [hcount_cast]
          field_simp [hM_ne, hm_ne, hq_ne]
          rw [Nat.cast_mul, Nat.cast_mul]
          ring

/-! ## Symmetry of edge weights and the Laplacian edge-difference form -/

/-- If `u[i↦x] = v`, then switching roles gives `v[i↦u_i] = u`. -/
private lemma update_swap {params : Parameters} (u v : Point params) (i : Fin params.m)
    (x : Fq params) (h : Function.update u i x = v) :
    Function.update v i (u i) = u := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · have hvj : v j = u j := by
      have hc : Function.update u i x j = v j :=
        congrArg (fun f : Point params => f j) h
      rw [Function.update_of_ne hji] at hc
      exact hc.symm
    rw [Function.update_of_ne hji, hvj]

/-- If `u[i↦x] = v` then `x = v i`. -/
private lemma update_value_eq {params : Parameters} (u v : Point params) (i : Fin params.m)
    (x : Fq params) (h : Function.update u i x = v) : x = v i := by
  have hc : Function.update u i x i = v i :=
    congrArg (fun f : Point params => f i) h
  simpa using hc

/-- The `rerandomizeCoordWeight` is symmetric: `w(u,v) = w(v,u)`. -/
lemma rerandomizeCoordWeight_symm (params : Parameters) (u v : Point params) :
    rerandomizeCoordWeight params u v = rerandomizeCoordWeight params v u := by
  unfold rerandomizeCoordWeight
  congr 1
  -- Suffices to show the ℕ-valued indicator sums are equal.
  suffices h : (∑ p : Fin params.m × Fq params,
      if Function.update u p.1 p.2 = v then (1 : ℕ) else 0) =
      (∑ p : Fin params.m × Fq params,
        if Function.update v p.1 p.2 = u then (1 : ℕ) else 0) by
    exact_mod_cast h
  -- Reduce both sides to cardinalities and exhibit a bijection (i, x) ↦ (i, u i).
  rw [Finset.sum_boole, Finset.sum_boole]
  refine Finset.card_bij (fun p _ => (p.1, u p.1)) ?hi ?hinj ?hsurj
  · intro ⟨i, x⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact update_swap u v i x hp
  · intro ⟨i₁, x₁⟩ h₁ ⟨i₂, x₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨hi, _⟩ : i₁ = i₂ ∧ u i₁ = u i₂ := Prod.mk.inj heq
    subst hi
    have hx₁ : x₁ = v i₁ := update_value_eq u v i₁ x₁ h₁
    have hx₂ : x₂ = v i₁ := update_value_eq u v i₁ x₂ h₂
    simp [hx₁, hx₂]
  · intro ⟨j, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(j, v j), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact update_swap v u j y hp
    · have hy : y = u j := update_value_eq v u j y hp
      simp [hy]

/-- `prop:laplacian-rewrite`: the Laplacian equals the edge-difference form
`(1/2) · E_{(u,v)∼C} (|u⟩-|v⟩)(⟨u|-⟨v|)`, proved entrywise using the symmetry
and row/column-sum properties of the edge distribution. -/
theorem laplacian_eq_edgeDifferenceForm (params : Parameters) :
    matrixLaplacianOperator params = laplacianDifferenceForm params := by
  ext a b
  -- Step 1: factor each indicator product into a sum of four ANDed indicator terms.
  have h_expand (u v : Point params) :
      ((if a = u then (1 : ℂ) else 0) - (if a = v then (1 : ℂ) else 0)) *
      ((if u = b then (1 : ℂ) else 0) - (if v = b then (1 : ℂ) else 0)) =
      ((if a = u ∧ u = b then (1 : ℂ) else 0)
        - (if a = u ∧ v = b then (1 : ℂ) else 0)
        - (if a = v ∧ u = b then (1 : ℂ) else 0)
        + (if a = v ∧ v = b then (1 : ℂ) else 0)) := by
    by_cases hau : a = u <;> by_cases hav : a = v <;>
      by_cases hub : u = b <;> by_cases hvb : v = b <;>
      simp_all
  -- Step 2: each of the four indicator-weighted sums has a closed form.
  have hSum1 :
      ∑ uv : Point params × Point params,
        (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
          (if a = uv.1 ∧ uv.1 = b then (1 : ℂ) else 0) =
      (if a = b then ((hypercubeVertexCount params : Error)⁻¹ : ℂ) else 0) := by
    rw [Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      have step : ∀ u : Point params,
          ∑ v : Point params,
            (rerandomizeCoordWeight params u v : ℂ) *
              (if a = u ∧ u = a then (1 : ℂ) else 0) =
          (if u = a then ∑ v, (rerandomizeCoordWeight params u v : ℂ) else 0) := by
        intro u
        by_cases hu : u = a
        · subst hu; simp
        · simp [hu]
      simp_rw [step]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hrow := rerandomizeCoordWeight_rowSum params a
      have hcast := congrArg (fun x : Error => (x : ℂ)) hrow
      push_cast at hcast
      simpa using hcast
    · -- a ≠ b: every term has a=u and u=b incompatible
      have hzero : ∀ u v : Point params,
          (rerandomizeCoordWeight params u v : ℂ) *
              (if a = u ∧ u = b then (1 : ℂ) else 0) = 0 := by
        intro u v
        by_cases h : a = u ∧ u = b
        · exact (hab (h.1.trans h.2)).elim
        · simp [h]
      simp_rw [hzero, Finset.sum_const_zero]
      simp [hab]
  have hSum2 :
      ∑ uv : Point params × Point params,
        (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
          (if a = uv.1 ∧ uv.2 = b then (1 : ℂ) else 0) =
      (rerandomizeCoordWeight params a b : ℂ) := by
    rw [Fintype.sum_prod_type]
    have step : ∀ u : Point params,
        ∑ v : Point params,
          (rerandomizeCoordWeight params u v : ℂ) *
            (if a = u ∧ v = b then (1 : ℂ) else 0) =
        (if a = u then (rerandomizeCoordWeight params u b : ℂ) else 0) := by
      intro u
      by_cases hau : a = u
      · subst hau
        simp [Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hau]
    simp_rw [step]
    simp
  have hSum3 :
      ∑ uv : Point params × Point params,
        (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
          (if a = uv.2 ∧ uv.1 = b then (1 : ℂ) else 0) =
      (rerandomizeCoordWeight params a b : ℂ) := by
    rw [Fintype.sum_prod_type]
    have step : ∀ u : Point params,
        ∑ v : Point params,
          (rerandomizeCoordWeight params u v : ℂ) *
            (if a = v ∧ u = b then (1 : ℂ) else 0) =
        (if u = b then (rerandomizeCoordWeight params u a : ℂ) else 0) := by
      intro u
      by_cases hub : u = b
      · subst hub
        simp
      · have hzero : ∀ v : Point params,
            (rerandomizeCoordWeight params u v : ℂ) *
                (if a = v ∧ u = b then (1 : ℂ) else 0) = 0 := by
          intro v
          have : ¬(a = v ∧ u = b) := fun ⟨_, h2⟩ => hub h2
          simp [this]
        simp_rw [hzero, Finset.sum_const_zero]
        simp [hub]
    simp_rw [step]
    have hsingle :
        (∑ x : Point params,
          if x = b then (rerandomizeCoordWeight params x a : ℂ) else 0) =
        (rerandomizeCoordWeight params b a : ℂ) := by
      simp
    rw [hsingle]
    have hsymm := rerandomizeCoordWeight_symm params b a
    exact_mod_cast hsymm
  have hSum4 :
      ∑ uv : Point params × Point params,
        (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
          (if a = uv.2 ∧ uv.2 = b then (1 : ℂ) else 0) =
      (if a = b then ((hypercubeVertexCount params : Error)⁻¹ : ℂ) else 0) := by
    rw [Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      have step : ∀ u : Point params,
          ∑ v : Point params,
            (rerandomizeCoordWeight params u v : ℂ) *
              (if a = v ∧ v = a then (1 : ℂ) else 0) =
          (rerandomizeCoordWeight params u a : ℂ) := by
        intro u
        simp_rw [show ∀ v : Point params,
              ((rerandomizeCoordWeight params u v : ℂ) *
                  (if a = v ∧ v = a then (1 : ℂ) else 0)) =
              (if v = a then (rerandomizeCoordWeight params u v : ℂ) else 0) from fun v => by
            by_cases hv : v = a
            · subst hv; simp
            · simp [hv]]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [step]
      simp only [ite_true]
      have hcol := rerandomizeCoordWeight_colSum params a
      have hcast := congrArg (fun x : Error => (x : ℂ)) hcol
      push_cast at hcast
      simpa using hcast
    · have hzero : ∀ u v : Point params,
          (rerandomizeCoordWeight params u v : ℂ) *
              (if a = v ∧ v = b then (1 : ℂ) else 0) = 0 := by
        intro u v
        by_cases h : a = v ∧ v = b
        · exact (hab (h.1.trans h.2)).elim
        · simp [h]
      simp_rw [hzero, Finset.sum_const_zero]
      simp [hab]
  -- Step 3: assemble.  LHS first.
  have hLHS : matrixLaplacianOperator params a b =
      (if a = b then ((hypercubeVertexCount params : Error)⁻¹ : ℂ) else 0) -
      (rerandomizeCoordWeight params a b : ℂ) := by
    simp only [matrixLaplacianOperator, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, matrixAdjacencyOperator,
      hypercubeAdjacencyWeight_eq_rerandomizeCoordWeight]
    by_cases hab : a = b <;> simp [hab]
  rw [hLHS]
  simp only [laplacianDifferenceForm]
  -- Decompose the RHS sum into the four evaluated sums.
  have hsum_decomp :
      ∑ uv : Point params × Point params,
        (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
          (((if a = uv.1 then (1 : ℂ) else 0) - (if a = uv.2 then (1 : ℂ) else 0)) *
           ((if uv.1 = b then (1 : ℂ) else 0) - (if uv.2 = b then (1 : ℂ) else 0))) =
      (if a = b then ((hypercubeVertexCount params : Error)⁻¹ : ℂ) else 0)
        - (rerandomizeCoordWeight params a b : ℂ)
        - (rerandomizeCoordWeight params a b : ℂ)
        + (if a = b then ((hypercubeVertexCount params : Error)⁻¹ : ℂ) else 0) := by
    have rewrite_step :
        (∑ uv : Point params × Point params,
          (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
            (((if a = uv.1 then (1 : ℂ) else 0) - (if a = uv.2 then (1 : ℂ) else 0)) *
             ((if uv.1 = b then (1 : ℂ) else 0) - (if uv.2 = b then (1 : ℂ) else 0)))) =
        (∑ uv : Point params × Point params,
          ((rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
              (if a = uv.1 ∧ uv.1 = b then (1 : ℂ) else 0)
            - (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
              (if a = uv.1 ∧ uv.2 = b then (1 : ℂ) else 0)
            - (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
              (if a = uv.2 ∧ uv.1 = b then (1 : ℂ) else 0)
            + (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
              (if a = uv.2 ∧ uv.2 = b then (1 : ℂ) else 0))) := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨u, v⟩ _
      simp only
      rw [h_expand u v]
      ring
    rw [rewrite_step, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hSum1, hSum2, hSum3, hSum4]
  calc
    (if a = b then ((hypercubeVertexCount params : Error)⁻¹ : ℂ) else 0)
        - (rerandomizeCoordWeight params a b : ℂ) =
        (1 / 2 : ℂ) *
          ((if a = b then ((hypercubeVertexCount params : Error)⁻¹ : ℂ) else 0)
            - (rerandomizeCoordWeight params a b : ℂ)
            - (rerandomizeCoordWeight params a b : ℂ)
            + (if a = b then ((hypercubeVertexCount params : Error)⁻¹ : ℂ) else 0)) := by
      by_cases hab : a = b
      · simp [hab]; ring_nf
      · simp [hab]; ring_nf
    _ =
        (1 / 2 : ℂ) *
          (∑ uv : Point params × Point params,
            (rerandomizeCoordWeight params uv.1 uv.2 : ℂ) *
              (((if a = uv.1 then (1 : ℂ) else 0)
                  - (if a = uv.2 then (1 : ℂ) else 0)) *
                ((if uv.1 = b then (1 : ℂ) else 0)
                  - (if uv.2 = b then (1 : ℂ) else 0)))) := by
      exact (congrArg (fun x : ℂ => (1 / 2 : ℂ) * x) hsum_decomp).symm

/-- Closed form for the matrix local-variance trace expression. -/
lemma matrixLocalVarianceTraceForm_eq_closedForm (params : Parameters)
    (model : MatrixOperatorFamilyRealization params) :
    matrixLocalVarianceTraceForm params model =
      (hypercubeVertexCount params : Error)⁻¹ *
          ∑ u, ev (matrixModelState model) ((model.family u)ᴴ * model.family u) -
        ∑ u, ∑ v,
          rerandomizeCoordWeight params u v *
            ev (matrixModelState model) ((model.family v)ᴴ * model.family u) := by
  have hdiag :
      ∑ u, ∑ v,
          Complex.re
            (((if u = v then ((hypercubeVertexCount params : ℂ)⁻¹) else 0) *
                matrixExpectation model.state ((model.family v)ᴴ * model.family u))) =
        (hypercubeVertexCount params : Error)⁻¹ *
          ∑ u, ev (matrixModelState model) ((model.family u)ᴴ * model.family u) := by
    calc
      ∑ u, ∑ v,
          Complex.re
            (((if u = v then ((hypercubeVertexCount params : ℂ)⁻¹) else 0) *
                matrixExpectation model.state ((model.family v)ᴴ * model.family u)))
        = ∑ u,
            ((hypercubeVertexCount params : Error)⁻¹ *
              ev (matrixModelState model) ((model.family u)ᴴ * model.family u)) := by
              refine Finset.sum_congr rfl ?_
              intro u hu
              calc
                ∑ v,
                    Complex.re
                      (((if u = v then ((hypercubeVertexCount params : ℂ)⁻¹) else 0) *
                          matrixExpectation model.state ((model.family v)ᴴ * model.family u)))
                  = ∑ v,
                      if u = v then
                        (hypercubeVertexCount params : Error)⁻¹ *
                          ev (matrixModelState model) ((model.family u)ᴴ * model.family u)
                      else 0 := by
                          refine Finset.sum_congr rfl ?_
                          intro v hv
                          by_cases huv : u = v
                          · subst huv
                            simp [matrixExpectation, ev, matrixModelState, Complex.mul_re]
                          · simp [huv]
                  _ = (hypercubeVertexCount params : Error)⁻¹ *
                        ev (matrixModelState model) ((model.family u)ᴴ * model.family u) := by
                        rw [Finset.sum_ite_eq]
                        simp
      _ = (hypercubeVertexCount params : Error)⁻¹ *
            ∑ u, ev (matrixModelState model) ((model.family u)ᴴ * model.family u) := by
            simpa using
              (Finset.mul_sum
                (s := (Finset.univ : Finset (Point params)))
                (f := fun u => ev (matrixModelState model) ((model.family u)ᴴ * model.family u))
                (a := (hypercubeVertexCount params : Error)⁻¹)).symm
  have hadj :
      ∑ u, ∑ v,
          Complex.re
            (matrixAdjacencyOperator params u v *
              matrixExpectation model.state ((model.family v)ᴴ * model.family u)) =
        ∑ u, ∑ v,
          rerandomizeCoordWeight params u v *
            ev (matrixModelState model) ((model.family v)ᴴ * model.family u) := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    refine Finset.sum_congr rfl ?_
    intro v hv
    rw [matrixAdjacencyOperator, hypercubeAdjacencyWeight_eq_rerandomizeCoordWeight]
    simp [matrixExpectation, ev, matrixModelState, Complex.mul_re]
  unfold matrixLocalVarianceTraceForm matrixLocalVarianceTraceWitness
    matrixCombinedColumnOperator
  rw [normalizedTrace_combined_tensor_eq]
  calc
    Complex.re
        (∑ u, ∑ v,
          matrixLaplacianOperator params u v *
            matrixExpectation model.state ((model.family v)ᴴ * model.family u))
      = ∑ u, ∑ v,
          Complex.re
            (matrixLaplacianOperator params u v *
              matrixExpectation model.state ((model.family v)ᴴ * model.family u)) := by
              simp
    _ = ∑ u, ∑ v,
          (Complex.re
              (((if u = v then ((hypercubeVertexCount params : ℂ)⁻¹) else 0) *
                  matrixExpectation model.state ((model.family v)ᴴ * model.family u))) -
            Complex.re
              (matrixAdjacencyOperator params u v *
                matrixExpectation model.state ((model.family v)ᴴ * model.family u))) := by
              refine Finset.sum_congr rfl ?_
              intro u hu
              refine Finset.sum_congr rfl ?_
              intro v hv
              simp [matrixLaplacianOperator, Matrix.one_apply, sub_mul]
    _ = ∑ u, ∑ v,
          Complex.re
            (((if u = v then ((hypercubeVertexCount params : ℂ)⁻¹) else 0) *
                matrixExpectation model.state ((model.family v)ᴴ * model.family u))) -
          ∑ u, ∑ v,
            Complex.re
              (matrixAdjacencyOperator params u v *
                matrixExpectation model.state ((model.family v)ᴴ * model.family u)) := by
              exact
                sum_sum_sub
                  (f := fun u v =>
                    Complex.re
                      (((if u = v then ((hypercubeVertexCount params : ℂ)⁻¹) else 0) *
                          matrixExpectation model.state ((model.family v)ᴴ * model.family u))))
                  (g := fun u v =>
                    Complex.re
                      (matrixAdjacencyOperator params u v *
                        matrixExpectation model.state ((model.family v)ᴴ * model.family u)))
    _ =
        (hypercubeVertexCount params : Error)⁻¹ *
            ∑ u, ev (matrixModelState model) ((model.family u)ᴴ * model.family u) -
          ∑ u, ∑ v,
            rerandomizeCoordWeight params u v *
              ev (matrixModelState model) ((model.family v)ᴴ * model.family u) := by
              rw [hadj, hdiag]

end MIPStarRE.LDT.ExpansionHypercubeGraph
