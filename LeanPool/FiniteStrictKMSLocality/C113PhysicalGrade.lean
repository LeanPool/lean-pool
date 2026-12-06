/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113GradeTransport
public import LeanPool.FiniteStrictKMSLocality.C113PauliBasis
public import LeanPool.FiniteStrictKMSLocality.C113JWPhysical

/-!
# Physical Ising thermal conjugation in every Jordan–Wigner grade
-/

@[expose] public section

open Function Matrix NormedSpace Set
open scoped BigOperators

noncomputable section

namespace C113

/-- Gibbs conjugation of the actual sorted spin Jordan–Wigner monomials is
the exterior matrix of the physical one-particle thermal coefficient matrix. -/
theorem physical_gibbs_jwMonomial_eq_det_sum {n p : ℕ} (h : Fin (n + 1) → ℝ)
    (J : Fin n → ℝ) (β : ℝ) (t : powersetCard (Fin (2 * (n + 1))) p) :
    let M := exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J)
    let T := exp (JW.skewJacobi (JW.physicalGamma h J) β)
    M * jwMonomial (n + 1) t.val * M⁻¹ =
      ∑ s : powersetCard (Fin (2 * (n + 1))) p,
        (Matrix.of fun j i => T (powersetCard.ofFinEmbEquiv.symm s j)
          (powersetCard.ofFinEmbEquiv.symm t i)).det • jwMonomial (n + 1) s.val := by
  dsimp only
  let K : JW.SpinMatrix (n + 1) := (-β / 2 : ℝ) • JW.physicalHamiltonian h J
  let M := exp K
  let T := exp (JW.skewJacobi (JW.physicalGamma h J) β)
  let c := jwMajoranaMatrix (n + 1)
  let _ := (Matrix.isUnit_exp K).invertible
  have hc : AnticommutingTuple c := fun _ _ hne => jwMajoranaMatrix_anticommute hne
  have hT (i : Fin (2 * (n + 1))) : M * c i * M⁻¹ = ∑ j, T j i • c j :=
    JW.physical_gibbs_conjugation_inv h J β i
  have hs (s : powersetCard (Fin (2 * (n + 1))) p) :
      orderedProduct (fun i => c (powersetCard.ofFinEmbEquiv.symm s i)) =
        jwMonomial (n + 1) s.val :=
    jw_orderedProd_eq_jwMonomial (n + 1) p s
  have hgrade := orderedProduct_conjugate_eq_det_sum c hc M M⁻¹
    (Matrix.mul_inv_of_invertible M) (Matrix.inv_mul_of_invertible M) T hT t
  simpa only [hs] using hgrade

/-- The exact determinant of the ordered minor is the monomial coefficient
after physical Gibbs conjugation. -/
theorem physical_gibbs_jwMonomial_coordinate {n p : ℕ} (h : Fin (n + 1) → ℝ)
    (J : Fin n → ℝ) (β : ℝ) (s t : powersetCard (Fin (2 * (n + 1))) p) :
    let M := exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J)
    let T := exp (JW.skewJacobi (JW.physicalGamma h J) β)
    (jwMonomialBasis (n + 1)).coord s.val (M * jwMonomial (n + 1) t.val * M⁻¹) =
      (Matrix.of fun j i => T (powersetCard.ofFinEmbEquiv.symm s j)
        (powersetCard.ofFinEmbEquiv.symm t i)).det := by
  dsimp only
  rw [physical_gibbs_jwMonomial_eq_det_sum h J β t, map_sum]
  have hcoord (q : powersetCard (Fin (2 * (n + 1))) p) :
      (jwMonomialBasis (n + 1)).coord s.val (jwMonomial (n + 1) q.val) =
        if q = s then 1 else 0 := by
    rw [← jwMonomialBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases he : q = s
    · subst q
      simp
    · have hn : q.val ≠ s.val := fun he' => he (Subtype.ext he')
      simp [he, hn]
  simp [hcoord]

/-- Other grades of a conjugated physical monomial have zero coefficient. -/
theorem physical_gibbs_jwMonomial_other_grade_zero {n p : ℕ} (h : Fin (n + 1) → ℝ)
    (J : Fin n → ℝ) (β : ℝ) (t : powersetCard (Fin (2 * (n + 1))) p)
    (Q : Finset (Fin (2 * (n + 1)))) (hQ : Q.card ≠ p) :
    let M := exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J)
    (jwMonomialBasis (n + 1)).coord Q (M * jwMonomial (n + 1) t.val * M⁻¹) = 0 := by
  dsimp only
  rw [physical_gibbs_jwMonomial_eq_det_sum h J β t, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  have hs : s.val ≠ Q := by
    intro hEq
    apply hQ
    exact hEq ▸ s.prop
  simp only [map_smul, ← jwMonomialBasis_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_of_ne hs.symm, smul_zero]

/-- Full finite spin operator coefficients transform by the determinant
matrix separately in each grade, with no assumptions on the other grades. -/
theorem physical_gibbs_jw_coordinate {n p : ℕ} (h : Fin (n + 1) → ℝ)
    (J : Fin n → ℝ) (β : ℝ) (s : powersetCard (Fin (2 * (n + 1))) p)
    (X : JW.SpinMatrix (n + 1)) :
    let M := exp ((-β / 2 : ℝ) • JW.physicalHamiltonian h J)
    let T := exp (JW.skewJacobi (JW.physicalGamma h J) β)
    (jwMonomialBasis (n + 1)).coord s.val (M * X * M⁻¹) =
      ∑ t : powersetCard (Fin (2 * (n + 1))) p,
        (Matrix.of fun j i => T (powersetCard.ofFinEmbEquiv.symm s j)
          (powersetCard.ofFinEmbEquiv.symm t i)).det *
          (jwMonomialBasis (n + 1)).coord t.val X := by
  dsimp only
  let B := jwMonomialBasis (n + 1)
  let K : JW.SpinMatrix (n + 1) := (-β / 2 : ℝ) • JW.physicalHamiltonian h J
  let M := exp K
  let _ := (Matrix.isUnit_exp K).invertible
  let Ψ := (conjugationAlgHom M M⁻¹
    (Matrix.mul_inv_of_invertible M) (Matrix.inv_mul_of_invertible M)).toLinearMap
  let F := (B.coord s.val).comp Ψ
  have hF (U : Finset (Fin (2 * (n + 1)))) :
      F (B U) = B.coord s.val (M * jwMonomial (n + 1) U * M⁻¹) := by
    change B.coord s.val (M * B U * M⁻¹) = _
    rw [jwMonomialBasis_apply]
  change F X = _
  calc
    F X = F (∑ t, B.repr X t • B t) := congrArg F (B.sum_repr X).symm
    _ = ∑ t, B.repr X t * F (B t) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun U : Finset (Fin (2 * (n + 1))) => U.card = p)
        (fun U => B.repr X U * F (B U))]
      have hz :
          (∑ t : {U : Finset (Fin (2 * (n + 1))) // U.card ≠ p},
            B.repr X t.val * F (B t.val)) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        rw [hF]
        have hne : s.val.card ≠ t.val.card := by
          rw [s.prop]
          exact Ne.symm t.prop
        rw [physical_gibbs_jwMonomial_other_grade_zero h J β ⟨t.val, rfl⟩ s.val hne,
          mul_zero]
      rw [hz, add_zero]
      let e : {U : Finset (Fin (2 * (n + 1))) // U.card = p} ≃
          powersetCard (Fin (2 * (n + 1))) p :=
        Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_iff.symm
      refine Fintype.sum_equiv e _ _ ?_
      intro t
      change B.repr X (e t).val * F (B (e t).val) = _
      rw [hF, physical_gibbs_jwMonomial_coordinate h J β s (e t)]
      exact mul_comm _ _

end C113
