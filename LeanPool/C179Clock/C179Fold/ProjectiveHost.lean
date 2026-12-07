/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
public import LeanPool.C179Clock.C179Fold.DeckSpectral
public import LeanPool.C179Clock.C179Fold.DeckCompact

/-! Native PGL(2,R) quotient presentation, with no homomorphic GL lift
or chosen normalization, proper discontinuity and quotient compactness in
their ordinary mathlib meanings. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify Matrix UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem complexify_mul (A B : Mat2 ℝ) :
    complexify (A*B)=complexify A * complexify B := by
  ext i j
  simp [Matrix.mul_apply,Fin.sum_univ_two]

/-- Factoring B-zA on the left by A transports its determinant obstruction
to the characteristic equation of A⁻¹B. -/
theorem relative_root (A B : RGL) (z : ℂ)
    (h : (complexify B.val - z • complexify A.val).det = 0) :
    (complexify (A⁻¹*B).val-z • (1:Mat2 ℂ)).det=0 := by
  have eqn : complexify A.val * (complexify (A⁻¹*B).val-z • (1:Mat2 ℂ)) =
      complexify B.val-z • complexify A.val := by
    rw [Matrix.mul_sub, Matrix.mul_smul,Matrix.mul_one,←complexify_mul]
    congr 2
    change (A*(A⁻¹*B)).val=B.val
    simp
  rw [←eqn,Matrix.det_mul] at h
  apply (mul_eq_zero.mp h).resolve_left
  rw [det_complexify]; exact_mod_cast A.det_ne_zero

/-- The all-unit-circle bound for a properly discontinuous, torsion-free
compact PGL quotient; the original label group acts projectively, not via an
assumed faithful homomorphism to GL. -/
theorem projective_host_data (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (Quotient (MulAction.orbitRel Γ ℍ))] :
    ∃ A : Γ → RGL, (∀ g, |(A g).det.val|=1) ∧ (∀ g, ProjGenLinGroup.mk (A g) = (g : PGL(2,ℝ))) ∧
      ∀ g h, g≠h → ∀ z : ℂ, Complex.normSq z=1 →
        (complexify (A h).val-z • complexify (A g).val).det≠0 := by
  classical
  choose A hn hA using (fun g : Γ => exists_normalized (g : PGL(2,ℝ)))
  have projAct (g : Γ) (x : ℍ) : A g • x = g • x := by
    change A g • x = (g : PGL(2,ℝ)) • x
    rw [←hA g,pglMk_smul]
  let : IsIsometricSMul Γ ℍ := ⟨fun g => by
    have hf : ((g • ·) : ℍ → ℍ)=(A g • ·) := funext fun x => (projAct g x).symm
    rw [hf]; exact isometry_GL _⟩
  obtain ⟨ε,hε,G⟩ := uniform_gap (Γ := Γ) (X := ℍ)
  refine ⟨A,hn,hA,?_⟩
  intro g h hne z hz hroot
  let T := (A g)⁻¹*A h
  have nt : |T.det.val|=1 := by simp only
    [T,map_mul,map_inv,Units.val_mul,Units.val_inv_eq_inv_val,abs_mul,abs_inv,hn,inv_one,mul_one]
  apply not_gap_of_unit_root T nt hz (relative_root _ _ _ hroot) hε
  intro x
  have hh : g⁻¹*h≠1 := by
    intro he
    exact hne (by simpa using (congrArg (g*·) he).symm)
  have hr : T • x = (g⁻¹*h) • x := by
    apply (MulAction.injective (A g))
    change A g • (T • x) = A g • ((g⁻¹*h) • x)
    rw [←mul_smul]
    simp only [T,mul_inv_cancel_left]
    rw [projAct,projAct,←mul_smul,mul_inv_cancel_left]
  rw [hr]; exact G _ hh x


end
end A62U5.Deck
