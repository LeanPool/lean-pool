/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.PoleFactors
public import LeanPool.C179Clock.C179Fold.BinaryPowers
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Roots

/-! DRE8 §3: choose a genuine common affine slice for arbitrary normalized
projectively distinct labels; no independence-of-chosen-slopes assumption. -/

@[expose] public section


namespace A62U5.Verify
open scoped Polynomial
open Filter
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [Infinite F]

/-- The first row of the matrix as a linear polynomial in the slice coordinate. -/
def firstP (G : Mat2 F) : F[X] := Polynomial.C (G 0 0) + Polynomial.C (G 0 1)*Polynomial.X
/-- The second row of the matrix as a linear polynomial in the slice coordinate. -/
def secondP (G : Mat2 F) : F[X] := Polynomial.C (G 1 0) + Polynomial.C (G 1 1)*Polynomial.X

omit [CharZero F] [Infinite F] in
theorem firstP_nonzero (G : Mat2 F) (h : G.det ≠ 0) : firstP G ≠ 0 := by
  intro hz
  have h0 := congrArg (Polynomial.eval 0) hz
  have h1 := congrArg (Polynomial.eval 1) hz
  simp [firstP] at h0 h1
  apply h
  simp [Matrix.det_fin_two,h0,show G 0 1 = 0 by simpa [h0] using h1]

omit [Infinite F] in
theorem crossP_nonzero (G H : Mat2 F) (hg : G.det ≠ 0) (hnp : ∀ t : F, H ≠ t • G) :
    firstP G*secondP H-firstP H*secondP G ≠ 0 := by
  intro hz
  have eqn (x : F) := congrArg (Polynomial.eval x) hz
  have h0 : G 0 0 * H 1 0 - H 0 0 * G 1 0 = 0 := by
    simpa [firstP, secondP] using eqn 0
  have c₁ :
      (G 0 0 + G 0 1) * (H 1 0 + H 1 1) - (H 0 0 + H 0 1) * (G 1 0 + G 1 1) = 0 := by
    simpa [firstP, secondP] using eqn 1
  have c₂ :
      (G 0 0 - G 0 1) * (H 1 0 - H 1 1) - (H 0 0 - H 0 1) * (G 1 0 - G 1 1) = 0 := by
    simpa [firstP, secondP, sub_eq_add_neg] using eqn (-1)
  have h1 : G 0 0*H 1 1+G 0 1*H 1 0-H 0 0*G 1 1-H 0 1*G 1 0=0 := by
    linear_combination (c₁-c₂)/2
  have h2 : G 0 1*H 1 1-H 0 1*G 1 1=0 := by
    linear_combination (c₁+c₂)/2-h0
  let a := G 1 1*H 0 0-G 0 1*H 1 0
  apply hnp (a/G.det)
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  apply (eq_div_iff hg).mpr
  rw [Matrix.det_fin_two]
  dsimp [a]
  fin_cases i <;> fin_cases j <;> dsimp <;> grind only

/-- One spinor lets *all* labels simultaneously be written as uᵢ(x+sᵢ)
with nonzero scales and distinct slopes. This holds for any finite family. -/
theorem common_affine_slice {I : Type*} [Finite I] (G : I → Mat2 F)
    (hg : ∀ i, (G i).det ≠ 0)
    (hnp : ∀ i k, i ≠ k → ∀ t : F, G k ≠ t • G i) :
    ∃ y : F, (∀ i, (firstP (G i)).eval y ≠ 0) ∧
      Function.Injective (fun i => (secondP (G i)).eval y / (firstP (G i)).eval y) := by
  have hA : ∀ᶠ y : F in cofinite, ∀ i, (firstP (G i)).eval y ≠ 0 :=
    eventually_all.mpr fun i => Polynomial.eventually_eval_ne_zero_cofinite (firstP_nonzero _ (hg
      i))
  have hP : ∀ᶠ y : F in cofinite, ∀ i k, i ≠ k →
      (firstP (G i)*secondP (G k)-firstP (G k)*secondP (G i)).eval y ≠ 0 := by
    apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro k
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ h => (h hik).elim
    · exact (Polynomial.eventually_eval_ne_zero_cofinite
        (crossP_nonzero _ _ (hg i) (hnp i k hik))).mono fun _ h _ => h
  obtain ⟨y,ha,hp⟩ := (hA.and hP).exists
  refine ⟨y,ha,fun {i k} h => ?_⟩
  by_contra hne
  apply hp i k hne
  have hh := (div_eq_div_iff (ha i) (ha k)).mp h
  simp only [Polynomial.eval_sub,Polynomial.eval_mul]
  grind only
end


end A62U5.Verify
