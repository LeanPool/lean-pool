/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FiniteSignSynthesis
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Exact atom-sign and final-coordinate polynomial interfaces for the original
quantifier-free rational polynomial syntax. These lemmas are independent of the
generic CH sign-table theorem. -/

@[expose] public section



noncomputable section

namespace C149.PolynomialFormulaSigns

open C149.RealPolynomialMatrixEncoding Polynomial

/-- Rational multivariate polynomials for the variable-domain encoding. -/
abbrev QPoly (σ : Type*) := C149.RealPolynomialMatrixEncoding.Poly σ

/-- List the difference `p - q` for each atomic comparison in traversal order. -/
def atoms {σ : Type*} : Formula σ → List (QPoly σ)
  | .truth => []
  | .eq p q => [p - q]
  | .le p q => [p - q]
  | .lt p q => [p - q]
  | .neg f => atoms f
  | .conj f g => atoms f ++ atoms g
  | .disj f g => atoms f ++ atoms g

private theorem eq_zero_iff_of_sign_eq {a b : ℝ}
    (h : SignType.sign a = SignType.sign b) : a = 0 ↔ b = 0 := by
  calc
    a = 0 ↔ SignType.sign a = 0 := sign_eq_zero_iff.symm
    _ ↔ SignType.sign b = 0 := by rw [h]
    _ ↔ b = 0 := sign_eq_zero_iff

private theorem le_zero_iff_of_sign_eq {a b : ℝ}
    (h : SignType.sign a = SignType.sign b) : a ≤ 0 ↔ b ≤ 0 := by
  calc
    a ≤ 0 ↔ SignType.sign a ≤ 0 := sign_nonpos_iff.symm
    _ ↔ SignType.sign b ≤ 0 := by rw [h]
    _ ↔ b ≤ 0 := sign_nonpos_iff

private theorem lt_zero_iff_of_sign_eq {a b : ℝ}
    (h : SignType.sign a = SignType.sign b) : a < 0 ↔ b < 0 := by
  calc
    a < 0 ↔ SignType.sign a = -1 := sign_eq_neg_one_iff.symm
    _ ↔ SignType.sign b = -1 := by rw [h]
    _ ↔ b < 0 := sign_eq_neg_one_iff

theorem holds_iff_of_atom_signs {σ : Type*} (f : Formula σ)
    (x y : σ → ℝ)
    (h : ∀ p ∈ atoms f, SignType.sign (peval x p) = SignType.sign (peval y p)) :
    f.Holds x ↔ f.Holds y := by
  induction f with
  | truth => rfl
  | eq p q =>
      simpa only [Formula.Holds, map_sub, sub_eq_zero] using
        eq_zero_iff_of_sign_eq (h (p-q) (by simp [atoms]))
  | le p q =>
      simpa only [Formula.Holds, map_sub, sub_nonpos] using
        le_zero_iff_of_sign_eq (h (p-q) (by simp [atoms]))
  | lt p q =>
      simpa only [Formula.Holds, map_sub, sub_neg] using
        lt_zero_iff_of_sign_eq (h (p-q) (by simp [atoms]))
  | neg f ih => exact not_congr (ih h)
  | conj f g ihf ihg =>
      exact and_congr
        (ihf (fun p hp => h p (by simp [atoms, hp])))
        (ihg (fun p hp => h p (by simp [atoms, hp])))
  | disj f g ihf ihg =>
      exact or_congr
        (ihf (fun p hp => h p (by simp [atoms, hp])))
        (ihg (fun p hp => h p (by simp [atoms, hp])))

theorem atom_signs_of_map_eq {σ : Type*} (ps : List (QPoly σ))
    (x y : σ → ℝ)
    (h : ps.map (fun p => SignType.sign (peval x p)) =
      ps.map (fun p => SignType.sign (peval y p))) :
    ∀ p ∈ ps, SignType.sign (peval x p) = SignType.sign (peval y p) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have hh := List.cons.inj h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hh.1
      · exact ih hh.2 q hq

theorem holds_iff_of_atom_row_eq {σ : Type*} (f : Formula σ)
    (x y : σ → ℝ)
    (h : (atoms f).map (fun p => SignType.sign (peval x p)) =
      (atoms f).map (fun p => SignType.sign (peval y p))) :
    f.Holds x ↔ f.Holds y :=
  holds_iff_of_atom_signs f x y (atom_signs_of_map_eq (atoms f) x y h)

/-- View the final real coordinate as the univariate polynomial variable;
all remaining rational multivariate coordinates become coefficients. -/
def splitVar {σ : Type*} : QPoly (σ ⊕ Unit) →+* Polynomial (QPoly σ) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (MvPolynomial.C : ℚ →+* QPoly σ))
    (Sum.elim (fun i => Polynomial.C (MvPolynomial.X i)) (fun _ => Polynomial.X))

theorem eval_splitVar {σ : Type*} (p : QPoly (σ ⊕ Unit))
    (x : σ → ℝ) (t : ℝ) :
    ((splitVar p).map (peval x)).eval t =
      peval (Sum.elim x (fun _ => t)) p := by
  rw [Polynomial.eval_map]
  have h : (Polynomial.eval₂RingHom (peval x) t).comp splitVar =
      peval (Sum.elim x (fun _ => t)) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [splitVar, peval]
    · intro i
      cases i <;> simp [splitVar, peval]
  exact DFunLike.congr_fun h p

/-- Evaluate each atom in the variables fixed by `x`, leaving its `Unit` variable free. -/
def specializedAtoms {σ : Type*} (f : Formula (σ ⊕ Unit))
    (x : σ → ℝ) : List ℝ[X] :=
  (atoms f).map (fun p => (splitVar p).map (peval x))

theorem specialized_row {σ : Type*} (f : Formula (σ ⊕ Unit))
    (x : σ → ℝ) (t : ℝ) :
    (specializedAtoms f x).map (fun p => SignType.sign (p.eval t)) =
      (atoms f).map
        (fun p => SignType.sign (peval (Sum.elim x (fun _ => t)) p)) := by
  simp [specializedAtoms, List.map_map, Function.comp_def, eval_splitVar]

/-- The only semantic input needed from the generic polynomial sign-table
development is bidirectional realization transfer of complete atom-sign rows. -/
theorem exists_holds_iff_of_row_transfer {σ : Type*} (f : Formula (σ ⊕ Unit))
    (x y : σ → ℝ)
    (hxy : ∀ t : ℝ, ∃ u : ℝ,
      (specializedAtoms f x).map (fun p => SignType.sign (p.eval t)) =
      (specializedAtoms f y).map (fun p => SignType.sign (p.eval u)))
    (hyx : ∀ u : ℝ, ∃ t : ℝ,
      (specializedAtoms f y).map (fun p => SignType.sign (p.eval u)) =
      (specializedAtoms f x).map (fun p => SignType.sign (p.eval t))) :
    (∃ t : ℝ, f.Holds (Sum.elim x (fun _ => t))) ↔
      ∃ u : ℝ, f.Holds (Sum.elim y (fun _ => u)) := by
  constructor
  · rintro ⟨t, ht⟩
    rcases hxy t with ⟨u, hu⟩
    rw [specialized_row, specialized_row] at hu
    exact ⟨u, (holds_iff_of_atom_row_eq f _ _ hu).mp ht⟩
  · rintro ⟨u, hu⟩
    rcases hyx u with ⟨t, ht⟩
    rw [specialized_row, specialized_row] at ht
    exact ⟨t, (holds_iff_of_atom_row_eq f _ _ ht).mp hu⟩


end C149.PolynomialFormulaSigns
