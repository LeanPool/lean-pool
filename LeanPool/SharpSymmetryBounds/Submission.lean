/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SharpSymmetryBounds.Theorem1
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sharp_bounds :
    ∀ (f : MvPolynomial (Fin 2) ℝ),
      Irreducible (M := MvPolynomial (Fin 2) ℂ)
          ((MvPolynomial.map Complex.ofRealHom :
                MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℂ)
              f :
            MvPolynomial (Fin 2) ℂ) →
        2 ≤ f.totalDegree →
          (SharpSymmetryBounds.realCurve f).Infinite →
            (∀ (c : ℂ) (R : ℝ),
                0 < R → SharpSymmetryBounds.realCurve f ≠ Metric.sphere c R) →
              (SharpSymmetryBounds.symmetries (SharpSymmetryBounds.realCurve f)).Finite ∧
                (∃ (g : ℂ ≃ᵢ ℂ),
                    SharpSymmetryBounds.directSymmetries (SharpSymmetryBounds.realCurve f) =
                      Set.range fun (n : ℤ) ↦ g ^ n) ∧
                  (SharpSymmetryBounds.directSymmetries
                          (SharpSymmetryBounds.realCurve f)).ncard ≤
                      Max.max f.totalDegree (2 * f.totalDegree - 4) ∧
                    (SharpSymmetryBounds.symmetries
                          (SharpSymmetryBounds.realCurve f)).ncard ≤
                      2 * f.totalDegree :=
  _root_.SharpSymmetryBounds.sharp_bounds

public theorem problem_rotation_bound_sharp :
    ∀ (d : ℕ),
      2 ≤ d →
        ∃ (f : MvPolynomial (Fin 2) ℝ),
          Irreducible (M := MvPolynomial (Fin 2) ℂ)
              ((MvPolynomial.map Complex.ofRealHom :
                    MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℂ)
                  f :
                MvPolynomial (Fin 2) ℂ) ∧
            f.totalDegree = d ∧
              (SharpSymmetryBounds.realCurve f).Infinite ∧
                (∀ (c : ℂ) (R : ℝ),
                    0 < R → SharpSymmetryBounds.realCurve f ≠ Metric.sphere c R) ∧
                  (SharpSymmetryBounds.directSymmetries
                        (SharpSymmetryBounds.realCurve f)).ncard =
                    Max.max d (2 * d - 4) :=
  _root_.SharpSymmetryBounds.rotation_bound_sharp

public theorem problem_full_bound_sharp :
    ∀ (d : ℕ),
      2 ≤ d →
        ∃ (f : MvPolynomial (Fin 2) ℝ),
          Irreducible (M := MvPolynomial (Fin 2) ℂ)
              ((MvPolynomial.map Complex.ofRealHom :
                    MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℂ)
                  f :
                MvPolynomial (Fin 2) ℂ) ∧
            f.totalDegree = d ∧
              (SharpSymmetryBounds.realCurve f).Infinite ∧
                (∀ (c : ℂ) (R : ℝ),
                    0 < R → SharpSymmetryBounds.realCurve f ≠ Metric.sphere c R) ∧
                  (SharpSymmetryBounds.symmetries (SharpSymmetryBounds.realCurve f)).ncard =
                    2 * d :=
  _root_.SharpSymmetryBounds.full_bound_sharp

public theorem problem_equality_classification :
    ∀ (f : MvPolynomial (Fin 2) ℝ),
      Irreducible (M := MvPolynomial (Fin 2) ℂ)
          ((MvPolynomial.map Complex.ofRealHom :
                MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℂ)
              f :
            MvPolynomial (Fin 2) ℂ) →
        5 ≤ f.totalDegree →
          (SharpSymmetryBounds.realCurve f).Infinite →
            (∀ (c : ℂ) (R : ℝ),
                0 < R → SharpSymmetryBounds.realCurve f ≠ Metric.sphere c R) →
              (SharpSymmetryBounds.directSymmetries
                      (SharpSymmetryBounds.realCurve f)).ncard =
                  2 * f.totalDegree - 4 →
                ∃ (a : ℂ) (b : ℂ) (α : ℂ),
                  a ≠ 0 ∧
                    ‖α‖ = 1 ∧
                      α.im ≠ 0 ∧
                        (fun (z : ℂ) ↦ a * z + b) '' SharpSymmetryBounds.realCurve f =
                          SharpSymmetryBounds.extremalCurve (f.totalDegree - 2) α :=
  _root_.SharpSymmetryBounds.equality_classification

public theorem problem_family_attains_bound :
    ∀ (m : ℕ),
      3 ≤ m →
        ∀ (α : ℂ),
          α.im ≠ 0 →
            ∃ (f : MvPolynomial (Fin 2) ℝ),
              Irreducible (M := MvPolynomial (Fin 2) ℂ)
                  ((MvPolynomial.map Complex.ofRealHom :
                        MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℂ)
                      f :
                    MvPolynomial (Fin 2) ℂ) ∧
                f.totalDegree = m + 2 ∧
                  SharpSymmetryBounds.realCurve f = SharpSymmetryBounds.extremalCurve m α ∧
                    (SharpSymmetryBounds.realCurve f).Infinite ∧
                      (∀ (c : ℂ) (R : ℝ),
                          0 < R → SharpSymmetryBounds.realCurve f ≠ Metric.sphere c R) ∧
                        (SharpSymmetryBounds.directSymmetries
                              (SharpSymmetryBounds.realCurve f)).ncard =
                          2 * m :=
  _root_.SharpSymmetryBounds.family_attains_bound
