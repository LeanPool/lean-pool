/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PersistentSOS.Main
public import LeanPool.PersistentSOS.UniqueMain
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_persistent_failure :
    ∀ {σ a b : ℝ},
      0 < σ →
        0 < a →
          0 < b →
            (∀ (z : Fin 14 → ℝ),
                PersistentSOS.minimumValue σ a b ≤ PersistentSOS.objective σ a b z) ∧
              PersistentSOS.objective σ a b
                    (PersistentSOS.axis (PersistentSOS.minimizingRadius σ a b)) =
                  PersistentSOS.minimumValue σ a b ∧
                ¬PersistentSOS.IsSOS
                    (HSub.hSub (β := MvPolynomial (Fin 14) ℝ)
                      (PersistentSOS.quarticPoly σ a b)
                      ((MvPolynomial.C : ℝ → MvPolynomial (Fin 14) ℝ)
                          (PersistentSOS.minimumValue σ a b) :
                        MvPolynomial (Fin 14) ℝ)) :=
  _root_.PersistentSOS.persistent_failure

public theorem problem_unique_persistent_failure :
    ∀ {σ a b : ℝ},
      0 < σ →
        0 < a →
          0 < b →
            (∀ (z : Fin 14 → ℝ),
                PersistentSOS.minimumValue σ a b ≤ PersistentSOS.uniqueObjective σ a b z) ∧
              (∀ (z : Fin 14 → ℝ),
                  PersistentSOS.uniqueObjective σ a b z = PersistentSOS.minimumValue σ a b ↔
                    z = PersistentSOS.axis (PersistentSOS.minimizingRadius σ a b)) ∧
                (Matrix.PosDef (n := Fin 14) (R := ℝ) fun (i j : Fin 14) ↦
                    (MvPolynomial.eval
                          (PersistentSOS.axis (PersistentSOS.minimizingRadius σ a b)) :
                        MvPolynomial (Fin 14) ℝ → ℝ)
                      ((MvPolynomial.pderiv j :
                            MvPolynomial (Fin 14) ℝ → MvPolynomial (Fin 14) ℝ)
                          ((MvPolynomial.pderiv i :
                              MvPolynomial (Fin 14) ℝ → MvPolynomial (Fin 14) ℝ)
                            (PersistentSOS.uniqueQuarticPoly σ a b)) :
                        MvPolynomial (Fin 14) ℝ)) ∧
                  ¬PersistentSOS.IsSOS
                      (HSub.hSub (β := MvPolynomial (Fin 14) ℝ)
                        (PersistentSOS.uniqueQuarticPoly σ a b)
                        ((MvPolynomial.C : ℝ → MvPolynomial (Fin 14) ℝ)
                            (PersistentSOS.minimumValue σ a b) :
                          MvPolynomial (Fin 14) ℝ)) :=
  _root_.PersistentSOS.unique_persistent_failure
