/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C179Clock
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_manuscript_headline :
    ∀ (G : Subgroup (Matrix.ProjGenLinGroup (Fin 2) ℝ)) [IsMulTorsionFree ↥G]
      [ProperlyDiscontinuousSMul (↥G) UpperHalfPlane] [CompactSpace (C179Clock.Surface G)]
      (A B : Set UpperHalfPlane),
      ∀ᵐ (z :
        C179Clock.Surface G ×
          C179Clock.Surface
            G) ∂@MeasureTheory.Measure.prod _ _ (C179Clock.surfaceBorel G)
          (C179Clock.surfaceBorel G) (C179Clock.portLaw G A) (C179Clock.portLaw G B),
        ∀ (u v : UpperHalfPlane),
          ⟦u⟧ = z.1 →
            ⟦v⟧ = z.2 →
              ∀ (Δ : Subgroup (Matrix.ProjGenLinGroup (Fin 2) ℝ)) [IsMulTorsionFree ↥Δ]
                [ProperlyDiscontinuousSMul (↥Δ) UpperHalfPlane]
                [CompactSpace (C179Clock.Surface Δ)] (D t : ℝ),
                C179Clock.diameterLe Δ D →
                  0 ≤ D →
                    0 ≤ t →
                      ∀ (oriented : Bool),
                        (oriented = Bool.true → C179Clock.orientationPreserving Δ) →
                          ∀ (a b : UpperHalfPlane) (P Q : Polynomial ℝ),
                            P.natDegree ≤ 2 →
                              Q.natDegree ≤ 2 →
                                (∀ (x : ℝ),
                                    0 ≤ x →
                                      0 <
                                        Polynomial.eval x
                                          ((Polynomial.derivative :
                                              Polynomial ℝ → Polynomial ℝ)
                                            P)) →
                                  (∀ (x : ℝ),
                                      0 ≤ x →
                                        0 <
                                          Polynomial.eval x
                                            ((Polynomial.derivative :
                                                Polynomial ℝ → Polynomial ℝ)
                                              Q)) →
                                    (fun (x : ℝ) ↦ Polynomial.eval x Q) ''
                                          (C179Clock.arrivals Δ a b ∩
                                            Set.Icc t
                                              (t +
                                                if oriented = Bool.true then 26 * D
                                                else 50 * D)) ⊆
                                        (fun (x : ℝ) ↦ Polynomial.eval x P) ''
                                          C179Clock.arrivals G u v →
                                      Set.EqOn (β := ℝ) (fun (x : ℝ) ↦ Polynomial.eval x P)
                                        (fun (x : ℝ) ↦ Polynomial.eval x Q) (Set.Ici 0) :=
  _root_.C179Clock.manuscript_headline
