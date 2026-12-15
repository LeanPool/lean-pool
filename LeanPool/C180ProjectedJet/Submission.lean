/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C180ProjectedJet.C180Generic.Readout
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_actual_projected_jet_bank_inverse :
    ∀ {d : ℕ},
      3 ≤ d →
        ∀ (K : Fin d → Fin d → ℝ) (S : Finset (C180.Anchor.Lattice d)),
          C180.Generic.signedLabels S →
            ∃ (R : Finset (C180.Anchor.Lattice d)) (a : ↥S → Bool → C180.Anchor.Lattice d) (p :
              C180.Anchor.Lattice d → Bool),
              R.card = 2 * S.card + 2 * C180.Anchor.maxRayMultiplicity S ∧
                (∀ (h : ↥S), a h Bool.false ≠ a h Bool.true) ∧
                  (∀ (h : ↥S) (q : Bool),
                      ∀ E ∈ C180.Generic.rowSpaces (↑h : C180.Anchor.Lattice d) (a h q), E < ⊤) ∧
                    ∀ (z w : ↥S → ℂ) (g g' : ↥R → ℝ),
                      (∀ (r : ↥R), 0 < g r) →
                        (∀ (r : ↥R), 0 < g' r) →
                          (∀ (r : ↥R),
                              C180.Generic.powerAvg
                                  (C180.Generic.mask S R z (C180.Generic.referenceCoeff p g)
                                    (C180.Anchor.ray (↑r : C180.Anchor.Lattice d))) =
                                C180.Generic.powerAvg
                                  (C180.Generic.mask S R w (C180.Generic.referenceCoeff p g')
                                    (C180.Anchor.ray (↑r : C180.Anchor.Lattice d)))) →
                            (∀ (h : ↥S) (q : Bool),
                                ∀ E ∈ C180.Generic.rowSpaces (↑h : C180.Anchor.Lattice d) (a h q),
                                  C180.Generic.centeredJ3 K
                                      (C180.Generic.mask S R z (C180.Generic.referenceCoeff p g)
                                        E) =
                                    C180.Generic.centeredJ3 K
                                      (C180.Generic.mask S R w (C180.Generic.referenceCoeff p g')
                                        E)) →
                              z = w ∧ g = g' :=
  _root_.C180.Generic.actual_projected_jet_bank_inverse
