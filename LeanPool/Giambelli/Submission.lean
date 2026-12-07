/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Giambelli.Basic
public import LeanPool.Giambelli.Schur
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_diagramSchurPoly_eq_det_hook.{u_1} :
    ∀ {R : Type u_1} [CommRing R] (N : ℕ) (μ : YoungDiagram),
      Eq (α := MvPolynomial (Fin N) R) (TauCeti.diagramSchurPoly N R μ)
        (Matrix.det (n := Fin (Giambelli.frobeniusRank μ))
          ((Matrix.of :
              (Fin (Giambelli.frobeniusRank μ) →
                  Fin (Giambelli.frobeniusRank μ) → MvPolynomial (Fin N) R) →
                Matrix (Fin (Giambelli.frobeniusRank μ)) (Fin (Giambelli.frobeniusRank μ))
                  (MvPolynomial (Fin N) R))
            fun (i j : Fin (Giambelli.frobeniusRank μ)) ↦
            TauCeti.diagramSchurPoly N R
              (Giambelli.hookDiagram (Giambelli.arm μ (↑i : ℕ))
                (Giambelli.leg μ (↑j : ℕ))))) :=
  _root_.Giambelli.diagramSchurPoly_eq_det_hook

public theorem problem_schurPoly_eq_det_hook.{u_1, u_2} :
    ∀ {R : Type u_1} [CommRing R] (σ : Type u_2) [Fintype σ] {n : ℕ}
      (μ : n.Partition),
      Eq (α := MvPolynomial σ R) (TauCeti.schurPoly σ R μ)
        (Matrix.det (n := Fin (Giambelli.frobeniusRank (YoungDiagram.ofPartition μ)))
          ((Matrix.of :
              (Fin (Giambelli.frobeniusRank (YoungDiagram.ofPartition μ)) →
                  Fin (Giambelli.frobeniusRank (YoungDiagram.ofPartition μ)) →
                    MvPolynomial σ R) →
                Matrix (Fin (Giambelli.frobeniusRank (YoungDiagram.ofPartition μ)))
                  (Fin (Giambelli.frobeniusRank (YoungDiagram.ofPartition μ)))
                  (MvPolynomial σ R))
            fun (i j : Fin (Giambelli.frobeniusRank (YoungDiagram.ofPartition μ))) ↦
            TauCeti.schurPoly σ R (n :=
              (Giambelli.hookDiagram (Giambelli.arm (YoungDiagram.ofPartition μ) (↑i : ℕ))
                  (Giambelli.leg (YoungDiagram.ofPartition μ) (↑j : ℕ))).card)
              (TauCeti.shapePartition
                (Giambelli.hookDiagram (Giambelli.arm (YoungDiagram.ofPartition μ) (↑i : ℕ))
                  (Giambelli.leg (YoungDiagram.ofPartition μ) (↑j : ℕ)))))) :=
  _root_.Giambelli.schurPoly_eq_det_hook

public theorem problem_giambelli_jt'.{u_1} :
    ∀ {R : Type u_1} [CommRing R] {h e : ℤ → R},
      Giambelli.HEPair h e →
        ∀ {n : ℕ} {lam : Fin n → ℕ},
          Antitone lam →
            Giambelli.jt h lam =
              Matrix.det (n := Fin (Giambelli.durfee lam))
                ((Matrix.of :
                    (Fin (Giambelli.durfee lam) → Fin (Giambelli.durfee lam) → R) →
                      Matrix (Fin (Giambelli.durfee lam)) (Fin (Giambelli.durfee lam)) R)
                  fun (i j : Fin (Giambelli.durfee lam)) ↦
                  Giambelli.jt h (n := Giambelli.frobB lam (↑j : ℕ) + 1)
                    (Giambelli.hookShape (Giambelli.frobA lam (↑i : ℕ))
                      (Giambelli.frobB lam (↑j : ℕ)))) :=
  _root_.Giambelli.giambelli_jt'
