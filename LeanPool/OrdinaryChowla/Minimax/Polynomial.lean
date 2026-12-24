/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Track
public import LeanPool.OrdinaryChowla.Transport.Affine
public import LeanPool.OrdinaryChowla.OrbitNet.Orbit

/-! # The multiplicative group of polynomial trajectories as a track -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Minimax

variable {V : Type} [LieRing V] [LieAlgebra ℚ V] {s : ℕ}
  (F : NilpotentLieFiltration V s) (Γ : Subgroup F.Group) [M : MetricSpace (F.Group ⧸ Γ)]

/-- Track given by polynomial orbits read modulo the lattice. -/
def polynomial : Track where
  G := Transport.Orbit F
  X := F.Group ⧸ Γ
  read g n := OrbitNet.point F Γ g n
  d := dist
  nonneg _ _ := dist_nonneg
  L := Transport.progression F
  sample p b g n := by
    unfold OrbitNet.point
    rw [Transport.progression_eval, Nat.cast_add, Nat.cast_mul]

theorem polynomial_eval (p : ℕ) (b : Fin p) (g : Transport.Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) ((polynomial F Γ).L p b g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => b.val + p * n) g :=
  Transport.progression_eval _ _ _ _

theorem polynomial_log (p : ℕ) (b : Fin p) (g : Transport.Orbit F) :
    ((polynomial F Γ).L p b g : Transport.Orbit F).log =
      weightedDilation (fun _ : Unit => 1) (p : ℚ)
        (translate (fun _ => (b.val : ℚ)) g.log) :=
  Transport.progression_log _ _ _

end Chowla.Minimax
