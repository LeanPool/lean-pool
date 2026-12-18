/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Polynomial
public import LeanPool.OrdinaryChowla.Direct.Geometry

/-! # The track of a native rational filtered nilmanifold -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct NNReal

namespace Chowla.Minimax
open Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} (D : Geometry s d)

/-- Trajectories are the original one-variable polynomial orbit group. -/
def track : Track :=
  letI := D.model.metricSpace
  polynomial D.model.filtration.realification D.model.realLattice

theorem track_eval (p : ℕ) (b : Fin p) (g : D.Orbit) (n : ℤ) :
    D.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => n) ((track D).L p b g) =
    D.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => b.val + p * n) g :=
  Transport.progression_eval _ _ _ _

theorem track_log (p : ℕ) (b : Fin p) (g : D.Orbit) :
    ((track D).L p b g : D.Orbit).log =
      weightedDilation (fun _ : Unit => 1) (p : ℚ)
        (translate (fun _ => (b.val : ℚ)) g.log) :=
  Transport.progression_log _ _ _

theorem track_word {q : ℝ} (a : D.Observable q) (g : D.Orbit) (n : ℕ) :
    a.val.observable ((track D).read g n) = Geometry.word a g n := rfl

theorem track_regular {q : ℝ} (a : D.Observable q) :
    Regular (track D).d (Real.exp q) a.val.observable := by
  let := D.model.metricSpace
  have hbound : (a.val.lipBound : ℝ) ≤ Real.exp q := by
    have hb := RationalFilteredNilmanifold.Niltest.observable_budget a.property.1
    linarith only [hb, a.val.normBound.coe_nonneg]
  refine ⟨fun x => (a.val.norm_le x).trans (by exact_mod_cast a.property.2), ?_⟩
  intro x y
  change D.model.Space at x y
  change ‖a.val.observable x - a.val.observable y‖ ≤ Real.exp q * dist x y
  rw [← dist_eq_norm]
  exact (a.val.lipschitz.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right hbound dist_nonneg)

/-- Only the geometry belongs to the admitted class. No orbit or
observable is fixed by this condition. -/
def admitted (s : ℕ) (q : ℝ) (R : Track) : Prop :=
  ∃ d, ∃ D : Geometry s d, D.model.GeometryComplexityLE q ∧ R = track D

theorem track_tests (s : ℕ) (q : ℝ) :
    Track.Tests (admitted s q) (Real.exp q) (NativeWord s q) := by
  rintro _ ⟨d, D, T, hT, hb, rfl⟩
  let a : D.Observable q := ⟨T, hT, hb⟩
  exact ⟨track D, ⟨d, D, hT.1, rfl⟩, T.orbit, T.observable, track_regular D a, fun _ => rfl⟩

end Chowla.Minimax
