/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Progression
public import LeanPool.OrdinaryChowla.Vertical.Test
public import LeanPool.OrdinaryChowla.MarkedGraph.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Statement -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ}

/-- Product of two copies of the rational model. -/
abbrev square (G : Geometry s d) := RationalFilteredNilmanifold.pi (fun _ : Bool => G.model)

/-- Polynomial paths on the realification of the product model. -/
abbrev JointPath (G : Geometry s d) := PolyGroup (square G).filtration.realification

/-- The projected polynomial logarithm is the specified one, including
its constant term.  The center b is in cofactor coordinates. -/
def Aligned (G : Geometry s d) (g : JointPath G) (i : Bool) (b q : ℕ) (A : Nil G) : Prop :=
  VectorPolynomial.map
    ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
      g.coord.val = (pull G.model.filtration.realification (↑(q * b) : ℚ) q
        (traj G.model A)).coord.val

/-- Neither copy of the center is entirely contained in `K`. -/
def Excludes {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (K : LieSubalgebra ℚ (Bool → L)) : Prop :=
  ∀ i : Bool, ¬∀ x : L, x ∈ LieAlgebra.center ℚ L → (Pi.single i x : Bool → L) ∈ K

/-- A comparison on one edge. The first endpoint is the false coordinate
at q(b+t), the second the true coordinate at p(b+t). -/
def Compared (G : Geometry s d) (h u v p q : ℕ) (A D : Nil G) (H R : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q * b ∧ q * b < u + h ∧ v ≤ p * b ∧ p * b < v + h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (g : JointPath G),
      Small (square G) K R ∧ Excludes K ∧ Split (square G) g K H R ∧
      Aligned G g false b q A ∧ Aligned G g true b p D

theorem Compared.mono {G : Geometry s d} {h u v p q : ℕ} {A D : Nil G} {H R R' : ℝ}
    (ha : Compared G h u v p q A D H R) (hH : 0 < H) (hR : R ≤ R') :
    Compared G h u v p q A D H R' := by
  obtain ⟨b, h₁, h₂, h₃, h₄, K, g, hK, hE, hS, hA, hD⟩ := ha
  exact ⟨b, h₁, h₂, h₃, h₄, K, g, hK.mono _ hR, hE, hS.mono _ hH hR, hA, hD⟩

/-- A large overlap of two vertical tests yields a controlled comparison of their paths. -/
def Comparison (s C : ℕ) : Prop :=
  ∀ {d h u v N p q : ℕ} {Q r δ : ℝ} {G : Geometry s d} {f g : Word} {A D : Nil G},
    ∀ (w : Fin d → ℕ),
    (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
    Native G h r u f A → Native G h r v g D → VerticalTest A → VerticalTest D →
    0 < Q → Q ≤ q → 2 ≤ r → exp (-r) ≤ δ → exp ((r + C) ^ C) ≤ width h Q →
    δ * width h Q ≤ ‖overlap N f g p q‖ →
    Compared G h u v p q A D (width h Q) ((r + C) ^ C)

end Chowla.Pair
