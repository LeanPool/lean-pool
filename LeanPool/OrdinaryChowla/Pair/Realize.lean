/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Pair.Children
public import LeanPool.OrdinaryChowla.LocalLift.ProjectionBounds
public import LeanPool.OrdinaryChowla.MarkedGraph.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Realize -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

/-- Uniform exponent supplied by the affine extension theorem. -/
def affineExponent (s : ℕ) : ℕ := Classical.choose (affine_extension s)

lemma affineExponent_two (s : ℕ) : 2 ≤ affineExponent s :=
  (Classical.choose_spec (affine_extension s)).1

/-- A projected row can only realize a trajectory in the actual
projected image, since affine substitution on trajectories is invertible. -/
theorem Data.row_range (A : Data D B π k u) {p : ℕ} (b : Fin p)
    (a : Paths D.filtration) (x : Paths B.filtration)
    (ha : A.orbit.π a = progression B.filtration.realification p b x) :
    x ∈ A.orbit.π.range := by
  let y := Transport.reverse D.filtration.realification p b a
  refine ⟨y, Transport.progression_injective B.filtration.realification p b ?_⟩
  rw [← A.affine.proj_line]
  have hy : A.affine.line b y = a := Transport.progression_reverse b a
  rw [hy]
  exact ha

/-- Lift the global projected pair, then extend the particular local
row. The right-hand factor only needs to match the cosets rowwise. -/
theorem realizes_global {X Y : ℕ} {l x : ℝ}
    (A : Data D B π (k + 1) u) (hu : 1 ≤ u) (hul : u ≤ l) (hl : liftHeight s u ≤ l)
    (ha : power (affineExponent s) l ≤ x) (hlx : l ≤ x)
    (hH : 0 < H) (hP : Real.exp x < P)
    (hX : (X : ℝ) ≤ Real.exp u) (hY : (Y : ℝ) ≤ Real.exp l)
    (z : Paths B.filtration × Paths B.filtration)
    (hz : Quality B.filtration B.basis ((P : ℝ) * H) X z.1 z.2) :
    Realizes (A.mono le_rfl (hul.trans hlx)) P H (Quality D.filtration D.basis H Y) z := by
  intro p hp b a r har h₁ h₂
  obtain ⟨_, r₀, _, hr₀, _, m, hm, hm', hg⟩ :=
    A.quality_lift (by positivity) hX (A.row_range b a z.1 h₁) (A.row_range b r z.2 h₂) hz
  have hu₀ := zero_le_one.trans hu
  have hm₁ : (m : ℝ) ≤ Real.exp (liftHeight s u) :=
    (Nat.cast_le.mpr hm').trans (Transport.cap_upper (mapExponent s)
      (hu₀.trans (sectionHeight_ge hu₀)))
  have hg₀ : Transport.SmallGrid D.filtration D.basis l r₀ :=
    ⟨m, hm, hm₁.trans (Real.exp_le_exp.mpr hl), hg⟩
  have hp' : Real.exp (power (affineExponent s) l) < P :=
    (Real.exp_le_exp.mpr ha).trans_lt hP
  obtain ⟨a', r', ha', hr', hrow, hread, Z, hZ, hquality⟩ :=
    (Classical.choose_spec (affine_extension s)).2 (hu.trans hul) (A.mono le_rfl hul)
      P H p hH hp' hp b a r Y hY har z.1 z.2 h₁ h₂ r₀ hr₀ hg₀
  exact ⟨a', r', ha', hr', hrow, hread, Z, hZ.trans (Real.exp_le_exp.mpr ha), hquality⟩

end Chowla.LocalLift
