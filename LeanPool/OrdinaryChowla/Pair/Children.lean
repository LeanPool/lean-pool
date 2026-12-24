/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Power
public import LeanPool.OrdinaryChowla.LocalLift.Lattices
public import LeanPool.OrdinaryChowla.Transport.Products
public import LeanPool.OrdinaryChowla.Freeze.Distortion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Children -/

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

/-- Polynomial paths in the realified filtration. -/
abbrev Paths {V : Type} [LieRing V] [LieAlgebra ℚ V]
    (F : NilpotentLieFiltration V s) := Transport.Orbit F.realification

/-- Map from polynomial paths in the subgroup to paths in the ambient group. -/
def subgroupPaths (D : RationalFilteredNilmanifold L s d) (K : LieSubalgebra ℚ L) :
    Paths (D.filtration.restrictLieSubalgebra K) →* Paths D.filtration :=
  Direct.projectOrbit (D.filtration.restrictLieSubalgebra K) D.filtration
    K.incl (fun _ _ h => h)

/-- The extensions can depend on the prime and the row. The quality
parameter may also vary, provided the logarithmic bound is uniform. -/
def Realizes (A : Data D B π (k + 1) u) (P H : ℕ)
    (new : Transport.Bound (Paths D.filtration))
    (z : Paths B.filtration × Paths B.filtration) : Prop :=
  ∀ p ∈ Law.primes P, ∀ (b : Fin p) (a r : Paths D.filtration), new a r →
    A.orbit.π a = progression B.filtration.realification p b z.1 →
    A.orbit.π r = progression B.filtration.realification p b z.2 →
    ∃ a' r', A.orbit.π a' = z.1 ∧ A.orbit.π r' = z.2 ∧ A.affine.line b a' = a ∧
      (∀ j, A.orbit.read (A.affine.line b r') j = A.orbit.read r j) ∧
      ∃ X : ℕ, (X : ℝ) ≤ Real.exp u ∧ Quality D.filtration D.basis (↑(P * H)) X a' r'

/-- A single global child for one denominator, with a fixed trajectory
group and an arbitrary new readout space. -/
def LatticeChild {J : Type} [Group J] (A : Data D B π (k + 1) u)
    (ι : J →* Paths D.filtration) (g : Paths B.filtration) (P H Q Q' m : ℕ) (q : ℝ) : Prop :=
  ∃ (Y : Type) (R : Orbit (Paths B.filtration) J Y),
    (∀ t, R.π t = A.orbit.π (ι t)) ∧
    (∀ p : ℕ, ∀ b : Fin p, A.affine.Row ι R b) ∧
    Ranked s k P H q (R.problem (progression B.filtration.realification) g (P * H) Q') ∧
    ∀ a r : Paths D.filtration,
      D.filtration.PolynomialSlowBound D.basis Freeze.wt (fun _ => (↑(P * H))) (Real.exp u)
        (Freeze.orbitCoord D a) →
      D.filtration.PolynomialRationalGrid D.basis Freeze.wt m (Freeze.orbitCoord D r) →
      Pulls A.orbit ι R (P * H) Q Q' a r

/-- Fix all the children first, indexed by positive integers up to the
exponential budget. Each row uses its actual grid denominator. -/
theorem children_of_denominators {J : Type} [Group J] (A : Data D B π (k + 1) u)
    (ι : J →* Paths D.filtration) (g : Paths B.filtration)
    (z : Paths B.filtration × Paths B.filtration)
    (new : Transport.Bound (Paths D.filtration)) (hε : 0 ≤ ε)
    (hN : 0 < P * H) (realize : Realizes A P H new z)
    (child : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp u →
      LatticeChild A ι (rem g z) P H Q Q' m q) :
    A.orbit.Children (progression B.filtration.realification) g (P * H) Q P ι
      new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  classical
  let I := Fin ⌊Real.exp u⌋₊
  have hi (i : I) := child (i.val + 1) (Nat.succ_pos _)
    ((Nat.cast_le.mpr i.isLt).trans (Nat.floor_le (Real.exp_pos u).le))
  unfold LatticeChild at hi
  choose Y R hproj hrow hrank hpull using hi
  have hw : Fintype.card I ≤ ⌈Real.exp u⌉₊ := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le (α := ℝ)).mp
      ((Nat.floor_le (Real.exp_pos u).le).trans (Nat.le_ceil _))
  refine Orbit.Affine.children A.affine hε hw R hproj (fun p _ b i => hrow i p b)
    hrank ?_
  intro p hp b a r hnew ha hr
  obtain ⟨a', r', ha', hr', hl, hc, X, hX, hs, m, hm, hm', hg⟩ := realize p hp b a r hnew ha hr
  have hm₀ := Nat.le_floor ((Nat.cast_le.mpr hm').trans hX)
  let i : I := ⟨m - 1, by omega⟩
  have hg' : D.filtration.PolynomialRationalGrid D.basis Freeze.wt (i.val + 1)
      (Freeze.orbitCoord D r') := by
    rw [show i.val + 1 = m by exact Nat.sub_add_cancel hm]
    exact Transport.wrapped_grid.mp hg
  refine ⟨a', r', ha', hr', hl, hc, i, hpull i a' r' ?_ hg'⟩
  have hn : 0 < (↑(P * H) : ℝ) := Nat.cast_pos.mpr hN
  exact D.filtration.polynomialSlowBound_mono D.basis Freeze.wt (fun _ => (↑(P * H)))
    (fun _ => hn) hX _ ((Transport.wrapped_slow hn).mp hs)

end Chowla.LocalLift
