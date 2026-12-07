/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FiniteCovariantStinespring
public import LeanPool.CyclicCompressionKMS.C126HaarOrbitDataDraft

/-!
# C126 DRE1: ordinary continuous environment for the canonical finite dilation

The source and target are the accepted ordinary continuous unitary Rep objects.
The environment is explicitly conjugate(target) tensor source. Its group law
and continuity are proved, and its dilation is the fixed canonical sqrt-Choi
constructor. No minimal Kraus space or continuous Kraus-basis choice is used.
-/

@[expose] public section

noncomputable section
namespace C126ContinuousCovariantStinespring

open C126TypedCyclicPhysicalRealization C126ActualChoiCovariance
open C126FiniteCovariantStinespring C126HaarOrbitDataDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {G A B I : Type} [Group G] [TopologicalSpace G]
  [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]

/-- The fixed environment representation: conjugate target tensor source.
This is an ordinary representation, not an adjoint or projective action. -/
def environmentRep (U : Rep G A) (V : Rep G B) : Rep G (B × A) where
  matrix g := (V.matrix g).map star ⊗ₖ U.matrix g
  one := by
    rw [V.one, U.one, entrywise_conj_one, Matrix.one_kronecker_one]
  mul g k := by
    rw [V.mul, U.mul, entrywise_conj_mul, Matrix.mul_kronecker_mul]
  unitary g := by
    have hV : ((V.matrix g).map star)ᴴ * (V.matrix g).map star = 1 := by
      rw [← entrywise_conj_adjoint, ← entrywise_conj_mul,
        (V.unitary g).1, entrywise_conj_one]
    have hl : ((V.matrix g).map star ⊗ₖ U.matrix g)ᴴ *
        ((V.matrix g).map star ⊗ₖ U.matrix g) = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        hV, (U.unitary g).1, Matrix.one_kronecker_one]
    exact ⟨hl, mul_eq_one_comm.mp hl⟩
  continuous := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    change Continuous (fun g => star (V.matrix g x.1 y.1) * U.matrix g x.2 y.2)
    exact (((continuous_apply y.1).comp ((continuous_apply x.1).comp V.continuous)).star).mul
      ((continuous_apply y.2).comp ((continuous_apply x.2).comp U.continuous))

/-- Explicit equality to the entrywise conjugate Choi rotation fixes every
representation orientation used by the fixed-unitary theorem. -/
theorem environmentRep_matrix (U : Rep G A) (V : Rep G B) (g : G) :
    (environmentRep U V).matrix g = (choiRotation (U.matrix g) (V.matrix g)).map star := by
  ext x y
  rcases x with ⟨b,i⟩
  rcases y with ⟨c,j⟩
  simp only [environmentRep, choiRotation, Matrix.kronecker_apply, Matrix.map_apply,
    star_mul, star_star]
  ring

/-- The same D intertwines at every group element; no g-dependent dilation or
Kraus basis is selected. -/
theorem canonicalDilation_group_intertwines (K : I → Rect B A)
    (U : Rep G A) (V : Rep G B)
    (hcov : ∀ g (X : Rect A A),
      applyKraus K (U.matrix g * X * (U.matrix g)ᴴ) =
        V.matrix g * applyKraus K X * (V.matrix g)ᴴ) (g : G) :
    (V.matrix g ⊗ₖ (environmentRep U V).matrix g) * canonicalDilation K =
      canonicalDilation K * U.matrix g := by
  rw [environmentRep_matrix]
  exact canonicalDilation_intertwines K (U.matrix g) (V.matrix g)
    (U.unitary g).1 (U.unitary g).2 (V.unitary g).1 (hcov g)

/-- Universal finite operational constructor from arbitrary complete K and its
all-input covariance under ordinary continuous source/target representations.
The environment is B×A; the channel realization quantifies over ALL complex X. -/
theorem exists_continuous_covariant_stinespring (K : I → Rect B A) (hK : Complete K)
    (U : Rep G A) (V : Rep G B)
    (hcov : ∀ g (X : Rect A A),
      applyKraus K (U.matrix g * X * (U.matrix g)ᴴ) =
        V.matrix g * applyKraus K X * (V.matrix g)ᴴ) :
    ∃ (W : Rep G (B × A)) (D : Rect (B × (B × A)) A),
      W = environmentRep U V ∧ D = canonicalDilation K ∧
      Dᴴ * D = 1 ∧
      (∀ X : Rect A A, traceRight (D * X * Dᴴ) = applyKraus K X) ∧
      (∀ g, (V.matrix g ⊗ₖ W.matrix g) * D = D * U.matrix g) := by
  exact ⟨environmentRep U V, canonicalDilation K, rfl, rfl,
    canonicalDilation_isometry K hK, canonicalDilation_realizes K,
    canonicalDilation_group_intertwines K U V hcov⟩

end C126ContinuousCovariantStinespring
