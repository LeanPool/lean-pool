/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126RecurrentInclusionTransport

/-!
# C126: stationary faithful support has no leakage

The faithful invertible factor is discharged by the separate positive-definite
wrapper using the accepted PSD purification factor. Construction of the recurrent
support and faithful mixture remains upstream. Guarded compilation and ordinary
fully rooted axiom audits are recorded in the accompanying focused-run packet.
-/

@[expose] public section

open scoped ComplexOrder Kronecker
open Matrix C126RecurrentInclusionTransport

namespace C126StationarySupportNoLeakageCore

variable {C R E : Type*} [Fintype C] [Fintype R] [Fintype E]
  [DecidableEq C] [DecidableEq R] [DecidableEq E]

/-- The complement of the support matrix, an orthogonal projection for an isometric inclusion. -/
def supportComplement (J : Matrix C R ℂ) : Op C := 1 - support J

/-- The component of the dilation on the given input support that lands outside that support in the
output. -/
def leakage (J : Matrix C R ℂ) (W : Matrix (C × E) C ℂ) :
    Matrix (C × E) R ℂ := lift (E := E) (supportComplement J) * W * J

/-- The explicit restriction, with the product coordinates left unchanged. -/
def restrictedDilation (J : Matrix C R ℂ) (W : Matrix (C × E) C ℂ) :
    Matrix (R × E) R ℂ := lift (E := E) Jᴴ * W * J

omit [Fintype E] in
/-- Only additivity is needed to split the output identity. -/
theorem lift_add {m n : Type*} (A B : Matrix m n ℂ) :
    lift (E := E) (A + B) = lift A + lift B := by
  unfold lift
  exact Matrix.add_kronecker A B (1 : Op E)

theorem supportComplement_projection (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) :
    OrthogonalProjection (supportComplement J) := by
  have hp := support_projection J hJ
  constructor
  · simp only [supportComplement, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hp.1]
  · simp only [supportComplement, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hp.2, sub_self, sub_zero]

theorem supportComplement_mul_inclusion (J : Matrix C R ℂ)
    (hJ : Jᴴ * J = 1) : supportComplement J * J = 0 := by
  simp only [supportComplement, support, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, hJ, Matrix.mul_one, sub_self]

omit [DecidableEq C] [DecidableEq R] in
/-- Cyclicity is rectangular: the two traces live on R and C respectively. -/
theorem trace_compression (J : Matrix C R ℂ) (σ : Op R) (X : Op C) :
    Matrix.trace (σ * (Jᴴ * X * J)) = Matrix.trace (extend J σ * X) := by
  calc
    Matrix.trace (σ * (Jᴴ * X * J)) =
        Matrix.trace ((σ * Jᴴ * X) * J) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (J * (σ * Jᴴ * X)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (extend J σ * X) := by
      simp only [extend, Matrix.mul_assoc]

/-- Projection, rather than an assumed invariant subspace, identifies D†D. -/
theorem leakage_gram (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) :
    (leakage J W)ᴴ * leakage J W =
      Jᴴ * (Wᴴ * lift (E := E) (supportComplement J) * W) * J := by
  have hq := lift_projection (E := E) (supportComplement J)
    (supportComplement_projection J hJ)
  unfold leakage
  calc
    (lift (E := E) (supportComplement J) * W * J)ᴴ *
        (lift (E := E) (supportComplement J) * W * J) =
      Jᴴ * Wᴴ * ((lift (E := E) (supportComplement J))ᴴ *
        lift (E := E) (supportComplement J)) * W * J := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Jᴴ * Wᴴ * lift (E := E) (supportComplement J) * W * J := by
      rw [hq.1, hq.2]
    _ = Jᴴ * (Wᴴ * lift (E := E) (supportComplement J) * W) * J := by
      simp only [Matrix.mul_assoc]

/-- Actual full-C stationarity at I-P supplies the zero weighted square.
No physical isometry premise is needed for this implication. -/
theorem leakage_weighted_trace_zero
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (σ : Op R)
    (W : Matrix (C × E) C ℂ)
    (hstationary : ∀ Z : Op C,
      Matrix.trace (extend J σ * (Wᴴ * lift (E := E) Z * W)) =
        Matrix.trace (extend J σ * Z)) :
    Matrix.trace (σ * ((leakage J W)ᴴ * leakage J W)) = 0 := by
  rw [leakage_gram J hJ W]
  calc
    Matrix.trace (σ * (Jᴴ *
        (Wᴴ * lift (E := E) (supportComplement J) * W) * J)) =
      Matrix.trace (extend J σ *
        (Wᴴ * lift (E := E) (supportComplement J) * W)) :=
          trace_compression J σ _
    _ = Matrix.trace (extend J σ * supportComplement J) :=
      hstationary (supportComplement J)
    _ = Matrix.trace (σ * (Jᴴ * supportComplement J * J)) :=
      (trace_compression J σ (supportComplement J)).symm
    _ = 0 := by
      simp only [Matrix.mul_assoc, supportComplement_mul_inclusion J hJ,
        Matrix.mul_zero, Matrix.trace_zero]

/-- The accepted faithful weighted-square-zero API now yields actual leakage
zero from stationarity; leakage is a conclusion, never a premise here. -/
theorem stationary_support_no_leakage_of_factor
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (σ F S : Op R)
    (hfactor : F * Fᴴ = σ) (hFS : F * S = 1)
    (W : Matrix (C × E) C ℂ)
    (hstationary : ∀ Z : Op C,
      Matrix.trace (extend J σ * (Wᴴ * lift (E := E) Z * W)) =
        Matrix.trace (extend J σ * Z)) :
    leakage J W = 0 := by
  apply C126FaithfulSector.weighted_square_zero F S hFS (leakage J W)
  rw [hfactor]
  exact leakage_weighted_trace_zero J hJ σ W hstationary

omit [DecidableEq R] in
/-- Once leakage has been derived, projecting the output gives the explicit
factorization. This helper does not even require J to be isometric. -/
theorem explicit_factorization_of_no_leakage
    (J : Matrix C R ℂ) (W : Matrix (C × E) C ℂ)
    (hnoLeak : leakage J W = 0) :
    W * J = lift (E := E) J * restrictedDilation J W := by
  have hsplit : lift (E := E) (supportComplement J) +
      lift (E := E) (support J) = 1 := by
    rw [← lift_add, supportComplement, sub_add_cancel]
    exact Matrix.one_kronecker_one
  calc
    W * J = (lift (E := E) (supportComplement J) +
        lift (E := E) (support J)) * (W * J) := by
      rw [hsplit, Matrix.one_mul]
    _ = leakage J W + lift (E := E) (support J) * W * J := by
      simp only [Matrix.add_mul, leakage, Matrix.mul_assoc]
    _ = lift (E := E) (support J) * W * J := by rw [hnoLeak, zero_add]
    _ = lift (E := E) J * restrictedDilation J W := by
      simp only [support, lift_mul, restrictedDilation, Matrix.mul_assoc]

/-- Complete accepted-API bridge, conditional only on the faithful factor.
Physical W and J are isometries; the explicit w is proved to be one. -/
theorem stationary_support_restriction_of_factor
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (σ F S : Op R)
    (hfactor : F * Fᴴ = σ) (hFS : F * S = 1)
    (W : Matrix (C × E) C ℂ) (hW : Wᴴ * W = 1)
    (hstationary : ∀ Z : Op C,
      Matrix.trace (extend J σ * (Wᴴ * lift (E := E) Z * W)) =
        Matrix.trace (extend J σ * Z)) :
    leakage J W = 0 ∧
      W * J = lift (E := E) J * restrictedDilation J W ∧
      (restrictedDilation J W)ᴴ * restrictedDilation J W = 1 := by
  have hnoLeak := stationary_support_no_leakage_of_factor
    J hJ σ F S hfactor hFS W hstationary
  have hrestriction := explicit_factorization_of_no_leakage J W hnoLeak
  exact ⟨hnoLeak, hrestriction,
    restricted_isometry J hJ W hW (restrictedDilation J W) hrestriction⟩

end C126StationarySupportNoLeakageCore

-- Ordinary fully rooted owned-theorem audits.
