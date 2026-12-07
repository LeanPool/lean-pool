/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126AbstractCPTPKraus
public import LeanPool.CyclicCompressionKMS.C126NonnormalFiniteIndexPhysicalLift
public import LeanPool.CyclicCompressionKMS.C126ResidualSourceCovariance

/-!
# Literal finite tensor-factor order transport for complex-linear channels

The source-first channel acts on S × C and returns T × C. Its transported
channel acts on C × S and returns C × T, by the actual simultaneous row/column
permutation, on every complex matrix. Complete positivity is transported for
the accepted full block amplification and every finite reference W. Trace,
covariance, product input and both partial-trace identities are finite coordinate
equalities; they require neither positivity nor a physical-isomorphism premise.
-/

@[expose] public section

noncomputable section
namespace C126FiniteFactorOrderTransport

open C126TypedCyclicPhysicalRealization C126AbstractCPTPKraus
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable

variable {A B C S T W : Type}

/-- The literal swap of both tensor-factor indices. -/
def flip (X : Rect (A × B) (A × B)) : Rect (B × A) (B × A) :=
  X.submatrix Prod.swap Prod.swap

@[simp] theorem flip_apply (X : Rect (A × B) (A × B))
    (b d : B) (a c : A) : flip X (b,a) (d,c) = X (a,b) (c,d) := rfl

@[simp] theorem flip_flip (X : Rect (A × B) (A × B)) :
    flip (flip X) = X := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl

@[simp] theorem flip_add (X Y : Rect (A × B) (A × B)) :
    flip (X + Y) = flip X + flip Y := rfl

@[simp] theorem flip_smul (z : ℂ) (X : Rect (A × B) (A × B)) :
    flip (z • X) = z • flip X := rfl

/-- The same literal permutation as a complex-linear map. -/
def flipLinear : Rect (A × B) (A × B) →ₗ[ℂ] Rect (B × A) (B × A) where
  toFun := flip
  map_add' := flip_add
  map_smul' := flip_smul

@[simp] theorem flipLinear_apply (X : Rect (A × B) (A × B)) :
    flipLinear X = flip X := rfl

@[simp] theorem flip_mul [Fintype A] [Fintype B]
    (X Y : Rect (A × B) (A × B)) :
    flip (X * Y) = flip X * flip Y := by
  exact (Matrix.submatrix_mul_equiv X Y Prod.swap (Equiv.prodComm B A)
    Prod.swap).symm

@[simp] theorem flip_conjTranspose (X : Rect (A × B) (A × B)) :
    flip Xᴴ = (flip X)ᴴ := by
  exact (Matrix.conjTranspose_submatrix X Prod.swap Prod.swap).symm

/-- Swapping a Kronecker product swaps its actual two factors. -/
@[simp] theorem flip_kronecker (X : Rect A A) (Y : Rect B B) :
    flip (X ⊗ₖ Y) = Y ⊗ₖ X := by
  ext ⟨b,a⟩ ⟨d,c⟩
  exact mul_comm (X a c) (Y b d)

/-- Trace invariance is the finite interchange of the two coordinate sums. -/
@[simp] theorem trace_flip [Fintype A] [Fintype B]
    (X : Rect (A × B) (A × B)) : Matrix.trace (flip X) = Matrix.trace X := by
  simp only [flip, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Prod.swap_prod_mk]
  exact Finset.sum_comm

theorem flip_posSemidef
    (X : Rect (A × B) (A × B)) (hX : X.PosSemidef) : (flip X).PosSemidef :=
  hX.submatrix Prod.swap

/-- The literal block permutation id_W × swap, retaining all unequal W blocks. -/
def referenceFlip (Z : Rect (W × (A × B)) (W × (A × B))) :
    Rect (W × (B × A)) (W × (B × A)) :=
  Z.submatrix (fun x => (x.1, x.2.swap)) (fun x => (x.1, x.2.swap))

theorem referenceFlip_posSemidef
    (Z : Rect (W × (A × B)) (W × (A × B))) (hZ : Z.PosSemidef) :
    (referenceFlip Z).PosSemidef :=
  hZ.submatrix (fun x : W × (B × A) => (x.1, x.2.swap))

/-- Source-first Φ in the literal catalyst-first input/output coordinates. -/
def swapChannel
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C)) :
    Rect (C × S) (C × S) →ₗ[ℂ] Rect (C × T) (C × T) :=
  flipLinear.comp (Φ.comp flipLinear)

/-- All-complex-input equality, with no Hermiticity or state restriction. -/
@[simp] theorem swapChannel_apply
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C))
    (X : Rect (C × S) (C × S)) : swapChannel Φ X = flip (Φ (flip X)) := rfl

/-- Full ordinary amplification is conjugated by id_W × swap, on every block. -/
theorem amplify_swapChannel
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C))
    (Z : Rect (W × (C × S)) (W × (C × S))) :
    amplify (swapChannel Φ) Z = referenceFlip (amplify Φ (referenceFlip Z)) := by
  ext ⟨w,⟨c,t⟩⟩ ⟨v,⟨d,u⟩⟩
  rfl

/-- Genuine complete positivity is preserved for every finite reference W. -/
theorem swapChannel_completelyPositive
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C))
    (hCP : CompletelyPositive Φ) : CompletelyPositive (swapChannel Φ) := by
  intro W _ Z hZ
  rw [amplify_swapChannel]
  exact referenceFlip_posSemidef _ (hCP W _ (referenceFlip_posSemidef Z hZ))

/-- Trace preservation on every complex input is preserved by the permutation. -/
theorem swapChannel_tracePreserving
    [Fintype C] [Fintype S] [Fintype T]
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C))
    (hTP : TracePreserving Φ) : TracePreserving (swapChannel Φ) := by
  intro X
  rw [swapChannel_apply, trace_flip, hTP, trace_flip]

/-- All-input source-first covariance becomes actual catalyst-first covariance.
No unitarity or positivity is needed for this exact matrix identity. -/
theorem swapChannel_covariant
    [Fintype C] [Fintype S] [Fintype T]
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C))
    (US : Rect S S) (UT : Rect T T) (UC : Rect C C)
    (hcov : ∀ X : Rect (S × C) (S × C),
      Φ ((US ⊗ₖ UC) * X * (US ⊗ₖ UC)ᴴ) =
        (UT ⊗ₖ UC) * Φ X * (UT ⊗ₖ UC)ᴴ)
    (X : Rect (C × S) (C × S)) :
    swapChannel Φ ((UC ⊗ₖ US) * X * (UC ⊗ₖ US)ᴴ) =
      (UC ⊗ₖ UT) * swapChannel Φ X * (UC ⊗ₖ UT)ᴴ := by
  simp only [swapChannel_apply, flip_mul, flip_conjTranspose, flip_kronecker]
  rw [hcov]
  simp only [flip_mul, flip_conjTranspose, flip_kronecker]

/-- The product input has exactly the original source-first product output,
with only its two output indices swapped. -/
theorem swapChannel_product
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C))
    (rho : Rect S S) (tau : Rect C C) :
    swapChannel Φ (tau ⊗ₖ rho) = flip (Φ (rho ⊗ₖ tau)) := by
  rw [swapChannel_apply, flip_kronecker]

/-- The old leftMarginal traces the old target factor and leaves the catalyst. -/
theorem traceRight_flip [Fintype T]
    (Y : Rect (T × C) (T × C)) :
    C126ResidualSourceCovariance.traceRight (flip Y) =
      C126NonnormalFiniteIndex.leftMarginal Y := rfl

/-- The old rightMarginal traces the old catalyst factor and leaves the target. -/
theorem traceLeft_flip [Fintype C]
    (Y : Rect (T × C) (T × C)) :
    C126ResidualSourceCovariance.traceLeft (flip Y) =
      C126NonnormalFiniteIndex.rightMarginal Y := rfl

theorem swapChannel_catalyst_marginal [Fintype T]
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C))
    (rho : Rect S S) (tau : Rect C C) :
    C126ResidualSourceCovariance.traceRight (swapChannel Φ (tau ⊗ₖ rho)) =
      C126NonnormalFiniteIndex.leftMarginal (Φ (rho ⊗ₖ tau)) := by
  rw [swapChannel_product, traceRight_flip]

theorem swapChannel_target_marginal [Fintype C]
    (Φ : Rect (S × C) (S × C) →ₗ[ℂ] Rect (T × C) (T × C))
    (rho : Rect S S) (tau : Rect C C) :
    C126ResidualSourceCovariance.traceLeft (swapChannel Φ (tau ⊗ₖ rho)) =
      C126NonnormalFiniteIndex.rightMarginal (Φ (rho ⊗ₖ tau)) := by
  rw [swapChannel_product, traceLeft_flip]

end C126FiniteFactorOrderTransport
