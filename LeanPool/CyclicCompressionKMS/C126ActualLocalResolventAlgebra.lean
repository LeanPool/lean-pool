/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualCentralWeightsNecessity
public import LeanPool.CyclicCompressionKMS.C126HaarOrbitDataDraft

/-!
# C126 DRE1: actual physical pullback and the central-corner resolvent

The full catalyst matrix is used before recurrent compression. In particular,
no invariance of the recurrent support under the catalyst representation is
assumed. The resolvent acts on ALL recurrent matrices, avoiding a changing
corner subspace.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Operator
open Matrix

namespace C126ActualLocalResolventAlgebra

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

open C126ActualRecurrentPhysicalAssembly C126ActualCentralWeightsNecessity
open C126RecurrentInclusionTransport C126MixedSourceMoments

variable {C A B : Type}
variable [Fintype C] [Fintype A] [Fintype B]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
/-- Actual W pullback of an ordinary group intertwiner. The source need not
be stabilized by UA. -/
theorem actual_intertwiner_pullback
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (UC : Op C) (UA : Op A) (UB : Op B)
    (hint : (UC ⊗ₖ UB) * d.V = d.V * (UC ⊗ₖ UA)) :
    d.actualWᴴ * (UC ⊗ₖ (UB ⊗ₖ (1 : Op A))) * d.actualW =
      Matrix.trace (d.eta * UA) • UC := by
  unfold ReturnedSource.actualW
  rw [associatedStinespring_pullback, purifiedStinespring_pullback,
    C126PsdPurificationInterfaces.mixed_purifiedDensity_eq d.eta d.source_psd]
  have hphysical : d.Vᴴ * (UC ⊗ₖ UB) * d.V = UC ⊗ₖ UA := by
    calc
      _ = d.Vᴴ * ((UC ⊗ₖ UB) * d.V) := Matrix.mul_assoc _ _ _
      _ = d.Vᴴ * (d.V * (UC ⊗ₖ UA)) := by rw [hint]
      _ = _ := by rw [← Matrix.mul_assoc, d.dilation_isometry, Matrix.one_mul]
  rw [hphysical, sourceExpectation_kronecker]

/-- Compression follows the actual no-leakage identity WJ=(J tensor I)w.
The observable UC is still the full-space operator. -/
theorem restricted_intertwiner_pullback
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (UC : Op C) (UA : Op A) (UB : Op B)
    (hint : (UC ⊗ₖ UB) * d.V = d.V * (UC ⊗ₖ UA)) :
    d.restrictedWᴴ *
      ((compress d.inclusion UC) ⊗ₖ (UB ⊗ₖ (1 : Op A))) * d.restrictedW =
      Matrix.trace (d.eta * UA) • compress d.inclusion UC := by
  have h := congrArg (compress d.inclusion)
    (actual_intertwiner_pullback d UC UA UB hint)
  have hcomp :
      compress d.inclusion
        (d.actualWᴴ * (UC ⊗ₖ (UB ⊗ₖ (1 : Op A))) * d.actualW) =
      d.restrictedWᴴ *
        ((compress d.inclusion UC) ⊗ₖ (UB ⊗ₖ (1 : Op A))) * d.restrictedW := by
    calc
      _ = (d.actualW * d.inclusion)ᴴ *
          (UC ⊗ₖ (UB ⊗ₖ (1 : Op A))) * (d.actualW * d.inclusion) := by
        simp only [compress, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (lift (E := B × A) d.inclusion * d.restrictedW)ᴴ *
          (UC ⊗ₖ (UB ⊗ₖ (1 : Op A))) *
            (lift (E := B × A) d.inclusion * d.restrictedW) := by
        rw [d.actual_support_restriction.2.1]
      _ = d.restrictedWᴴ *
          ((lift (E := B × A) d.inclusion)ᴴ *
            (UC ⊗ₖ (UB ⊗ₖ (1 : Op A))) * lift (E := B × A) d.inclusion) *
              d.restrictedW := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        simp only [lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, compress]
  rw [hcomp] at h
  simpa only [compress, Matrix.mul_smul, Matrix.smul_mul] using h

variable {R E : Type} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]

/-- Twisted dual; the environment matrix is arbitrary. -/
def twistedDual (w : Matrix (R × E) R ℂ) (D : Op E) (X : Op R) : Op R :=
  wᴴ * (X ⊗ₖ D) * w

/-- The resolvent is defined on the entire matrix space. -/
def cornerResolvent (w : Matrix (R × E) R ℂ) (p q : Op R) (D : Op E) (f : ℂ) :
    Op R →ₗ[ℂ] Op R where
  toFun X := f • X - p * twistedDual w D X * q
  map_add' X Y := by
    simp only [twistedDual, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
      smul_add, add_sub_add_comm]
  map_smul' z X := by
    simp only [twistedDual, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub, smul_smul, mul_comm z f, RingHom.id_apply]

omit [DecidableEq R] in
/-- Fixed projection intertwiners give the bimodule identity also with a
nontrivial environmental observable D. -/
theorem twistedDual_corner
    (w : Matrix (R × E) R ℂ) (p q : Op R)
    (hp : OrthogonalProjection p) (_hq : OrthogonalProjection q)
    (hpi : lift (E := E) p * w = w * p)
    (hqi : lift (E := E) q * w = w * q)
    (D : Op E) (X : Op R) :
    twistedDual w D (p * X * q) = p * twistedDual w D X * q := by
  have hpAdj : wᴴ * lift (E := E) p = p * wᴴ := by
    simpa only [Matrix.conjTranspose_mul, lift_conjTranspose, hp.1] using
      congrArg Matrix.conjTranspose hpi
  unfold twistedDual
  calc
    _ = wᴴ * (lift (E := E) p * (X ⊗ₖ D) * lift (E := E) q) * w := by
      simp only [lift, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (wᴴ * lift (E := E) p) * (X ⊗ₖ D) * (lift (E := E) q * w) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hpAdj, hqi]; simp only [Matrix.mul_assoc]

/-- Actual central-family members supply both required fixed projection
intertwiners, with no charge or source-stabilizer hypothesis. -/
theorem actual_central_intertwining
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d) :
    lift (E := B × A) p * d.restrictedW = d.restrictedW * p := by
  exact C126FaithfulSector.fixed_projection_intertwining d.restrictedW
    d.actual_support_restriction.2.2 (lift (E := B × A) p) p
    (lift_projection p (actualCentralFamily_projection d p hp))
    (actualCentralFamily_projection d p hp) (actualCentralFamily_fixed d p hp)

/-- At the identity the resolvent has zero kernel. Distinctness refers to the
SAME actual constructed central family. -/
theorem actual_cornerResolvent_identity_injective
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d) (hpq : p ≠ q) :
    Function.Injective (cornerResolvent d.restrictedW p q 1 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  have hpP := actualCentralFamily_projection d p hp
  have hqP := actualCentralFamily_projection d q hq
  have hqp : q * p = 0 := (actualCentralFamily_spec d).2.1 q hq p hp (Ne.symm hpq)
  have hkernel : X = p * twistedDual d.restrictedW 1 X * q := by
    change (1 : ℂ) • X - p * twistedDual d.restrictedW 1 X * q = 0 at hX
    exact sub_eq_zero.mp (by simpa only [one_smul] using hX)
  have hcorner : p * X * q = X := by
    calc
      _ = p * (p * twistedDual d.restrictedW 1 X * q) * q :=
        congrArg (fun Y => p * Y * q) hkernel
      _ = p * twistedDual d.restrictedW 1 X * q := by
        calc
          _ = (p * p) * twistedDual d.restrictedW 1 X * (q * q) := by
            simp only [Matrix.mul_assoc]
          _ = _ := by rw [hpP.2, hqP.2]
      _ = X := hkernel.symm
  have hfixed : restrictedDual d.restrictedW X = X := by
    change twistedDual d.restrictedW 1 X = X
    calc
      _ = twistedDual d.restrictedW 1 (p * X * q) := by rw [hcorner]
      _ = p * twistedDual d.restrictedW 1 X * q :=
        twistedDual_corner d.restrictedW p q hpP hqP
          (actual_central_intertwining d p hp) (actual_central_intertwining d q hq) 1 X
      _ = X := hkernel.symm
  have hcentral := actualCentralFamily_central d p hp X hfixed
  have hpX : p * X = X := by
    rw [hkernel]
    simp only [← Matrix.mul_assoc, hpP.2]
  have hXp : X * p = 0 := by
    rw [hkernel]
    simp only [Matrix.mul_assoc, hqp, Matrix.mul_zero]
  exact hpX.symm.trans (hcentral.trans hXp)

/-- The actual physical compressed coefficient lies in the twisted-resolvent
kernel. It is obtained from the full pullback, not by multiplying compressed
representations. -/
theorem actual_cornerResolvent_coefficient_eq_zero
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d)
    (UC : Op C) (UA : Op A) (UB : Op B)
    (hint : (UC ⊗ₖ UB) * d.V = d.V * (UC ⊗ₖ UA)) :
    cornerResolvent d.restrictedW p q (UB ⊗ₖ (1 : Op A))
      (Matrix.trace (d.eta * UA)) (p * compress d.inclusion UC * q) = 0 := by
  have hpP := actualCentralFamily_projection d p hp
  have hqP := actualCentralFamily_projection d q hq
  have hcorner : p * (p * compress d.inclusion UC * q) * q =
      p * compress d.inclusion UC * q := by
    calc
      _ = (p * p) * compress d.inclusion UC * (q * q) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hpP.2, hqP.2]
  have htwist := twistedDual_corner d.restrictedW p q hpP hqP
    (actual_central_intertwining d p hp) (actual_central_intertwining d q hq)
    (UB ⊗ₖ (1 : Op A)) (compress d.inclusion UC)
  have hphysical := restricted_intertwiner_pullback d UC UA UB hint
  change twistedDual d.restrictedW (UB ⊗ₖ (1 : Op A)) (compress d.inclusion UC) = _ at hphysical
  change _ - p * twistedDual d.restrictedW (UB ⊗ₖ (1 : Op A))
    (p * compress d.inclusion UC * q) * q = 0
  rw [htwist, hphysical]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hcorner, sub_self]

end C126ActualLocalResolventAlgebra
