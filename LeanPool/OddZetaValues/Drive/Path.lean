/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Curves.Integrals.Frame
public import LeanPool.OddZetaValues.Arc.RouteAvailable
public import LeanPool.OddZetaValues.Drive.Primitive
public import LeanPool.OddZetaValues.Arc.Cyclic

/-!
# The drive on path frames

We show that on covers, the concrete path vertices are ready. The
weak approximation needed to plan the chains uses only one place here,
so density of the number field suffices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Path

open Curves Arc Matrix

variable {K : IntermediateField ℚ ℂ} {L : Line K} {A : Cover L}
variable {α : Type} (F : PathFrame K A α)
variable (h : Dense (K : Set ℂ))

/--
The `Path` value assembled from `K f := RingHom.id _ σ _ := algebraMap K ℂ ι _ := algebraMap K ℂ
restrict _ _ := rfl dense := …`.
-/
def family (h : Dense (K : Set ℂ)) : Family A α Unit where
  H := K
  f := RingHom.id _
  σ _ := algebraMap K ℂ
  ι _ := algebraMap K ℂ
  restrict _ _ := rfl
  dense :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp
      h.denseRange_subtypeVal (Homeomorph.funUnique Unit ℂ).symm.continuous
  ω := F.ω
  basis := F.basis
  b _ := F.b
  a := F.x

variable [Finite α] [DecidableEq α] (n : ℕ)

/-- The `Path` value assembled from `({ F with y := z }).vertex n`. -/
def vertex (z : Sol (RingHom.id K) A) := ({ F with y := z }).vertex n

/--
The `Path` value assembled from `(family F h).p n () z orient τ := (family F h).o n () () τ z`.
-/
def endpoint (z : Sol (RingHom.id K) A) : Endpoint (Word α n) where
  period _ := (family F h).p n () z
  orient τ := (family F h).o n () () τ z

variable [NumberField K]

lemma endpointMatch (galois : ProGalois) (z) :
    Affine.EndpointMatch (vertex F n z) (endpoint F h n z) where
  period := rfl
  orient τ m _ :=
    congrArg (GeneralLinearGroup.map (ZHat.mod m))
      (F.b.gal_apply (galois := galois) n F.x z τ (galRes_liftGQ _)).symm

variable (x y : Sol (RingHom.id K) A)
variable (p : πpath (x.extend (algebraMap K ℂ)) (y.extend _))

/--
The `Path` value assembled from `K valid τ := τ ∈ GK K grade := revLen src := endpoint F h n x dst
:= endpoint F h n y delta := inclQbar …`.
-/
def transition : Transition (Word α n) where
  K := K
  valid τ := τ ∈ GK K
  grade := revLen
  src := endpoint F h n x
  dst := endpoint F h n y
  delta := inclQbar K (A.z x) - inclQbar K (A.z y)
  target := (family F h).transport n () p
  moves _ := {g | g.val.BlockUnitriangular revLen}

lemma fits (galois : ProGalois) :
    Affine.Fits revLen (vertex F n y) (vertex F n x) (transition F h n x y p) where
  field := le_rfl
  valid := (GK K).one_mem
  src := endpointMatch F h n (galois := galois) x
  dst := endpointMatch F h n (galois := galois) y
  delta := K.sub_mem (A.z x).property (A.z y).property
  upper _ := id

/--
The `Path` value assembled from `x y := y γ _ := p r := (inclQbar K).toRingHom mem e := (e :
K).property delta := rfl grade := rfl low _ …`.
-/
def route : (family F h).Route (transition F h n x y p) where
  x := x
  y := y
  γ _ := p
  r := (inclQbar K).toRingHom
  mem e := (e : K).property
  delta := rfl
  grade := rfl
  low _ := ()
  commute hv e := congrArg Subtype.val ((mem_GK_iff_incl K).mp hv e)
  high := ()
  valid g := g.property
  low_gk _ := rfl
  src _ := ⟨rfl, fun _ _ => rfl⟩
  dst _ := ⟨rfl, fun _ _ => rfl⟩
  target := rfl
  moves _ q := (family F h).transport_tri q n

open Cover Continuation

variable (galois : ProGalois) (perfectComparison : Curves.Perfect)
  (curveTopology : CurveTopo)
include h

include galois perfectComparison curveTopology in
lemma fixed : Affine.Fixed (vertex F n F.x) (nilVec α n) where
  dR := (family F h).p_fixed (perfectComparison := perfectComparison)
    (curveTopology := curveTopology) n ()
  gal m _ τ := by
    rw [← (endpointMatch F h n (galois := galois) F.x).orient τ m]
    have hg : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
    exact (family F h).o_fixed (galois := galois) n () () τ
      (fun e => (galRes_mem_GK K).mp hg _ e.property) m

variable (frameSheets : FrameSheets) (windowKit : WindowKit)

include galois perfectComparison curveTopology frameSheets windowKit in
theorem ready {Q : Prop} (hT : HasTransfer Q) (hc : ContinuationClaim) :
    (F.vertex n).Ready Q :=
  Affine.ready_of_arcs (b := revLen)
    (transition F h n F.x F.y)
    (fun q => transition F h n F.y F.x q.symm)
    (fun q => ⟨fits (galois := galois) .., (route F h n F.x F.y q).available
      (frameSheets := frameSheets) (perfectComparison := perfectComparison)
      (curveTopology := curveTopology) (windowKit := windowKit) hT hc⟩)
    (fun q => ⟨fits (galois := galois) .., (route F h n F.y F.x q.symm).available
      (frameSheets := frameSheets) (perfectComparison := perfectComparison)
      (curveTopology := curveTopology) (windowKit := windowKit) hT hc⟩)
    (fun q => (family F h).transport_symm q n)
    (fixed F h n (galois := galois) (perfectComparison := perfectComparison)
      (curveTopology := curveTopology))
    ((family F h).span n () F.xc F.yc)

omit h

include galois perfectComparison curveTopology frameSheets windowKit in
theorem assemblyStepReadyQual (hT : HasTransferQual) (hc : ContinuationClaim) :
    CoverReadyQual where
  ready := by
    intro _ _ hK _ _ _ _ _ F n
    exact ready F hK n (galois := galois) (perfectComparison := perfectComparison)
      (curveTopology := curveTopology) (frameSheets := frameSheets) (windowKit := windowKit) hT hc

include galois perfectComparison curveTopology frameSheets windowKit in
theorem assemblyStepReadyQuant (hT : HasTransferQuant) (hc : ContinuationClaim) :
    CoverReadyQuant where
  ready := by
    intro _ _ hK _ _ _ _ _ F n
    exact ready F hK n (galois := galois) (perfectComparison := perfectComparison)
      (curveTopology := curveTopology) (frameSheets := frameSheets) (windowKit := windowKit) hT hc

end OAI.NumberTheory.Transcendence.Drive.Path
