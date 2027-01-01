/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Curves.Integrals.Comparison
public import LeanPool.OddZetaValues.Curves.Paths.GalMatrix
public import LeanPool.OddZetaValues.Drive.RSys

/-! # Path frames and their matrix representations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Groups Matrix Drive

/-- Path frame. -/
structure PathFrame (K : IntermediateField ℚ ℂ) (A : Type)
    [CommRing A] [Algebra K A] (α : Type) where
  /-- The `PathFrame` parameter `x`, with type `Sol (RingHom.id K) A`. -/
  x : Sol (RingHom.id K) A
  /-- The `PathFrame` parameter `y`, with type `Sol (RingHom.id K) A`. -/
  y : Sol (RingHom.id K) A
  /-- The `PathFrame` parameter `b`, with type `PathBasis (Sol (algebraMap K ℂ) A) α`. -/
  b : PathBasis (Sol (algebraMap K ℂ) A) α
  /-- The map `ω` in the `PathFrame` data, with type `α → Ω[A⁄K]`. -/
  ω : α → Ω[A⁄K]
  basis : IsFormBasis ω

variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {A : Type} [CommRing A] [Algebra K A] {α : Type}

namespace PathFrame

variable (F : PathFrame K A α)

/-- The `PathFrame` value assembled from `F.x.extend (algebraMap K ℂ)`. -/
abbrev xc : Sol (algebraMap K ℂ) A := F.x.extend (algebraMap K ℂ)

/-- The `PathFrame` value assembled from `F.y.extend (algebraMap K ℂ)`. -/
abbrev yc : Sol (algebraMap K ℂ) A := F.y.extend (algebraMap K ℂ)

variable [Finite α] [DecidableEq α]

/-- Path vertex with comparison and integral Galois representation.
Use when K is a number field and A a smooth curve. -/
def vertex (j : ℕ) : Vertex K (Word α j) where
  P := F.b.compGL F.ω j F.xc F.yc
  gal := F.b.gal j F.x F.y

/-- Comparison system in the given frames. -/
abbrev sys (j : ℕ) (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) (Word α j) :=
  (F.vertex j).sys S

theorem vertex_P (j : ℕ) :
    (F.vertex j).P = F.b.compGL F.ω j F.xc F.yc := rfl

theorem vertex_gal (j : ℕ) :
    (F.vertex j).gal = F.b.gal j F.x F.y := rfl

end PathFrame

/-- An ordinary path (or loop) presentation letter. -/
inductive PathLetter (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) :
    RSys.Pred qbar (↥S × ↥(GK K)) where
  | sys {A : Type} [CommRing A] [Algebra K A] [SmoothCurve K A] {α : Type}
      [Finite α] [DecidableEq α] (F : PathFrame K A α) (j : ℕ) :
      PathLetter K S (F.sys j S)

/-- Path-generated comparison systems over a number field. -/
abbrev PathGenerated : RSys.Pred qbar (↥S × ↥(GK K)) :=
  RSys.Pred.Generate (PathLetter K S)

theorem PathFrame.pathGenerated [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) (S : Set Nat.Primes) :
    PathGenerated (F.sys j S) :=
  .of (.sys F j)

theorem tensorClosed_pathGenerated (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) :
    RSys.Pred.TensorClosed (PathGenerated (K := K) (S := S)) :=
  RSys.Pred.tensorClosed_generate _

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Slot restriction. -/
abbrev sysRestrict (h : K ≤ L) (t : T ⊆ S)
    (X : RSys qbar (↥S × ↥(GK K)) ι) : RSys qbar (↥T × ↥(GK L)) ι :=
  X.restrict qbar (Prod.map (Set.inclusion t) (Subgroup.inclusion (GK_antitone h)))

/-- Field extension on systems. -/
abbrev sysBase (h : K ≤ L)
    (X : RSys qbar (↥S × ↥(GK K)) ι) : RSys qbar (↥S × ↥(GK L)) ι :=
  sysRestrict h (Set.Subset.refl _) X

/-- Path-generated over some finite extension of the number field. -/
def PotentialPathGenerated : RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ X => ∃ (L : IntermediateField ℚ ℂ), NumberField L ∧
    ∃ h : K ≤ L, PathGenerated (sysBase h X)

theorem PathGenerated.potential [NumberField K]
    {X : RSys qbar (↥S × ↥(GK K)) ι} (h : PathGenerated X) : PotentialPathGenerated X :=
  ⟨K, inferInstance, le_rfl, h⟩

/-- Assembly interface for path drive construction on finite covers. -/
class CoverReady (Q : Prop) : Prop where
  ready {K : IntermediateField ℚ ℂ} [NumberField K] (hK : Dense (K : Set ℂ))
    {L : Line K} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) : (F.vertex j).Ready Q

/-- The `Curves` value assembled from `CoverReady False`. -/
abbrev CoverReadyQual := CoverReady False
/-- The `Curves` value assembled from `CoverReady True`. -/
abbrev CoverReadyQuant := CoverReady True

end OAI.NumberTheory.Transcendence.Curves
