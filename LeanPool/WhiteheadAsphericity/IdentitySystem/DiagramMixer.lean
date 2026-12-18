/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Mixer
public import LeanPool.WhiteheadAsphericity.IdentitySystem.BandMatrix
public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.Rotations

/-! The fixed-space estimate on the actual darts of a closed diagram. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open OAI.KervaireMatrix OAI.KervaireFixed OAI.KervaireSpectral
open scoped Matrix.Norms.L2Operator

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype V]

/-- At each negative occurrence in a row take one copy of its unknown. -/
def auxBlocks (j : Fin m) :
    UMap (Fixed.Inputs C.Copies) (Mat (Letters.AuxCopies rows C.Copies j)) :=
  Fixed.repeatBlocks C.Copies (Letters.auxRow rows j)

variable [Fintype D] (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)

/-- Use the finite initial segment equality for the copy indices. -/
local instance : ∀ i, DecidableEq (C.Copies i) := fun _ => inferInstance

/-- Match the dependent sum equality used by the auxiliary return maps. -/
local instance : ∀ i, DecidableEq (Letters.AuxCopies rows C.Copies i) :=
  fun i => Letters.auxCopiesDecidableEq rows C.Copies i

/-- Match the block equality used both by the mixer and by the band decomposition. -/
local instance : ∀ i, DecidableEq (Letters.Half rows C.Copies i) :=
  fun i => Letters.halfDecidableEq rows C.Copies i

/-- The simultaneous mixer in the original dart coordinates. -/
def dartMixer (X : unitary (Fixed.Inputs C.Copies)) : Mat D :=
  Fixed.mixer (C.letterEquiv hw) (Fixed.mixUnitary X C.auxBlocks)

/-- A scalar rotation along each band of the diagram. -/
def bandOp (γ : D → ℝ) : Mat D :=
  monomial C.ribbon.θ (fun d => scalarRotation (γ d))

/-- The simultaneous mixer composed with the band rotations. -/
def bandProduct (X : unitary (Fixed.Inputs C.Copies)) (γ : D → ℝ) : Mat D :=
  C.dartMixer hw X * C.bandOp γ

theorem dartMixer_star (X : unitary (Fixed.Inputs C.Copies)) :
    star (C.dartMixer hw X) = C.dartMixer hw X := by
  unfold dartMixer
  apply Fixed.mixer_star

omit [Fintype D] [Fintype V] in
theorem bandOp_star (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    star (C.bandOp γ) = C.bandOp γ :=
  monomial_selfadjoint _ C.ribbon.involutive _ (fun d => by rw [hγ, star_scalarRotation])

variable [DecidableEq D]

theorem dartMixer_sq (X : unitary (Fixed.Inputs C.Copies)) :
    C.dartMixer hw X * C.dartMixer hw X = 1 := by
  unfold dartMixer
  apply Fixed.mixer_sq

theorem dartMixer_unitary (X : unitary (Fixed.Inputs C.Copies)) :
    C.dartMixer hw X ∈ unitary (Mat D) := by
  unfold dartMixer
  apply Fixed.mixer_unitary

theorem bandProduct_unitary (X : unitary (Fixed.Inputs C.Copies)) (γ : D → ℝ) :
    C.bandProduct hw X γ ∈ unitary (Mat D) :=
  (unitary _).mul_mem (C.dartMixer_unitary hw X)
    (monomial_unitary _ _ fun d => scalarRotation_unitary (γ d))

omit [DecidableEq D] in
/-- The mixer conjugates the product to its adjoint. -/
theorem bandProduct_conj (X : unitary (Fixed.Inputs C.Copies))
    (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    C.dartMixer hw X * C.bandProduct hw X γ * C.dartMixer hw X =
      star (C.bandProduct hw X γ) := by
  classical
  unfold bandProduct
  rw [← mul_assoc, C.dartMixer_sq, one_mul, star_mul, C.dartMixer_star, C.bandOp_star γ hγ]

omit [DecidableEq D] in
/-- For each choice of phases on the bands there is a *single* mixer on all
row copies giving the required dimension on the actual dart coordinates. -/
theorem fixed_darts (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    ∃ X : unitary (Fixed.Inputs C.Copies),
      2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) ≤
        fixedDim (C.bandProduct hw X γ) := by
  obtain ⟨Y, hY⟩ := C.band_matrix hw (fun d => scalarRotation (γ d))
    (fun d => scalarRotation_unitary _) (fun d => by rw [hγ, star_scalarRotation])
  let : DecidableEq D := Classical.decEq _
  obtain ⟨X, hX⟩ := Fixed.fixed_on_darts (K := C.Copies)
    (L := Letters.AuxCopies rows C.Copies) (C.letterEquiv hw) C.auxBlocks Y
  refine ⟨X, ?_⟩
  unfold bandProduct bandOp dartMixer
  rw [hY]
  simp only [Copies, Fintype.card_fin] at hX
  exact hX

end IdentitySystem.Diagrams.ClosedDiagram
