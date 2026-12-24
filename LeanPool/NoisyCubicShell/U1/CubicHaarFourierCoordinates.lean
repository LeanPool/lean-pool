/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedHaarRisk
public import LeanPool.NoisyCubicShell.U1.CubicAllOrderRelations
public import Mathlib.LinearAlgebra.Dual.Basis

/-! # Cubic Haar Fourier Coordinates -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The center-plus-shell packet generates exactly the already-counted marked
shell span: the center label is the distinguished 1, not a new coordinate. -/
theorem cubicPacket_span_eq (r : ℕ) :
    labSpan (fun p : ↥(cubicPredictionPacket (r + 1)) => siteM p.val) 1 =
      labSpan (cubeLabel r) 1 :=
  by
  unfold labSpan
  congr 1
  ext a
  constructor
  · rintro (h | ⟨p, rfl⟩)
    · exact Or.inl h
    · rcases mem_insert.mp p.property with hp | hp
      · exact Or.inl (by simp [hp, siteM])
      · exact Or.inr ⟨⟨p.val, hp⟩, rfl⟩
  · rintro (h | ⟨p, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨cubicPacketShell (r + 1) p, rfl⟩

/-- The span of the cubic shell labels together with the unit label of the center. -/
abbrev CubicFourierSpan (r : ℕ) :=
  labSpan (cubeLabel r) 1
/-- The index type for a basis of the cubic shell and center label span. -/
abbrev CubicFourierIndex (r : ℕ) :=
  Fin (Module.finrank F₂ (CubicFourierSpan r))

/-- Uniform binary Fourier coordinates and the actual finite clean Haar dual
are related by a bijection, preserving the complete ground sample. -/
def cubicHaarCoordinates (r : ℕ) :
    (CubicFourierIndex r → F₂) ≃ CubicGroundDual (cubicPredictionPacket (r + 1)) :=
  by
  let b := Module.finBasis F₂ (CubicFourierSpan r)
  let e := LinearEquiv.ofEq _ _ (cubicPacket_span_eq r)
  exact (b.equivFun.symm.trans (b.toDualEquiv.trans (e.dualMap))).toEquiv

theorem cubicHaarCoordinates_eval (r : ℕ) (g : CubicFourierIndex r → F₂)
    (x : labSpan (fun p : ↥(cubicPredictionPacket (r + 1)) => siteM p.val) 1) :
    cubicHaarCoordinates r g x =
      ∑ i,
        (basisCoord (cubeLabel r) 1 (LinearEquiv.ofEq _ _ (cubicPacket_span_eq r) x)) i *
          g i :=
  by
  let b := Module.finBasis F₂ (CubicFourierSpan r)
  let e := LinearEquiv.ofEq _ _ (cubicPacket_span_eq r)
  have hx : (∑ i, (b.equivFun (e x) i) • b i) = e x := by
    simpa only [Module.Basis.equivFun_apply] using b.sum_repr (e x)
  change b.toDual (b.equivFun.symm g) (e x) = ∑ i, b.equivFun (e x) i * g i
  conv_lhs => rw [← hx]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, Module.Basis.toDual_eq_equivFun, LinearEquiv.apply_symm_apply]

theorem bitSign_sum {I : Type*} (s : Finset I) (b : I → Bit) :
    bitSign (∑ i ∈ s, b i) = ∏ i ∈ s, bitSign (b i) := by
  classical
    induction s using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, bitSign_add, ih]

theorem cubicHaarCoordinates_label_sign (r : ℕ) (g : CubicFourierIndex r → F₂)
    (p : CubeSites r) :
    bitSign
        (cubicHaarExtend (cubicPredictionPacket (r + 1)) (cubicHaarCoordinates r g)
          (cubeLabel r p)) =
      encode (basisCoord (cubeLabel r) 1 (labelV (cubeLabel r) 1 p)) g :=
  by
  change
    bitSign
        (cubicHaarExtend (cubicPredictionPacket (r + 1)) (cubicHaarCoordinates r g)
          (siteM (cubicPacketShell (r + 1) p).val)) =
      _
  rw [cubicHaarExtend_observation _ _ (cubicPacketShell (r + 1) p)]
  change bitSign (cubicHaarCoordinates r g (labelV _ _ (cubicPacketShell (r + 1) p))) = _
  rw [cubicHaarCoordinates_eval, bitSign_sum]
  rfl

theorem cubicHaarCoordinates_center_sign (r : ℕ) (g : CubicFourierIndex r → F₂) :
    bitSign (cubicHaarExtend (cubicPredictionPacket (r + 1)) (cubicHaarCoordinates r g) 1) =
      encode (basisCoord (cubeLabel r) 1 (centerV (cubeLabel r) 1)) g :=
  by
  rw [cubicHaarExtend_center, cubicHaarCoordinates_eval, bitSign_sum]
  rfl

theorem cubicHaarCoordinates_mass (r : ℕ) (g : CubicFourierIndex r → F₂) :
    cubicHaarMass (cubicPredictionPacket (r + 1)) (cubicHaarCoordinates r g) =
      1 / (Fintype.card (CubicFourierIndex r → F₂) : ℝ) :=
  by
  unfold cubicHaarMass
  rw [Fintype.card_congr (cubicHaarCoordinates r)]

end
end U1.Chi
