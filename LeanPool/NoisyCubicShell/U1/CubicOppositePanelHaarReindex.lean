/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelRisk

/-! # Cubic Opposite Panel Haar Reindex -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace Submodule
noncomputable section

theorem bit_add_self_eq_zero (b : Bit) : b + b = 0 := by
  rcases bit_cases b with hb | hb <;> rw [hb] <;> decide

/-- Reindex the matching clean-pair law with a redundant uniform bit. The
upper character is untouched. The lower one retains its punctured readings
and its key is replaced by the extra bit when the functional vanishes there. -/
def oppositePanelExtraKeyEquiv (R : ℕ) (τ : LowerPanelDual R) (hτ : τ (lowerPanelKey R) = 1) :
    OppositePanelDual R × Bit ≃ LowerPanelDual R × UpperPanelDual R :=
  by
  let P :=
    { p : LowerPanelDual R × UpperPanelDual R //
      p.1 (lowerPanelKey R) = p.2 (upperPanelKey R) }
  let f : P × Bit → LowerPanelDual R × UpperPanelDual R := fun z =>
    (z.1.val.1 + (z.2 + z.1.val.1 (lowerPanelKey R)) • τ, z.1.val.2)
  have hval (l : LowerPanelDual R) (b : Bit) :
    (l + (b + l (lowerPanelKey R)) • τ) (lowerPanelKey R) = b :=
    by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hτ, smul_eq_mul, mul_one]
    rw [add_left_comm, bit_add_self_eq_zero, add_zero]
  let g (z : LowerPanelDual R × UpperPanelDual R) : P × Bit :=
    (⟨(z.1 + (z.2 (upperPanelKey R) + z.1 (lowerPanelKey R)) • τ, z.2), hval _ _⟩,
      z.1 (lowerPanelKey R))
  let e : P × Bit ≃ LowerPanelDual R × UpperPanelDual R :=
    { toFun := f
      invFun := g
      left_inv := by
        intro z
        have hk := z.1.property
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext
          · change
              (z.1.val.1 + (z.2 + z.1.val.1 (lowerPanelKey R)) • τ) +
                  (z.1.val.2 (upperPanelKey R) +
                      (z.1.val.1 + (z.2 + z.1.val.1 (lowerPanelKey R)) • τ)
                        (lowerPanelKey R)) •
                    τ =
                z.1.val.1
            rw [hval, ← hk, add_comm (z.1.val.1 (lowerPanelKey R)) z.2, add_assoc, ← add_smul,
              bit_add_self_eq_zero, zero_smul, add_zero]
          · rfl
        · exact hval _ _
      right_inv := by
        intro z
        apply Prod.ext
        · change
            (z.1 + (z.2 (upperPanelKey R) + z.1 (lowerPanelKey R)) • τ) +
                (z.1 (lowerPanelKey R) +
                    (z.1 + (z.2 (upperPanelKey R) + z.1 (lowerPanelKey R)) • τ)
                      (lowerPanelKey R)) •
                  τ =
              z.1
          rw [hval, add_comm (z.1 (lowerPanelKey R)) (z.2 (upperPanelKey R)), add_assoc, ←
            add_smul, bit_add_self_eq_zero, zero_smul, add_zero]
        · rfl }
  exact ((oppositePanelDualEquiv R).prodCongr (Equiv.refl Bit)).trans e

theorem oppositePanelExtraKeyEquiv_apply (R : ℕ) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1) (l : OppositePanelDual R) (b : Bit) :
    oppositePanelExtraKeyEquiv R τ hτ (l, b) =
      ((oppositePanelDualRestrict R l).1 + (b + l (oppositePanelKey R)) • τ,
        (oppositePanelDualRestrict R l).2) :=
  rfl

/-- Convert the packet character and extra bit to a pair of panel characters using
a lower panel functional that takes value one on the shared label.
-/
def oppositePanelPacketExtraKeyEquiv (R : ℕ) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1) :
    CubicGroundDual (puncturePacket (oppositePanelNativeSites R)) × Bit ≃
      LowerPanelDual R × UpperPanelDual R :=
  (((oppositePanelPacketDualEquiv R).trans (oppositePanelNativeDualEquiv R)).toEquiv.prodCongr
        (Equiv.refl Bit)).trans
    (oppositePanelExtraKeyEquiv R τ hτ)

theorem oppositePanelPacketExtraKeyEquiv_mass (R : ℕ) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1)
    (l : CubicGroundDual (puncturePacket (oppositePanelNativeSites R))) :
    cubicHaarMass (puncturePacket (oppositePanelNativeSites R)) l * (1 / 2 : ℝ) =
      (1 / (Nat.card (LowerPanelDual R) : ℝ)) * (1 / (Nat.card (UpperPanelDual R) : ℝ)) :=
  by
  rw [oppositePanelPacketHaar_uniform]
  have hc :=
    Nat.card_congr
      (((oppositePanelNativeDualEquiv R).toEquiv.prodCongr (Equiv.refl Bit)).trans
        (oppositePanelExtraKeyEquiv R τ hτ))
  rw [Nat.card_prod, Nat.card_prod,
    show Nat.card Bit = 2 by
      exact (Nat.card_eq_fintype_card (α := ZMod 2)).trans (ZMod.card 2)] at hc
  have hR :
    ((Nat.card (OppositePanelNativeDual R) : ℝ) * 2) =
      (Nat.card (LowerPanelDual R) : ℝ) * (Nat.card (UpperPanelDual R) : ℝ) :=
    by exact_mod_cast hc
  rw [div_mul_div_comm, div_mul_div_comm, hR]

/-- Transport the ground character of the opposite panel packet to the joined normalized span. -/
def oppositePanelNormalizedCharacter (R : ℕ)
    (l : CubicGroundDual (puncturePacket (oppositePanelNativeSites R))) :
    OppositePanelDual R :=
  oppositePanelNativeDualEquiv R (oppositePanelPacketDualEquiv R l)

theorem oppositePanelNormalizedCharacter_eval (R : ℕ)
    (l : CubicGroundDual (puncturePacket (oppositePanelNativeSites R))) (x : RF)
    (hx : x ∈ OppositePanelNativeSpan R) (y : ↥(lowerPanelSpan R ⊔ upperPanelSpan R))
    (hy : y.val = oppositePanelNormalization R x) :
    oppositePanelNormalizedCharacter R l y =
      cubicHaarExtend (puncturePacket (oppositePanelNativeSites R)) l x :=
  by
  have h : y = oppositePanelNativeSpanEquiv R ⟨x, hx⟩ := Subtype.ext hy
  rw [h, oppositePanelNormalizedCharacter, oppositePanelNativeDualEquiv_apply,
    oppositePanelPacketDualEquiv_eval]

end
end U1.N5
