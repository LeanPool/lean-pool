/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202ThermalBinding
public import LeanPool.NoisyCubicShell.U1.CubicSelectedThreshold

/-! # Pearson Binding -/

public section

namespace C202
open Finset Filter
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The equivalence from a Boolean detector flag to its bit, with inverse testing for a nonzero
bit. -/
def flipEquiv : Bool ≃ Bit where
  toFun := flipBit
  invFun b := decide (b ≠ 0)
  left_inv b := by cases b <;> decide
  right_inv b := by rcases U1.OpenFace.bit_cases b with rfl | rfl <;> decide

/-- The coordinatewise equivalence from Boolean detector flags on the shell to bit words. -/
def wordEquiv (R : ℕ) : (Shell R → Bool) ≃ Word R :=
  Equiv.piCongrRight fun _ => flipEquiv

private theorem boolOfFlip (b : Bool) : decide (flipBit b ≠ 0) = b :=
  flipEquiv.left_inv b

private theorem sign_flip (b : Bool) : U1.OpenFace.bitSign (flipBit b) = U1.sign b :=
  U1.Chi.bitSign_detectorBit b

private theorem signed_target_sum {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G]
    (δ : ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (h : I → Bool) (z : Bool) (y : I → Bool)
    (b : Bool) :
    U1.Chi.target δ L c h z (y, b) =
      (∑ g,
          ((1 + U1.sign b * U1.sign z * c g) / 2) *
            U1.Chi.kernel δ (fun p => U1.sign (h p) * L p g) y) /
        Fintype.card G :=
  by
  let K (g : G) := U1.Chi.kernel δ (fun p => U1.sign (h p) * L p g) y
  have hsum :
    (∑ g, ((1 + U1.sign b * U1.sign z * c g) / 2) * K g) =
      ((∑ g, K g) + U1.sign b * U1.sign z * ∑ g, c g * K g) / 2 :=
    by
    simp only [div_mul_eq_mul_div, add_mul, one_mul, mul_assoc, Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  unfold U1.Chi.target U1.Chi.shell U1.Chi.amp
  simp only [AddChar.zero_apply, one_mul]
  change
    (((∑ g, K g) / (Fintype.card G : ℝ)) +
          U1.sign b * U1.sign z * ((∑ g, c g * K g) / Fintype.card G)) /
        2 =
      _
  rw [show
      (∑ g,
          ((1 + U1.sign b * U1.sign z * c g) / 2) *
            U1.Chi.kernel δ (fun p => U1.sign (h p) * L p g) y) =
        _
      from hsum]
  ring

/-- Reindex the literal physical conditional atom by the native finite Haar coordinates. -/
theorem conditionalAtom_eq_native (r : ℕ) (δ : ℝ) (τ : Phase (r + 1))
    (y : Shell (r + 1) → Bool) (b : Bool) :
    conditionalAtom (r + 1) δ τ (wordEquiv (r + 1) y, flipBit b) =
      U1.Chi.target δ
        (fun p =>
          U1.Chi.encode
            (U1.Chi.basisCoord (U1.Chi.cubeLabel r) 1
              (U1.Chi.labelV (U1.Chi.cubeLabel r) 1 p)))
        (U1.Chi.encode
          (U1.Chi.basisCoord (U1.Chi.cubeLabel r) 1 (U1.Chi.centerV (U1.Chi.cubeLabel r) 1)))
        (fun p => decide (τ (shellIndex (r + 1) p) ≠ 0)) (decide (τ (center (r + 1)) ≠ 0))
        (y, b) :=
  by
  let E := U1.Chi.cubicHaarCoordinates r
  let L p :=
    U1.Chi.encode
      (U1.Chi.basisCoord (U1.Chi.cubeLabel r) 1 (U1.Chi.labelV (U1.Chi.cubeLabel r) 1 p))
  let c :=
    U1.Chi.encode
      (U1.Chi.basisCoord (U1.Chi.cubeLabel r) 1 (U1.Chi.centerV (U1.Chi.cubeLabel r) 1))
  let h p := decide (τ (shellIndex (r + 1) p) ≠ 0)
  let z := decide (τ (center (r + 1)) ≠ 0)
  let atom (g : Ground (packet (r + 1))) :=
    if targetBit (r + 1) τ g = flipBit b then
      ∏ p,
        detectorAtom δ
          (Bool.xor (decide (signalWord (r + 1) τ g p ≠ 0))
            (decide (wordEquiv (r + 1) y p ≠ 0)))
    else 0
  change
    conditionalAtom (r + 1) δ τ (wordEquiv (r + 1) y, flipBit b) =
      U1.Chi.target δ L c h z (y, b)
  rw [signed_target_sum δ L c h z y b]
  change
    (∑ g, atom g) / (Fintype.card (Ground (packet (r + 1))) : ℝ) =
      (∑ g,
          ((1 + U1.sign b * U1.sign z * c g) / 2) *
            U1.Chi.kernel δ (fun p => U1.sign (h p) * L p g) y) /
        Fintype.card _
  rw [← Fintype.card_congr E]
  apply congrArg (fun n : ℝ => n / Fintype.card (U1.Chi.CubicFourierIndex r → Bit))
  rw [← Fintype.sum_equiv E (fun g => atom (E g)) atom (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro g _
  let x := signalWord (r + 1) τ (E g)
  have hWord (p : Shell (r + 1)) : U1.OpenFace.bitSign (x p) = U1.sign (h p) * L p g :=
    by
    unfold x signalWord
    rw [U1.OpenFace.bitSign_add, mul_comm, U1.Chi.bitSign_bad]
    exact congrArg (U1.sign (h p) * ·) (U1.Chi.cubicHaarCoordinates_label_sign r g p)
  have hTarget : U1.OpenFace.bitSign (targetBit (r + 1) τ (E g)) = U1.sign z * c g :=
    by
    unfold targetBit
    rw [U1.OpenFace.bitSign_add, mul_comm, U1.Chi.bitSign_bad]
    exact congrArg (U1.sign z * ·) (U1.Chi.cubicHaarCoordinates_center_sign r g)
  have hKernel :
    (∏ p, detectorAtom δ (Bool.xor (decide (x p ≠ 0)) (decide (wordEquiv (r + 1) y p ≠ 0)))) =
      U1.Chi.kernel δ (fun p => U1.sign (h p) * L p g) y :=
    by
    have hflip (p : Shell (r + 1)) : decide (wordEquiv (r + 1) y p ≠ 0) = y p :=
      boolOfFlip (y p)
    simp_rw [hflip]
    change U1.Chi.physicalDetectorMass δ (U1.Chi.detectorResponseEquiv x y) = _
    rw [U1.Chi.detectorResponse_kernel]
    simp only [hWord]
  have hIndicator :
    (if targetBit (r + 1) τ (E g) = flipBit b then (1 : ℝ) else 0) =
      (1 + U1.sign b * U1.sign z * c g) / 2 :=
    by
    have hh := U1.OpenFace.error_indicator_eq_sign (targetBit (r + 1) τ (E g)) (flipBit b)
    rw [hTarget, sign_flip] at hh
    by_cases hEq : targetBit (r + 1) τ (E g) = flipBit b
    · rw [ite_eq_left hEq, ite_eq_right (not_ne_iff.mpr hEq)] at *
      nlinarith only [hh]
    · rw [ite_eq_right hEq, ite_eq_left hEq] at *
      nlinarith only [hh]
  unfold atom
  rw [hKernel, ← hIndicator]
  split_ifs <;> simp

/-- At each radius, the conditional divergence is a function only of the marked shell labels.
-/
theorem conditionalPearson_eq_native (r : ℕ) (δ : ℝ) (hδ : |δ| ≤ 1) (τ : Phase (r + 1)) :
    conditionalPearson (r + 1) δ τ = U1.Chi.cubeW r 0 (δ ^ 2) + U1.Chi.cubeW r 1 (δ ^ 2) :=
  by
  let μ : Unit → ℝ := fun _ => 1
  let h (_ : Unit) (p : Shell (r + 1)) := decide (τ (shellIndex (r + 1) p) ≠ 0)
  let z (_ : Unit) := decide (τ (center (r + 1)) ≠ 0)
  have hμ : U1.Chi.Valid μ := ⟨fun _ => zero_le_one, by simp [μ]⟩
  rw [← U1.Chi.cubeJoint_eq r μ hμ δ hδ h z]
  unfold conditionalPearson U1.Chi.pearson
  symm
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  let E := (wordEquiv (r + 1)).prodCongr flipEquiv
  apply Fintype.sum_equiv E
  rintro ⟨y, b⟩
  change
    _ =
      (conditionalAtom (r + 1) δ τ (wordEquiv (r + 1) y, flipBit b) -
            fairCenterAndWord (r + 1)) ^
          2 /
        fairCenterAndWord (r + 1)
  rw [conditionalAtom_eq_native]
  simp only [U1.Chi.cubeJoint, U1.Chi.cubeJointReference, U1.Chi.withHeat, μ, one_mul, h, z]
  rfl

/--
The joint Pearson divergence agrees with the native weak-smoothing model on the actual heat.
-/
theorem jointPearson_eq_native (r : ℕ) (u δ : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) :
    jointPearson (r + 1) u δ =
      U1.Chi.pearson
        (U1.Chi.cubeJoint r (U1.Chi.selectedJointHeat r u hu hs) δ
          (fun τ p => decide (τ (U1.Chi.cubicPacketShell (r + 1) p) ≠ 0))
          (fun τ => decide (τ (U1.Chi.cubicPacketCenter (r + 1)) ≠ 0)))
        (U1.Chi.cubeJointReference r (U1.Chi.selectedJointHeat r u hu hs)) :=
  by
  unfold jointPearson U1.Chi.pearson
  symm
  let E := (Equiv.refl (Phase (r + 1))).prodCongr ((wordEquiv (r + 1)).prodCongr flipEquiv)
  apply Fintype.sum_equiv E
  rintro ⟨τ, y, b⟩
  let a := heat u (fun p : ↥(packet (r + 1)) => p.val) τ
  let f := fairCenterAndWord (r + 1)
  change
    _ =
      (a * conditionalAtom (r + 1) δ τ (wordEquiv (r + 1) y, flipBit b) - a * f) ^ 2 / (a * f)
  rw [conditionalAtom_eq_native]
  dsimp only [a]
  rw [heat_eq_native u hu hs]
  rfl

end
end C202
