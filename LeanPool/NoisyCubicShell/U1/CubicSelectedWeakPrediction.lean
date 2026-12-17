/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicHaarFourierCoordinates
public import LeanPool.NoisyCubicShell.U1.CubicDetectorReadback

/-! # Cubic Selected Weak Prediction -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Fourier character of one actual shell read, in the counted marked span. -/
def cubicShellChar (r : ℕ) (p : CubeSites r) : AddChar (CubicFourierIndex r → F₂) ℝ :=
  encode (basisCoord (cubeLabel r) 1 (labelV (cubeLabel r) 1 p))

/-- The original physical center character in the same counted span. -/
def cubicCenterChar (r : ℕ) : AddChar (CubicFourierIndex r → F₂) ℝ :=
  encode (basisCoord (cubeLabel r) 1 (centerV (cubeLabel r) 1))

theorem cubicCenterChar_nonzero (r : ℕ) : cubicCenterChar r ≠ 0 :=
  by
  intro h
  have hc : basisCoord (cubeLabel r) 1 (centerV (cubeLabel r) 1) = 0 :=
    encode_injective (h.trans (map_zero encode).symm)
  have hc' := (basisCoord (cubeLabel r) 1).injective (hc.trans (map_zero _).symm)
  exact one_ne_zero (congrArg (fun x : CubicFourierSpan r => x.val) hc')

/-- True signed success correlation conditional on one whole thermal correction.
The clean field and detector are still averaged according to their actual laws. -/
def cubicFixedHeatAlignment (r : ℕ) (δ : ℝ) (h : ↥(cubicPredictionPacket (r + 1)) → Bit)
    (d : CubeOutput (r + 1) → Bit) : ℝ :=
  let O := cubicPredictionPacket (r + 1)
  ∑ g,
    cubicHaarMass O g *
      (∑ e,
        physicalDetectorMass δ e *
          (bitSign
              (d
                (selectedShellOutput (cubicHaarExtend O g) (h ∘ cubicPacketShell (r + 1))
                  e)) *
            bitSign (cubicHaarExtend O g 1 + h (cubicPacketCenter (r + 1)))))

/-- The frozen-heat physical correlation is the signed Fourier amplitude from
the validated marked relation count, tested only against the actual output word. -/
theorem cubicFixedHeat_alignment_eq (r : ℕ) (δ : ℝ)
    (h : ↥(cubicPredictionPacket (r + 1)) → Bit) (d : CubeOutput (r + 1) → Bit) :
    cubicFixedHeatAlignment r δ h d =
      ∑ y : CubeSites r → Bool,
        (bitSign (d (fun i => detectorBit (y i))) * bitSign (h (cubicPacketCenter (r + 1)))) *
          amp δ (cubicShellChar r) (fun i => decide (h (cubicPacketShell (r + 1) i) ≠ 0))
            (cubicCenterChar r) y :=
  by
  let O := cubicPredictionPacket (r + 1)
  let t (i : CubeSites r) := h (cubicPacketShell (r + 1) i)
  let H (i : CubeSites r) := decide (t i ≠ 0)
  let L := cubicShellChar r
  let c := cubicCenterChar r
  let z := bitSign (h (cubicPacketCenter (r + 1)))
  let o (y : CubeSites r → Bool) := bitSign (d (fun i => detectorBit (y i)))
  let n := (Fintype.card (CubicFourierIndex r → F₂) : ℝ)
  let F (k : CubicFourierIndex r → F₂) := cubicHaarExtend O (cubicHaarCoordinates r k)
  let K (k : CubicFourierIndex r → F₂) (y : CubeSites r → Bool) :=
    kernel δ (fun i => sign (H i) * L i k) y
  unfold cubicFixedHeatAlignment
  have hE (k : CubicFourierIndex r → F₂) :
    (∑ e,
        physicalDetectorMass δ e *
          (bitSign (d (selectedShellOutput (F k) (h ∘ cubicPacketShell (r + 1)) e)) *
            bitSign (F k 1 + h (cubicPacketCenter (r + 1))))) =
      ∑ y, K k y * (o y * (c k * z)) :=
    by
    let x (p : CubeSites r) := F k (cubeLabel r p) + t p
    have hr :=
      detector_response_expect δ x
        (fun y => bitSign (d y) * bitSign (F k 1 + h (cubicPacketCenter (r + 1))))
    refine hr.trans ?_
    apply sum_congr rfl
    intro y _
    have hh (i : CubeSites r) : bitSign (x i) = sign (H i) * L i k :=
      by
      change bitSign (F k (cubeLabel r i) + t i) = _
      rw [bitSign_add, bitSign_bad (t i), mul_comm]
      exact congrArg (sign (H i) * ·) (cubicHaarCoordinates_label_sign r k i)
    have hc : bitSign (F k 1 + h (cubicPacketCenter (r + 1))) = c k * z :=
      by
      rw [bitSign_add, cubicHaarCoordinates_center_sign]
      rfl
    simp only [K, o, hh, hc]
  let J (g : CubicGroundDual O) :=
    cubicHaarMass O g *
      (∑ e,
        physicalDetectorMass δ e *
          (bitSign
              (d
                (selectedShellOutput (cubicHaarExtend O g) (h ∘ cubicPacketShell (r + 1))
                  e)) *
            bitSign (cubicHaarExtend O g 1 + h (cubicPacketCenter (r + 1)))))
  change (∑ g, J g) = ∑ y, (o y * z) * amp δ L H c y
  rw [←
    Fintype.sum_equiv (cubicHaarCoordinates r) (fun k => J (cubicHaarCoordinates r k)) J
      (fun _ => rfl)]
  have hj (k : CubicFourierIndex r → F₂) :
    J (cubicHaarCoordinates r k) = (1 / n) * ∑ y, K k y * (o y * (c k * z)) :=
    by
    unfold J
    rw [cubicHaarCoordinates_mass r k, hE]
  simp_rw [hj, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  unfold amp
  change (∑ k, (1 / n) * (K k y * (o y * (c k * z)))) = (o y * z) * ((∑ k, c k * K k y) / n)
  simp only [div_eq_mul_inv, one_mul, ← mul_assoc, mul_sum]
  rw [sum_mul]
  exact sum_congr rfl fun k _ => by ring

theorem cubicFixedHeat_alignment_le (r : ℕ) (δ : ℝ)
    (h : ↥(cubicPredictionPacket (r + 1)) → Bit) (d : CubeOutput (r + 1) → Bit) :
    cubicFixedHeatAlignment r δ h d ≤ Real.sqrt (cubeW r 1 (δ ^ 2)) :=
  by
  let o (y : CubeSites r → Bool) := bitSign (d (fun i => detectorBit (y i)))
  let z := bitSign (h (cubicPacketCenter (r + 1)))
  let H (i : CubeSites r) := decide (h (cubicPacketShell (r + 1) i) ≠ 0)
  let c := cubicCenterChar r
  let L := cubicShellChar r
  rw [cubicFixedHeat_alignment_eq]
  change (∑ y, (o y * z) * amp δ L H c y) ≤ _
  have hb := conditional_signed_bound δ L c (encode_binary _) (cubicCenterChar_nonzero r) H
  have hW : W L c (δ ^ 2) = cubeW r 1 (δ ^ 2) :=
    by
    change
      W (fun i => encode (basisCoord (cubeLabel r) 1 (labelV (cubeLabel r) 1 i)))
          (encode (basisCoord (cubeLabel r) 1 (centerV (cubeLabel r) 1))) (δ ^ 2) =
        _
    rw [W_encodes_sums, span_enumerator]
    rfl
  rw [hW] at hb
  refine (sum_le_sum (fun y _ => ?_)).trans hb
  calc
    _ ≤ |(o y * z) * amp δ L H c y| := le_abs_self _
    _ = |amp δ L H c y| := by simp only [o, z, abs_mul, abs_bitSign_eq_one, one_mul]

end
end U1.Chi
