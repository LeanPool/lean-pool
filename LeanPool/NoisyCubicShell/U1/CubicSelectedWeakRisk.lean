/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedWeakPrediction

/-! # Cubic Selected Weak Risk -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Physical loss of a fixed shell-only rule under the actual Haar clean factor. -/
def cubicHaarDecisionRisk (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (d : CubeOutput R → Bit) : ℝ :=
  selectedPhysicalRisk Subtype.val (cubicPacketCenter R) (cubicPacketShell R) u hu hs δ
    (cubicHaarMass (cubicPredictionPacket R)) (cubicHaarExtend (cubicPredictionPacket R)) d

/-- Actual selected alignment is a weighted average over all thermal vectors. -/
def cubicSelectedAlignment (r : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (d : CubeOutput (r + 1) → Bit) : ℝ :=
  let O := cubicPredictionPacket (r + 1)
  let : DecidableEq ↥O := Classical.decEq _
  ∑ h : (↥O → Bit),
    selectedThermalAtom u hu hs (fun x : ↥O => x.val) h * cubicFixedHeatAlignment r δ h d

/-- Finite normalized triple-product risk can be evaluated by thermal alignment
after the clean and detector coordinates are independently summed out. -/
theorem tripleProduct_advantage {H G E : Type*} [Fintype H] [Fintype G] [Fintype E]
    (T : H → ℝ) (Gm : G → ℝ) (D : E → ℝ) (hT : ∑ h, T h = 1) (hG : ∑ g, Gm g = 1)
    (hD : ∑ e, D e = 1) (d t : H × (G × E) → Bit) :
    1 / 2 - bitRisk (spinDataProduct T (spinDataProduct Gm D)) d t =
      (∑ h,
          T h * (∑ g, Gm g * (∑ e, D e * (bitSign (d (h, g, e)) * bitSign (t (h, g, e)))))) /
        2 :=
  by
  let P := spinDataProduct T (spinDataProduct Gm D)
  have hP :=
    spinDataProduct_total T (spinDataProduct Gm D) hT (spinDataProduct_total Gm D hG hD)
  change 1 / 2 - bitRisk P d t = _
  rw [bitRisk_formula P hP]
  have hVal :
    bitAlignment P d t =
      ∑ h, T h * (∑ g, Gm g * (∑ e, D e * (bitSign (d (h, g, e)) * bitSign (t (h, g, e))))) :=
    by
    unfold bitAlignment P spinDataProduct
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro g _
    simp only [mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  rw [← hVal]
  ring

/-- Actual physical shell decision advantage decomposes into the exact
fixed-heat signed alignments. The heat remains hidden from the decision. -/
theorem selectedHaarRisk_alignment (r : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (d : CubeOutput (r + 1) → Bit) :
    (1 : ℝ) / 2 - cubicHaarDecisionRisk (r + 1) u hu hs δ d =
      cubicSelectedAlignment r u hu hs δ d / 2 :=
  by
  let O := cubicPredictionPacket (r + 1)
  let : DecidableEq ↥O := Classical.decEq _
  let T := selectedThermalAtom u hu hs (fun x : ↥O => x.val)
  let G := cubicHaarMass O
  let D := physicalDetectorMass (W := ↥(sites (r + 1))) δ
  let d' (p : (↥O → Bit) × (CubicGroundDual O × (↥(sites (r + 1)) → Bool))) :=
    d (selectedShellOutput (cubicHaarExtend O p.2.1) (p.1 ∘ cubicPacketShell (r + 1)) p.2.2)
  let t' (p : (↥O → Bit) × (CubicGroundDual O × (↥(sites (r + 1)) → Bool))) :=
    cubicHaarExtend O p.2.1 1 + p.1 (cubicPacketCenter (r + 1))
  have hT : ∑ h, T h = 1 := selectedThermalAtom_total u hu hs (fun x : ↥O => x.val)
  have hG : ∑ g, G g = 1 := cubicHaarMass_total O
  have hD : ∑ e, D e = 1 := physicalDetectorMass_total (W := ↥(sites (r + 1))) δ
  exact tripleProduct_advantage T G D hT hG hD d' t'

theorem selectedHaarRisk_half_upper (r : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (_hδ₀ : 0 ≤ δ) (_hδ₁ : δ ≤ 1) : cubicSelectedHaarRisk (r + 1) u hu hs δ ≤ 1 / 2 :=
  by
  let O := cubicPredictionPacket (r + 1)
  let : DecidableEq ↥O := Classical.decEq _
  let T := selectedThermalAtom u hu hs (fun x : ↥O => x.val)
  let J (d : CubeOutput (r + 1) → Bit) := ∑ h, T h * cubicFixedHeatAlignment r δ h d
  let d₀ (_ : CubeOutput (r + 1)) : Bit := 0
  let d₁ (_ : CubeOutput (r + 1)) : Bit := 1
  have hNeg : J d₁ = -J d₀ := by
    unfold J
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro h _
    unfold cubicFixedHeatAlignment d₀ d₁
    have hzero : bitSign (0 : Bit) = 1 := by simp [bitSign]
    have hone : bitSign (1 : Bit) = -1 := by simp [bitSign]
    simp only [hzero, hone, one_mul, neg_one_mul, mul_neg, sum_neg_distrib]
  have close (d : CubeOutput (r + 1) → Bit) (hd : 0 ≤ J d) :
    cubicSelectedHaarRisk (r + 1) u hu hs δ ≤ 1 / 2 :=
    by
    have hAlign := selectedHaarRisk_alignment r u hu hs δ d
    have hBayes :=
      selectedBestRule_min Subtype.val (cubicPacketCenter (r + 1)) (cubicPacketShell (r + 1))
        u hu hs δ (cubicHaarMass O) (cubicHaarExtend O) d
    unfold cubicSelectedHaarRisk
    apply hBayes.trans
    change cubicHaarDecisionRisk (r + 1) u hu hs δ d ≤ 1 / 2
    change 0 ≤ cubicSelectedAlignment r u hu hs δ d at hd
    linarith only [hAlign, hd]
  by_cases h : 0 ≤ J d₀
  · exact close d₀ h
  · apply close d₁
    linarith only [hNeg, lt_of_not_ge h]

/-- Native weak bound for the exact same selected Haar + thermal + detector
Bayes risk as the strong theorem. No external zero-label theorem is used. -/
theorem cubicSelectedHaarRisk_weak (r : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {a₀ : ℝ} (ha : biasScale r (δ ^ 2) ≤ a₀) (ha₁ : a₀ < 1) :
    0 ≤ 1 / 2 - cubicSelectedHaarRisk (r + 1) u hu hs δ ∧
      1 / 2 - cubicSelectedHaarRisk (r + 1) u hu hs δ ≤
        Real.sqrt (16 / sideLength r * (a₀ / (1 - a₀) ^ 2)) / 2 :=
  by
  let O := cubicPredictionPacket (r + 1)
  let : DecidableEq ↥O := Classical.decEq _
  let T := selectedThermalAtom u hu hs (fun x : ↥O => x.val)
  let d :=
    selectedBestRule Subtype.val (cubicPacketCenter (r + 1)) (cubicPacketShell (r + 1)) u hu
      hs δ (cubicHaarMass O) (cubicHaarExtend O)
  have h := selectedHaarRisk_alignment r u hu hs δ d
  refine ⟨sub_nonneg.mpr (selectedHaarRisk_half_upper r u hu hs δ hδ₀ hδ₁), ?_⟩
  change 1 / 2 - cubicHaarDecisionRisk (r + 1) u hu hs δ d ≤ _
  rw [h]
  refine div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 2)
  change (∑ h, T h * cubicFixedHeatAlignment r δ h d) ≤ _
  calc
    _ ≤ ∑ h, T h * Real.sqrt (cubeW r 1 (δ ^ 2)) :=
      sum_le_sum fun h' _ =>
        mul_le_mul_of_nonneg_left (cubicFixedHeat_alignment_le r δ h' d)
          (selectedThermalAtom_nonneg u hu hs _ h')
    _ = Real.sqrt (cubeW r 1 (δ ^ 2)) := by
      rw [← sum_mul, selectedThermalAtom_total u hu hs _, one_mul]
    _ ≤ _ :=
      Real.sqrt_le_sqrt (cubeW_marked_le r 1 (sq_nonneg _) ha ha₁ (cube_relationCount_one r))

/-- Original weak inverse-radius physical prediction tends to chance. Its
proof uses only the native marked all-order count and not zero-label decay. -/
theorem cubicSelectedHaarRisk_weak_limit (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℕ → ℝ) (hδ₀ : ∀ r, 0 ≤ δ r) (hδ₁ : ∀ r, δ r ≤ 1) {a₀ : ℝ} (ha₁ : a₀ < 1)
    (ha : ∀ᶠ r : ℕ in atTop, biasScale r ((δ r) ^ 2) ≤ a₀) :
    Tendsto (fun r => cubicSelectedHaarRisk (r + 1) u hu hs (δ r)) atTop (𝓝 ((1 : ℝ) / 2)) :=
  by
  let e (r : ℕ) := Real.sqrt (16 / sideLength r * (a₀ / (1 - a₀) ^ 2)) / 2
  have hi := (tendsto_inv_atTop_zero.comp cubeside_atTop).const_mul (16 : ℝ)
  have h0 : Tendsto (fun r => 16 / sideLength r * (a₀ / (1 - a₀) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul] using
      hi.mul_const (a₀ * ((1 - a₀) ^ 2)⁻¹)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Real.sqrt_zero, zero_div, Function.comp_apply] using
      ((Real.continuous_sqrt.tendsto (0 : ℝ)).comp h0).div_const 2
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ) / 2) atTop (𝓝 ((1 : ℝ) / 2)) := tendsto_const_nhds
  have hl : Tendsto (fun r => (1 : ℝ) / 2 - e r) atTop (𝓝 ((1 : ℝ) / 2)) := by
    simpa using hc.sub he
  have hb :
    ∀ᶠ r : ℕ in atTop,
      (1 : ℝ) / 2 - e r ≤ cubicSelectedHaarRisk (r + 1) u hu hs (δ r) ∧
        cubicSelectedHaarRisk (r + 1) u hu hs (δ r) ≤ (1 : ℝ) / 2 :=
    by
    filter_upwards [ha] with r hr
    have h := cubicSelectedHaarRisk_weak r u hu hs (δ r) (hδ₀ r) (hδ₁ r) hr ha₁
    exact ⟨by dsimp [e]; linarith only [h.2], sub_nonneg.mp h.1⟩
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hc (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2)

end
end U1.Chi
