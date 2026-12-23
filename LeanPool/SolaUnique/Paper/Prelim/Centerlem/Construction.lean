/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTermLimits

/-! # Centerlem: Construction -/

public section

open MeasureTheory

namespace PLaplace.Paper.centerlem

variable {n : ℕ}

/-- The cutoff `θ(t) = min {1, (t - 1)₊}` used in the centering construction. -/
@[expose] noncomputable def cutoff (t : ℝ) : ℝ :=
  min 1 (max 0 (t - 1))

/-- The capped radial field from the proof of Lemma `centerlem`. The formula evaluates to zero at
the origin. -/
@[expose] noncomputable def cappedPower (p : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  min (len z ^ (p - 2)) ((3 : ℝ) ^ (p - 1) * (len z)⁻¹) • z

private theorem cappedPower_eq_on_ball {p : ℝ} (hp : 2 < p) {z : Fin n → ℝ}
    (hz : len z ≤ 3) : cappedPower p z = len z ^ (p - 2) • z := by
  unfold cappedPower
  congr 1
  apply min_eq_left
  by_cases h : len z = 0
  · rw [h, Real.zero_rpow (by linarith : p - 2 ≠ 0), inv_zero, mul_zero]
  · have hpos : 0 < len z := lt_of_le_of_ne (len_nonneg z) (Ne.symm h)
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, ← Real.rpow_add_one h,
      show p - 2 + 1 = p - 1 by ring]
    exact Real.rpow_le_rpow hpos.le hz (by linarith)

private theorem len_cappedPower_le (p : ℝ) (z : Fin n → ℝ) :
    len (cappedPower p z) ≤ (3 : ℝ) ^ (p - 1) := by
  have hlen := len_nonneg z
  have h₃ : 0 ≤ (3 : ℝ) ^ (p - 1) := by positivity
  unfold cappedPower
  rw [len_smul_of_nonneg (le_min (Real.rpow_nonneg hlen _) (mul_nonneg h₃ (inv_nonneg.mpr hlen)))]
  by_cases h : len z = 0
  · rw [h, mul_zero]
    exact h₃
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hlen).trans_eq
      (by rw [mul_assoc, inv_mul_cancel₀ h, mul_one])

private theorem continuous_cappedPower {p : ℝ} (hp : 2 < p) :
    Continuous (cappedPower (n := n) p) := by
  have hPower : Continuous (fun z : Fin n → ℝ => len z ^ (p - 2)) :=
    continuous_len.rpow_const (fun _ => Or.inr (by linarith))
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : len z = 0
  · refine (hPower.smul continuous_id).continuousAt.congr_of_eventuallyEq ?_
    have hball : ∀ᶠ y in nhds z, len y < 3 :=
      (isOpen_lt continuous_len continuous_const).mem_nhds (by simp [hz])
    filter_upwards [hball] with y hy
    exact cappedPower_eq_on_ball hp hy.le
  · exact ((hPower.continuousAt.min
      (continuousAt_const.mul (continuous_len.continuousAt.inv₀ hz))).smul continuousAt_id)

private theorem caratheodory_affine_rescaling {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {s t : (Fin n → ℝ) → ℝ} {ξ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hs : AEMeasurable s (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ht : AEMeasurable t (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hξ : AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    IsCaratheodory Ω (fun x z => s x • a x (ξ x + t x • z)) := by
  constructor
  · intro z
    exact hs.smul (aestronglyMeasurable_caratheodory_comp ha
      (hξ.add (ht.smul aemeasurable_const)).aestronglyMeasurable).aemeasurable
  · filter_upwards [ha.2] with x hx
    exact (hx.comp (continuous_const.add (continuous_id.const_smul (t x)))).const_smul (s x)

private theorem rescaled_pointwise_growth {p Λ H : ℝ} (hp : 2 < p) (hΛ : 0 ≤ Λ)
    (hH : 1 ≤ H) {ξ : Fin n → ℝ} (hξ : len ξ ≤ H) {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : ∀ z, len (a z) ≤ Λ * (1 + len z ^ (p - 1))) (z : Fin n → ℝ) :
    len (H ^ (1 - p) • a (ξ + H • z)) ≤ ((2 : ℝ) ^ (p - 1) * Λ) * (1 + len z ^ (p - 1)) := by
  have hHpos : 0 < H := by linarith
  have hScale : 0 ≤ H ^ (1 - p) := by positivity
  have hScale_le : H ^ (1 - p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hH (by linarith)
  have hCancel : H ^ (1 - p) * H ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hHpos, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
  have hLen : len (ξ + H • z) ≤ H * (1 + len z) :=
    (len_add_le _ _).trans (by rw [len_smul_of_nonneg hHpos.le, mul_add, mul_one]; gcongr)
  have hPow := NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_mul_rpow_add_rpow
    1 ⟨len z, len_nonneg z⟩ (show 1 ≤ p - 1 by linarith))
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_one, NNReal.coe_ofNat,
    Real.one_rpow] at hPow
  change (1 + len z) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1 - 1) *
    (1 + len z ^ (p - 1)) at hPow
  rw [show p - 1 - 1 = p - 2 by ring] at hPow
  have hLenPow := Real.rpow_nonneg (len_nonneg z) (p - 1)
  have hTwo : 1 ≤ (2 : ℝ) ^ (p - 2) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hOne : 1 ≤ (2 : ℝ) ^ (p - 2) * (1 + len z ^ (p - 1)) :=
    hTwo.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hLenPow))
  rw [len_smul_of_nonneg hScale]
  calc
    _ ≤ H ^ (1 - p) * (Λ * (1 + (H * (1 + len z)) ^ (p - 1))) := by
      refine mul_le_mul_of_nonneg_left ((ha _).trans ?_) hScale
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow (len_nonneg _) hLen (by linarith))) hΛ
    _ = Λ * (H ^ (1 - p) + (1 + len z) ^ (p - 1)) := by
      rw [Real.mul_rpow hHpos.le (by linarith [len_nonneg z])]
      linear_combination Λ * (1 + len z) ^ (p - 1) * hCancel
    _ ≤ Λ * (1 + (2 : ℝ) ^ (p - 2) * (1 + len z ^ (p - 1))) := by gcongr
    _ ≤ Λ * ((2 : ℝ) ^ (p - 2) * (1 + len z ^ (p - 1)) +
        (2 : ℝ) ^ (p - 2) * (1 + len z ^ (p - 1))) := by gcongr
    _ = _ := by
      have hCoefficient : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 2) * 2 := by
        conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring]
        exact Real.rpow_add_one (by norm_num) _
      rw [hCoefficient]
      ring

private theorem rescaled_pointwise_monotonicity {p ν H : ℝ} (hH : 0 < H) (ξ : Fin n → ℝ)
    {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : ∀ z₁ z₂, ν * len (z₁ - z₂) ^ p ≤ dot (a z₁ - a z₂) (z₁ - z₂))
    (z₁ z₂ : Fin n → ℝ) :
    ν * len (z₁ - z₂) ^ p ≤
      dot (H ^ (1 - p) • a (ξ + H • z₁) - H ^ (1 - p) • a (ξ + H • z₂)) (z₁ - z₂) := by
  let w₁ := ξ + H • z₁
  let w₂ := ξ + H • z₂
  have hw : w₁ - w₂ = H • (z₁ - z₂) := by
    dsimp [w₁, w₂]
    rw [add_sub_add_left_eq_sub, smul_sub]
  have hCancel : H ^ (1 - p) * H ^ p = H := by
    rw [← Real.rpow_add hH, show 1 - p + p = 1 by ring, Real.rpow_one]
  change ν * len (z₁ - z₂) ^ p ≤
    dot (H ^ (1 - p) • a w₁ - H ^ (1 - p) • a w₂) (z₁ - z₂)
  apply (mul_le_mul_iff_right₀ hH).mp
  calc
    _ = H ^ (1 - p) * (ν * len (w₁ - w₂) ^ p) := by
      rw [hw, len_smul_of_nonneg hH.le, Real.mul_rpow hH.le (len_nonneg _)]
      linear_combination -ν * len (z₁ - z₂) ^ p * hCancel
    _ ≤ H ^ (1 - p) * dot (a w₁ - a w₂) (w₁ - w₂) :=
      mul_le_mul_of_nonneg_left (ha w₁ w₂) (by positivity)
    _ = _ := by rw [hw, dot_smul, ← smul_sub, DMOP.DE1_dot_smul_left]; ring

/-- `centerlem#construction`. For every admissible shift and every
`M₁ ≥ 1`, the formulas give Carathéodory fields and the decomposition (sc1). The rescaled
field has the original monotonicity constant, and the bound on its centered difference is
uniform over the closed ball of radius three. -/
theorem construction (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    let Λ' : ℝ := (2 : ℝ) ^ (p - 1) * Λ
    let cStar : ℝ := 2 * Λ' * (1 + (3 : ℝ) ^ (p - 1))
    let hνΛ' : ν < Λ' := hνΛ.trans_le (le_mul_of_one_le_left (hν.trans hνΛ).le
      (Real.one_le_rpow (by norm_num) (by linarith)))
    ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ)),
      Bornology.IsBounded (Ω : Set (Fin n → ℝ)) → IsConnected (Ω : Set (Fin n → ℝ)) →
      IsLipschitzDomain (Ω : Set (Fin n → ℝ)) →
      ∀ (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
      ∀ (H : (Fin n → ℝ) → ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ)),
        AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))) →
        AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), 1 ≤ H x ∧ len (ξ x) ≤ H x) →
        ∀ M₁ : ℝ, 1 ≤ M₁ →
          let aScaled := fun x z => H x ^ (1 - p) • a x (ξ x + H x • z)
          let aStar := fun x z => aScaled x z - aScaled x 0
          let bScaled := fun x z => cutoff (len z) • aStar x z + M₁ • cappedPower p z
          let PScaled := fun x z => aScaled x z - bScaled x z
          let bξ := fun x z => H x ^ (p - 1) • bScaled x ((H x)⁻¹ • z)
          let Pξ := fun x z => H x ^ (p - 1) • PScaled x ((H x)⁻¹ • z)
          IsCaratheodory Ω aScaled ∧ SatisfiesGrowth Ω p hp hpn ν Λ' hν hνΛ' aScaled ∧
          cappedPower p (0 : Fin n → ℝ) = 0 ∧
          (∀ z : Fin n → ℝ, len z ≤ 3 → cappedPower p z = len z ^ (p - 2) • z) ∧
          (∀ z : Fin n → ℝ, len (cappedPower p z) ≤ (3 : ℝ) ^ (p - 1)) ∧
          IsCaratheodory Ω bScaled ∧ IsCaratheodory Ω PScaled ∧
          IsCaratheodory Ω bξ ∧ IsCaratheodory Ω Pξ ∧
          (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
            a x (ξ x + z) = bξ x z + Pξ x z ∧ (len z ≤ 3 → len (aStar x z) ≤ cStar)) := by
  intro Λ' cStar hνΛ' n hpn Ω _hΩb _hΩc _hΩL a ha hGrowth H ξ hHm hξm hAdmissible M₁ _hM₁
    aScaled aStar bScaled PScaled bξ Pξ
  have hΛ : 0 < Λ := hν.trans hνΛ
  have hΛ' : 0 < Λ' := hν.trans hνΛ'
  have haScaled : IsCaratheodory Ω aScaled :=
    caratheodory_affine_rescaling ha (hHm.pow aemeasurable_const) hHm hξm
  have hScaledGrowth : SatisfiesGrowth Ω p hp hpn ν Λ' hν hνΛ' aScaled := by
    unfold SatisfiesGrowth at hGrowth ⊢
    filter_upwards [hGrowth, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ z z₁ z₂
    obtain ⟨hH, hξ⟩ := hAdmissible x hxΩ
    exact ⟨rescaled_pointwise_growth hp hΛ.le hH hξ (fun w => (hx w 0 0).1) z,
      rescaled_pointwise_monotonicity (by linarith) (ξ x)
        (fun w₁ w₂ => (hx 0 w₁ w₂).2) z₁ z₂⟩
  have hT : Continuous (cappedPower (n := n) p) := continuous_cappedPower hp
  have hCutoff : Continuous (fun z : Fin n → ℝ => cutoff (len z)) :=
    continuous_const.min (continuous_const.max (continuous_len.sub continuous_const))
  have hbScaled : IsCaratheodory Ω bScaled := by
    constructor
    · intro z
      exact (((haScaled.1 z).sub (haScaled.1 0)).const_smul (cutoff (len z))).add
        (aemeasurable_const (b := M₁ • cappedPower p z))
    · filter_upwards [haScaled.2] with x hx
      exact (hCutoff.smul (hx.sub continuous_const)).add (hT.const_smul M₁)
  have hPScaled : IsCaratheodory Ω PScaled := by
    refine ⟨fun z => (haScaled.1 z).sub (hbScaled.1 z), ?_⟩
    filter_upwards [haScaled.2, hbScaled.2] with x ha' hb'
    exact ha'.sub hb'
  have undoCaratheodory (f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
      (hf : IsCaratheodory Ω f) :
      IsCaratheodory Ω (fun x z => H x ^ (p - 1) • f x ((H x)⁻¹ • z)) := by
    simpa only [zero_add, Pi.inv_apply] using caratheodory_affine_rescaling hf (hHm.pow
        aemeasurable_const)
      hHm.inv (aemeasurable_const (b := (0 : Fin n → ℝ)))
  refine ⟨haScaled, hScaledGrowth, by simp [cappedPower], fun _ => cappedPower_eq_on_ball hp,
      len_cappedPower_le p,
    hbScaled, hPScaled, undoCaratheodory bScaled hbScaled, undoCaratheodory PScaled hPScaled, ?_⟩
  unfold SatisfiesGrowth at hScaledGrowth
  filter_upwards [hScaledGrowth, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ z
  have hHpos : 0 < H x := by linarith [(hAdmissible x hxΩ).1]
  constructor
  · change a x (ξ x + z) =
      H x ^ (p - 1) • bScaled x ((H x)⁻¹ • z) +
        H x ^ (p - 1) • (aScaled x ((H x)⁻¹ • z) - bScaled x ((H x)⁻¹ • z))
    rw [← smul_add, add_sub_cancel]
    change a x (ξ x + z) =
      H x ^ (p - 1) • (H x ^ (1 - p) • a x (ξ x + H x • ((H x)⁻¹ • z)))
    have hUndo : H x • ((H x)⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hHpos.ne', one_smul]
    rw [hUndo, smul_smul, ← Real.rpow_add hHpos, show p - 1 + (1 - p) = 0 by ring,
      Real.rpow_zero, one_smul]
  · intro hz
    have hz' : len z ^ (p - 1) ≤ (3 : ℝ) ^ (p - 1) :=
      Real.rpow_le_rpow (len_nonneg z) hz (by linarith)
    have hOrigin := (hx 0 0 0).1
    rw [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), add_zero, mul_one] at hOrigin
    change len (aScaled x z - aScaled x 0) ≤ cStar
    calc
      _ ≤ len (aScaled x z) + len (aScaled x 0) := by
        simpa only [sub_zero, zero_sub, len_neg] using
          len_sub_le (aScaled x z) 0 (aScaled x 0)
      _ ≤ Λ' * (1 + (3 : ℝ) ^ (p - 1)) + Λ' := by
        exact add_le_add ((hx z 0 0).1.trans (by gcongr)) hOrigin
      _ ≤ cStar := by
        dsimp [cStar]
        have hThree : 0 ≤ (3 : ℝ) ^ (p - 1) := by positivity
        nlinarith [mul_nonneg hΛ'.le hThree]

end PLaplace.Paper.centerlem

end
