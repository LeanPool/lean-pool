/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.MixedPair
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Centerlem: Step2 -/

public section

open MeasureTheory

namespace PLaplace.Paper.centerlem

variable {n : ℕ}

private theorem reverse_pairing (b : (Fin n → ℝ) → (Fin n → ℝ)) (u v : Fin n → ℝ) :
    dot (b v - b u) (v - u) = dot (b u - b v) (u - v) := by
  rw [← neg_sub (b u) (b v), ← neg_sub u v, dot_neg_left,
    ← neg_one_smul ℝ (u - v), dot_smul]
  ring

/-- `centerlem#step2`: the inside, outside and mixed estimates give
the uniform monotonicity bound for the single choice of `M₁` in (monob1). -/
theorem step2 (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    let Λ' : ℝ := (2 : ℝ) ^ (p - 1) * Λ
    let cStar : ℝ := 2 * Λ' * (1 + (3 : ℝ) ^ (p - 1))
    let M₁ : ℝ := max ((2 : ℝ) ^ p * cStar) 1
    let ν₁ : ℝ := (2 : ℝ) ^ (2 - p) * min ν (min cStar 1)
    ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ)),
      Bornology.IsBounded (Ω : Set (Fin n → ℝ)) → IsConnected (Ω : Set (Fin n → ℝ)) →
      IsLipschitzDomain (Ω : Set (Fin n → ℝ)) →
      ∀ a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
      ∀ (H : (Fin n → ℝ) → ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ)),
        AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))) →
        AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), 1 ≤ H x ∧ len (ξ x) ≤ H x) →
      let aScaled := fun x z => H x ^ (1 - p) • a x (ξ x + H x • z)
      let bScaled := fun x z =>
        cutoff (len z) • (aScaled x z - aScaled x 0) + M₁ • cappedPower p z
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ u v,
        (len u ≤ 3 → len v ≤ 3 →
          cStar * (len u + len v) ^ (p - 2) * len (u - v) ^ (2 : ℕ) ≤
            dot (bScaled x u - bScaled x v) (u - v)) ∧
        (3 ≤ len u → 3 ≤ len v →
          ν * len (u - v) ^ p ≤ dot (bScaled x u - bScaled x v) (u - v)) ∧
        ν₁ * len (u - v) ^ p ≤ dot (bScaled x u - bScaled x v) (u - v) := by
  intro Λ' cStar M₁ ν₁ n hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm hAdmissible aScaled bScaled
  have hInside := inside_pair p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm
      hAdmissible
  have hOutside := outside_pair p hp ν Λ hν hνΛ hpn Ω hΩb hΩc hΩL a ha haGrowth H ξ hHm hξm
    hAdmissible M₁ (zero_le_one.trans (le_max_right _ _))
  have hi : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ u v, len u ≤ 3 → len v ≤ 3 →
      cStar * len (u - v) ^ p ≤ dot (bScaled x u - bScaled x v) (u - v) := by
    filter_upwards [hInside] with x hx u v hu hv
    exact (hx u v hu hv).2.trans (hx u v hu hv).1
  have ho : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ u v, 3 ≤ len u → 3 ≤ len v →
      ν * len (u - v) ^ p ≤ dot (bScaled x u - bScaled x v) (u - v) := by
    filter_upwards [hOutside] with x hx u v hu hv
    exact (hx u v hu hv).2.trans (hx u v hu hv).1
  have hm := mixed_pair p hp ν Λ hν hνΛ Ω bScaled hi ho
  have hc : 0 ≤ cStar := by
    dsimp [cStar, Λ']
    have hΛ : 0 ≤ Λ := (hν.trans hνΛ).le
    positivity
  have hν₁min : ν₁ ≤ min ν (min cStar 1) := by
    exact mul_le_of_le_one_left (le_min hν.le (le_min hc zero_le_one))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have hν₁c := hν₁min.trans ((min_le_right ν (min cStar 1)).trans (min_le_left cStar 1))
  have hν₁ν := hν₁min.trans (min_le_left ν (min cStar 1))
  filter_upwards [hInside, hi, ho, hm] with x hx hxi hxo hxm u v
  refine ⟨fun hu hv => (hx u v hu hv).1, hxo u v, ?_⟩
  have useMixed (u v : Fin n → ℝ) (hu : len u < 3) (hv : 3 < len v) :
      ν₁ * len (u - v) ^ p ≤ dot (bScaled x u - bScaled x v) (u - v) := by
    obtain ⟨⟨t, ⟨ht, ht₃⟩, _⟩, h⟩ := hxm u v hu hv
    exact (h t ht ht₃).2.2.2.2.2
  have hd := Real.rpow_nonneg (len_nonneg (u - v)) p
  by_cases hin : len u ≤ 3 ∧ len v ≤ 3
  · exact (mul_le_mul_of_nonneg_right hν₁c hd).trans (hxi u v hin.1 hin.2)
  by_cases hout : 3 ≤ len u ∧ 3 ≤ len v
  · exact (mul_le_mul_of_nonneg_right hν₁ν hd).trans (hxo u v hout.1 hout.2)
  rcases le_or_gt (len u) 3 with hu | hu
  · have hv : 3 < len v := lt_of_not_ge (fun hv => hin ⟨hu, hv⟩)
    have hu' : len u < 3 := lt_of_not_ge (fun hu' => hout ⟨hu', hv.le⟩)
    exact useMixed u v hu' hv
  · have hv : len v < 3 := lt_of_not_ge (fun hv => hout ⟨hu.le, hv⟩)
    simpa only [reverse_pairing (bScaled x) u v, len_sub_comm v u] using useMixed v u hv hu

end PLaplace.Paper.centerlem

end
