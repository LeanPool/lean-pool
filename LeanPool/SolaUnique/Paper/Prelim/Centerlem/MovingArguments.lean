/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.Construction
public import Mathlib.Topology.Order.Basic
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Centerlem: Moving Arguments -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper.centerlem

variable {n : ℕ}

private theorem continuous_capped_power {p : ℝ} (hp : 2 < p) :
    Continuous (cappedPower (n := n) p) := by
  have hpow : Continuous (fun z : Fin n → ℝ => len z ^ (p - 2)) :=
    continuous_len.rpow_const (fun _ => Or.inr (by linarith))
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : len z = 0
  · refine (hpow.smul continuous_id).continuousAt.congr_of_eventuallyEq ?_
    have hball : ∀ᶠ w in 𝓝 z, len w < 3 :=
      (isOpen_lt continuous_len continuous_const).mem_nhds (by simp [hz])
    filter_upwards [hball] with w hw
    unfold cappedPower
    congr 1
    apply min_eq_left
    by_cases hw₀ : len w = 0
    · rw [hw₀, Real.zero_rpow (by linarith : p - 2 ≠ 0), inv_zero, mul_zero]
    · have hpos : 0 < len w := lt_of_le_of_ne (len_nonneg w) (Ne.symm hw₀)
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, ← Real.rpow_add_one hw₀,
        show p - 2 + 1 = p - 1 by ring]
      exact Real.rpow_le_rpow hpos.le hw.le (by linarith)
  · exact (hpow.continuousAt.min
      (continuousAt_const.mul (continuous_len.continuousAt.inv₀ hz))).smul continuousAt_id

private theorem moving_pointwise {p : ℝ} (hp : 2 < p) (M₁ H : ℝ)
    (a : (Fin n → ℝ) → (Fin n → ℝ)) (ha : Continuous a) :
    let aScaled := fun (q : (Fin n → ℝ) × (Fin n → ℝ)) => H ^ (1 - p) • a (q.1 + H • q.2)
    let bScaled := fun q =>
      cutoff (len q.2) • (aScaled q - aScaled (q.1, 0)) + M₁ • cappedPower p q.2
    let PScaled := fun q => aScaled q - bScaled q
    (Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => H ^ (p - 1) • bScaled (q.1, H⁻¹ • q.2)) ∧
    (Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => H ^ (p - 1) • PScaled (q.1, H⁻¹ • q.2)) := by
  intro aScaled bScaled PScaled
  have harg : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 + H • q.2) :=
    continuous_fst.add (continuous_snd.const_smul H)
  have haScaled : Continuous aScaled :=
    (ha.comp harg).const_smul (H ^ (1 - p))
  have horigin : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => aScaled (q.1, 0)) :=
    haScaled.comp (continuous_fst.prodMk continuous_const)
  have hcut : Continuous (fun z : Fin n → ℝ => cutoff (len z)) :=
    continuous_const.min (continuous_const.max (continuous_len.sub continuous_const))
  have hbScaled : Continuous bScaled :=
    ((hcut.comp continuous_snd).smul (haScaled.sub horigin)).add
      (((continuous_capped_power hp).comp continuous_snd).const_smul M₁)
  have hundo : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (q.1, H⁻¹ • q.2)) :=
    continuous_fst.prodMk (continuous_snd.const_smul H⁻¹)
  exact ⟨(hbScaled.comp hundo).const_smul (H ^ (p - 1)),
    ((haScaled.sub hbScaled).comp hundo).const_smul (H ^ (p - 1))⟩

/-- `centerlem#moving-arguments`: for a fixed weight
and the single parameter from (monob1), the two fields converge with the shifts and arguments
on one full-measure set of spatial points. -/
theorem moving_arguments (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    let Λ' : ℝ := (2 : ℝ) ^ (p - 1) * Λ
    let cStar : ℝ := 2 * Λ' * (1 + (3 : ℝ) ^ (p - 1))
    let M₁ : ℝ := max ((2 : ℝ) ^ p * cStar) 1
    ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ)),
      Bornology.IsBounded (Ω : Set (Fin n → ℝ)) → IsConnected (Ω : Set (Fin n → ℝ)) →
      IsLipschitzDomain (Ω : Set (Fin n → ℝ)) →
      ∀ a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
      ∀ H : (Fin n → ℝ) → ℝ, AEMeasurable H (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), 1 ≤ H x) →
      let aScaled := fun (ξ : (Fin n → ℝ) → (Fin n → ℝ)) x z => H x ^ (1 - p) • a x (ξ x + H x • z)
      let bScaled := fun ξ x z => cutoff (len z) • (aScaled ξ x z - aScaled ξ x 0) + M₁ •
          cappedPower p z
      let PScaled := fun ξ x z => aScaled ξ x z - bScaled ξ x z
      let b := fun ξ x z => H x ^ (p - 1) • bScaled ξ x ((H x)⁻¹ • z)
      let P := fun ξ x z => H x ^ (p - 1) • PScaled ξ x ((H x)⁻¹ • z)
      ∀ (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (ξs : ℕ → (Fin n → ℝ) → (Fin n → ℝ)),
        AEMeasurable ξ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        (∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξ x) ≤ H x) →
        (∀ j, AEMeasurable (ξs j) (volume.restrict (Ω : Set (Fin n → ℝ)))) →
        (∀ j, ∀ x ∈ (Ω : Set (Fin n → ℝ)), len (ξs j x) ≤ H x) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), Tendsto (fun j => ξs j x) atTop (𝓝 (ξ x))) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
          ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
            Tendsto (fun j => b (ξs j) x (zs j)) atTop (𝓝 (b ξ x z)) ∧
            Tendsto (fun j => P (ξs j) x (zs j)) atTop (𝓝 (P ξ x z)) := by
  intro Λ' cStar M₁ n hpn Ω _hΩb _hΩc _hΩL a ha _hGrowth H _hHm _hH aScaled bScaled PScaled b P
    ξ ξs _hξm _hξ _hξsm _hξs hshift
  filter_upwards [ha.2, hshift] with x hx hξx zs z hzs
  obtain ⟨hb, hP⟩ := moving_pointwise hp M₁ (H x) (a x) hx
  have hPair : Tendsto (fun j => (ξs j x, zs j)) atTop (𝓝 (ξ x, z)) := hξx.prodMk_nhds hzs
  have hbAt := hb.continuousAt (x := (ξ x, z))
  have hPAt := hP.continuousAt (x := (ξ x, z))
  have hbLim := hbAt.tendsto.comp hPair
  have hPLim := hPAt.tendsto.comp hPair
  exact ⟨hbLim, hPLim⟩

end PLaplace.Paper.centerlem

end
