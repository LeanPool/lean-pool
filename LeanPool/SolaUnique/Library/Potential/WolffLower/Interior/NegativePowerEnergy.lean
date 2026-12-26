/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Common.Potential.RealPowerEnergy
public import LeanPool.SolaUnique.Library.Sobolev.Product.Local

/-!
# Negative-power energy estimates

A cutoff times a negative power is an admissible test. The resulting
Caccioppoli estimate is used to bound the gradient of a supersolution.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open scoped ContDiff Pointwise

/-- A scaled Young inequality: for `p > 1`, `L > 0`, `h ≥ 0`, `w > 0` and any `e`,
`h^{p-1} ≤ L^{p/(p-1)} h^p w^{-e p/(p-1)} + L^{-p} w^{e p}`. -/
theorem WI2_young_split {p e L h w : ℝ} (hp : 1 < p) (hL : 0 < L) (hh : 0 ≤ h) (hw : 0 < w) :
    h ^ (p - 1) ≤ L ^ (p / (p - 1)) * (h ^ p * w ^ (-(e * (p / (p - 1))))) +
      (L ^ p)⁻¹ * w ^ (e * p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hP : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hP1 : 1 ≤ p / (p - 1) := by rw [le_div_iff₀ hp1]; linarith
  have hA0 : 0 ≤ h ^ (p - 1) * w ^ (-e) * L := by positivity
  have hB0 : 0 ≤ w ^ e * L⁻¹ := by positivity
  have hAB : h ^ (p - 1) * w ^ (-e) * L * (w ^ e * L⁻¹) = h ^ (p - 1) := by
    rw [Real.rpow_neg hw.le]
    have hwe : w ^ e ≠ 0 := (Real.rpow_pos_of_pos hw e).ne'
    field_simp
  have hY := Real.young_inequality_of_nonneg hA0 hB0 hP
  have hAP : (h ^ (p - 1) * w ^ (-e) * L) ^ (p / (p - 1)) =
      L ^ (p / (p - 1)) * (h ^ p * w ^ (-(e * (p / (p - 1))))) := by
    rw [Real.mul_rpow (by positivity) hL.le, Real.mul_rpow (Real.rpow_nonneg hh _)
      (Real.rpow_nonneg hw.le _), ← Real.rpow_mul hh, ← Real.rpow_mul hw.le,
      show (p - 1) * (p / (p - 1)) = p by field_simp, show -e * (p / (p - 1)) = -(e * (p / (p - 1)))
        by ring]
    ring
  have hBp : (w ^ e * L⁻¹) ^ p = (L ^ p)⁻¹ * w ^ (e * p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) (inv_nonneg.2 hL.le), ← Real.rpow_mul hw.le,
      Real.inv_rpow hL.le]
    ring
  calc h ^ (p - 1) = h ^ (p - 1) * w ^ (-e) * L * (w ^ e * L⁻¹) := hAB.symm
    _ ≤ (h ^ (p - 1) * w ^ (-e) * L) ^ (p / (p - 1)) / (p / (p - 1)) +
          (w ^ e * L⁻¹) ^ p / p := hY
    _ ≤ (h ^ (p - 1) * w ^ (-e) * L) ^ (p / (p - 1)) + (w ^ e * L⁻¹) ^ p :=
        add_le_add (div_le_self (Real.rpow_nonneg hA0 _) hP1)
          (div_le_self (Real.rpow_nonneg hB0 _) hp.le)
    _ = _ := by rw [hAP, hBp]

section PowerTesting

open Metric _root_.PLaplace.Positive
open scoped Convolution ENNReal NNReal

/-- Caccioppoli inequality for the powers `V^{-(p+q)}`, `1 - p < q` (`Z4_cacc` with `0 < q`
relaxed to `1 - p < q`, i.e. any test exponent `a = p - 1 + q > 0`, and with the integrability of
the left side on `Q` added): with `V = max v (-δ/2) + δ`,
`∫_Q η^p |G|^p V^{-(p+q)} ≤ (2 p κ s^(1-p) / a) ∫_Q V^{-q} |∇η|^p`. -/
theorem WI2_Z4_cacc {n : ℕ} {p κ q s : ℝ} (hp1 : 1 < p) (hκ0 : 0 < κ) (hq : 1 - p < q)
    (hs0 : 0 < s) (hps : p * κ * s = (p - 1 + q) / 2) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hstruct : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsup : IsSupersolution Q p b v G)
    (hv0 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), 0 ≤ v y) {δ : ℝ} (hδ : 0 < δ)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) :
    Integrable (fun x => η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q))))
        (volume.restrict (Q : Set (Fin n → ℝ))) ∧
    (∫ x in (Q : Set (Fin n → ℝ)),
        η x ^ p * (len (G x) ^ p * (max (v x) (-(δ / 2)) + δ) ^ (-(p + q)))) ≤
      2 * p * κ * s ^ (1 - p) / (p - 1 + q) *
        ∫ x in (Q : Set (Fin n → ℝ)), (max (v x) (-(δ / 2)) + δ) ^ (-q) *
          len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  exact realPower_energy_le hp1 hκ0 hq hs0 hps hν hstruct hsup hv0 hδ hη hηc hηQ hη0

end PowerTesting

/-- **Caccioppoli inequality for a small negative power.**
For `p > 1`, `κ > 0` and `a > 0` there is `C > 0` such that for every field with coercivity
`ν > 0` and growth `κν` on `Q`, every open `V ⊆ Q`, every weak supersolution `(v, H)` in `V` with
`v ≥ 0` a.e. there, every `δ > 0` and every nonnegative smooth `η` with compact support in `V`:
`η^p |H|^p (v + δ)^{-(1+a)}` is integrable on `V` and
`∫_V η^p |H|^p (v + δ)^{-(1+a)} ≤ C ∫_V (v + δ)^{p-1-a} |Dη|^p`, with
`C = 2pκ s^{1-p} / a`, `s = a / (2pκ)`. The supersolution is tested with `η^p (v + δ)^{-a}`
using `PLaplace.WI2_Z4_cacc`; a.e. on `V`, `max v (-δ/2) + δ = v + δ`. -/
theorem WI2_cacc_neg (n : ℕ) (p κ a : ℝ) (hp : 1 < p) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (V : TopologicalSpace.Opens (Fin n → ℝ)), V ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        Positive.IsSupersolution V p b v H →
        (∀ᵐ y ∂(volume.restrict (V : Set (Fin n → ℝ))), 0 ≤ v y) →
      ∀ δ : ℝ, 0 < δ → ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (V : Set (Fin n → ℝ)) → (∀ y, 0 ≤ η y) →
        Integrable (fun y => η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))))
            (volume.restrict (V : Set (Fin n → ℝ))) ∧
        ∫ y in (V : Set (Fin n → ℝ)), η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a))) ≤
          C * ∫ y in (V : Set (Fin n → ℝ)),
            (v y + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
  have hs0 : 0 < a / (2 * p * κ) := by positivity
  refine ⟨2 * p * κ * (a / (2 * p * κ)) ^ (1 - p) / a, by positivity, ?_⟩
  intro Q b ν hν hb V hVQ v H hv hv0 δ hδ η hη hηc hηV hη0
  have hstruct : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1) :=
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVQ) hb.2.2
  have hps : p * κ * (a / (2 * p * κ)) = (p - 1 + (a - (p - 1))) / 2 := by
    field_simp
    ring
  obtain ⟨hI, hJ⟩ := WI2_Z4_cacc (q := a - (p - 1)) hp hκ (by linarith) hs0 hps hν hstruct hv
    hv0 hδ hη hηc hηV hη0
  have e1 : p - 1 + (a - (p - 1)) = a := by ring
  have e2 : -(p + (a - (p - 1))) = -(1 + a) := by ring
  have e3 : -(a - (p - 1)) = p - 1 - a := by ring
  rw [e2] at hI
  rw [e1, e2, e3] at hJ
  have hmax : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      max (v x) (-(δ / 2)) + δ = v x + δ :=
    hv0.mono fun x hx => by rw [max_eq_left (by linarith)]
  refine ⟨hI.congr (hmax.mono fun x hx => by simp only [hx]), ?_⟩
  calc ∫ y in (V : Set (Fin n → ℝ)), η y ^ p * (len (H y) ^ p * (v y + δ) ^ (-(1 + a)))
      = ∫ y in (V : Set (Fin n → ℝ)),
          η y ^ p * (len (H y) ^ p * (max (v y) (-(δ / 2)) + δ) ^ (-(1 + a))) :=
        integral_congr_ae (hmax.mono fun x hx => by simp only [hx])
    _ ≤ 2 * p * κ * (a / (2 * p * κ)) ^ (1 - p) / a * ∫ y in (V : Set (Fin n → ℝ)),
          (max (v y) (-(δ / 2)) + δ) ^ (p - 1 - a) *
            len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := hJ
    _ = 2 * p * κ * (a / (2 * p * κ)) ^ (1 - p) / a * ∫ y in (V : Set (Fin n → ℝ)),
          (v y + δ) ^ (p - 1 - a) * len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
        congr 1
        exact integral_congr_ae (hmax.mono fun x hx => by simp only [hx])

end PLaplace

end
