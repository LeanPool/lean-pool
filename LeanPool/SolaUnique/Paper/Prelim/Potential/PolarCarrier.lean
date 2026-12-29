/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Potential.PolarCarrier.Concentrated
import LeanPool.SolaUnique.Paper.Prelim.Potential.Conversions

/-!
# The polar part of the Riesz measure charges only infinite values
(`thm:potential#polar-carrier`)

Part (p-c) of Proposition `thm:potential`: "If
`μ = μ_d + μ_c` is the capacitary decomposition of the Riesz measure of `u`, then
`μ_c({u < ∞}) = 0`."

The clause (p-c) of `thm_potential`, word for word, for a centered field `b` in `Q`
(`IsCenteredField`): `u` is `b`-superharmonic in `Q` (the standing object of (p-b)), `μ` is its
Riesz measure (`Positive.IsRieszMeasure`), and the capacitary decomposition `μ = μ_d + μ_c` is
written out as in `capDec.local`: `μ_d` does not charge polar sets and `μ_c` is carried by a polar
set.
-/

@[expose] public section

open MeasureTheory

open scoped ContDiff

namespace PLaplace.Paper

/-- `thm:potential#polar-carrier`: for the capacitary decomposition
`μ = μ_d + μ_c` of the Riesz measure of a `b`-superharmonic `u`, `μ_c({u < ∞}) = 0`. -/
theorem thm_potential.polar_carrier {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbc : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hbc u) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ μ : Measure Q, Positive.IsRieszMeasure Q b u μ →
    ∀ μd μc : Measure Q, μ = μd + μc →
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → μd E = 0) →
      (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ μc Nᶜ = 0) →
      μc {x : Q | u (x : Fin n → ℝ) < ⊤} = 0 := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro μ hμ μd μc hsplit hdiff hcar
  obtain ⟨ν, Λ, hb⟩ := hbc
  obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
  have hsuper := positive_superharmonic hνΛ hstr hmono hu
  let : IsLocallyFiniteMeasure μ := hμ.2.2.1
  let : IsLocallyFiniteMeasure μd := Measure.isLocallyFiniteMeasure_of_le (μ := μ)
    (hsplit ▸ Measure.le_add_right le_rfl)
  let : IsLocallyFiniteMeasure μc := Measure.isLocallyFiniteMeasure_of_le (μ := μ)
    (hsplit ▸ Measure.le_add_left le_rfl)
  refine concentrated_measure_finite_value_eq_zero p hp hpn ν Λ hνΛ.1
    (hνΛ.1.trans_le hνΛ.2) Q b hstr hmono u μ μd μc hsuper hμ ⟨hsplit, ?_, ?_⟩
  · intro A hAQ hA hAp
    rw [Measure.map_apply measurable_subtypeVal hA]
    have himage : (Subtype.val : Q → Fin n → ℝ) '' (Subtype.val ⁻¹' A) = A :=
      by rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hAQ]
    apply hdiff _ (measurable_subtypeVal hA)
    rwa [himage]
  · obtain ⟨N, hN, hpN, hNull⟩ := hcar
    refine ⟨Subtype.val '' N, Set.image_subset_iff.mpr (fun x _ => x.property),
      (MeasurableEmbedding.subtypeVal Q.isOpen.measurableSet).measurableSet_image.mpr hN, hpN, ?_⟩
    have hmA : MeasurableSet ((Q : Set (Fin n → ℝ)) \ (Subtype.val : Q → Fin n → ℝ) '' N) :=
      Q.isOpen.measurableSet.diff
        ((MeasurableEmbedding.subtypeVal Q.isOpen.measurableSet).measurableSet_image.mpr hN)
    rw [Measure.map_apply (μ := μc) measurable_subtypeVal hmA]
    have he : (Subtype.val : Q → Fin n → ℝ) ⁻¹'
        ((Q : Set (Fin n → ℝ)) \ (Subtype.val : Q → Fin n → ℝ) '' N) = Nᶜ := by
      rw [Set.preimage_sdiff, Set.preimage_image_eq _ Subtype.val_injective]
      ext x
      exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
    rwa [he]


end PLaplace.Paper

end
