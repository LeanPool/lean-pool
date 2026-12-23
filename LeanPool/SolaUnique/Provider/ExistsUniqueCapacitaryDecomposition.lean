/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain

import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Paper.Prelim.CapDec.Construction

/-!
# Existence and uniqueness of the capacitary decomposition
-/

public section

open MeasureTheory Set

namespace PLaplace.Provider

-- Restriction to a carrier of both positive measures removes the diffuse part.
private theorem restrict_eq_sub_toSignedMeasure {X : Type*} [MeasurableSpace X]
    {μ νd : SignedMeasure X} {νp νm : Measure X} [IsFiniteMeasure νp] [IsFiniteMeasure νm]
    {E : Set X} (hE : MeasurableSet E)
    (hμ : μ = νd + (νp.toSignedMeasure - νm.toSignedMeasure))
    (hd : νd.totalVariation E = 0) (hp : νp Eᶜ = 0) (hm : νm Eᶜ = 0) :
    μ.restrict E = νp.toSignedMeasure - νm.toSignedMeasure := by
  have hd0 : νd.restrict E = 0 := by
    refine VectorMeasure.ext fun T hT => ?_
    rw [VectorMeasure.restrict_apply _ hE hT, zero_apply]
    exact νd.null_of_totalVariation_zero (measure_mono_null inter_subset_right hd)
  have hpE : νp.restrict E = νp := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hp)
  have hmE : νm.restrict E = νm := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hm)
  rw [hμ, VectorMeasure.restrict_add, hd0, zero_add, VectorMeasure.restrict_sub,
    VectorMeasure.restrict_toSignedMeasure hE, VectorMeasure.restrict_toSignedMeasure hE,
    Measure.toSignedMeasure_congr hpE, Measure.toSignedMeasure_congr hmE]

/-- Every finite signed measure on `𝓜` has exactly one capacitary decomposition. -/
theorem existsUnique_capacitaryDecomposition {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (μ : SignedMeasure ↥(P.carrier Ω)) :
    ∃! d : SignedMeasure ↥(P.carrier Ω) × FiniteMeasure ↥(P.carrier Ω) ×
        FiniteMeasure ↥(P.carrier Ω),
      IsCapacitaryDecomposition p P Ω hΩb μ d.1 d.2.1 d.2.2 :=
  by
    obtain ⟨E₀, _, _, _, hdec, huniq⟩ :=
      Paper.cap_dec.construction P Ω hΩb hΩc hΩL p hp hpn μ
    let μc : SignedMeasure ↥(P.carrier Ω) := μ.restrict E₀
    refine ⟨(μ.restrict E₀ᶜ, ⟨μc.toJordanDecomposition.posPart, inferInstance⟩,
      ⟨μc.toJordanDecomposition.negPart, inferInstance⟩), hdec, ?_⟩
    rintro ⟨νd, νp, νm⟩ hν
    unfold IsCapacitaryDecomposition at hν
    obtain ⟨hν, hdiff, hsing, ⟨Epos, hEpos, hpolpos, hnullpos⟩,
      ⟨Eneg, hEneg, hpolneg, hnullneg⟩⟩ := hν
    let E := Epos ∪ Eneg
    have hE : MeasurableSet E := hEpos.union hEneg
    have hpol : IsPolar p (Subtype.val '' E) := by
      change IsPolar p (Subtype.val '' (Epos ∪ Eneg))
      rw [image_union]
      exact isPolar_union (lt_trans (by norm_num : (1 : ℝ) < 2) hp) hpolpos hpolneg
    let j : JordanDecomposition ↥(P.carrier Ω) := ⟨νp, νm, hsing⟩
    have hsplit : μ = νd + j.toSignedMeasure := hν.trans (add_sub_assoc _ _ _)
    have hrestrict : μ.restrict E = j.toSignedMeasure :=
      restrict_eq_sub_toSignedMeasure hE hsplit (hdiff E hE hpol)
        (measure_mono_null (compl_subset_compl.mpr subset_union_left) hnullpos)
        (measure_mono_null (compl_subset_compl.mpr subset_union_right) hnullneg)
    obtain ⟨hd, hc⟩ := huniq νd j.toSignedMeasure hsplit hdiff ⟨E, hE, hpol, hrestrict.symm⟩
    have hj : j = μc.toJordanDecomposition :=
      (SignedMeasure.toJordanDecomposition_eq hc.symm).symm
    exact Prod.ext hd (Prod.ext
      (FiniteMeasure.toMeasure_injective (congrArg JordanDecomposition.posPart hj))
      (FiniteMeasure.toMeasure_injective (congrArg JordanDecomposition.negPart hj)))

end PLaplace.Provider

end
