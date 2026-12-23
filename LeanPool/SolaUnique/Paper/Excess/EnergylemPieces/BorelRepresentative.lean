/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import Mathlib.MeasureTheory.Measure.AEMeasurable

import LeanPool.SolaUnique.Paper.Appendix.A1
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Borel versions of quasi continuous functions (`energylem-pieces#borel-representative`)

In the paper: "`ṽ` is determined up to a polar set by Lemma `lem:qc` (q1) and `ϖ`
does not charge polar sets […]; here and below we use Borel representatives, defined outside
polar Borel sets."

The sentence is used for the quasi continuous representatives of Lemma `lem:qc` (in `W^{1,p}(ℝⁿ)`,
on `closure Ω`, on `𝓜`, in open sets `Q`), all of which are quasi continuous on a Borel set `S`
(`ℝⁿ`, `Ω`, `closure Ω`, `Q`). What it asserts, and what is used, is stated for every real
function `f` quasi continuous on a Borel set `S` (frozen `IsQuasiContinuousOn`):

* there are a polar Borel set `E` and a Borel function `g` with `f = g` on `S ∖ E`;
* consequently, for every measure `ϖ` on `ℝⁿ` which does not charge polar Borel sets,
  `f = g` holds `ϖ`-a.e. on `S`; so integrals of `f` against `ϖ` and the level sets of `f` up to
  `ϖ`-null sets are those of the Borel function `g`.

Borelness of `S` is needed: the sets `S ∖ G_ε` must be Borel. Every set to which the manuscript
applies the sentence is open or closed.
-/

public section

open Filter MeasureTheory Set Topology

namespace PLaplace.Paper

/-- `energylem-pieces#borel-representative`: a quasi continuous function
on a Borel set agrees with a Borel function outside a polar Borel set. -/
theorem energylem_pieces.borel_representative {n : ℕ} (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S)
    (f : (Fin n → ℝ) → ℝ) (hf : IsQuasiContinuousOn p S f) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ IsPolar p E ∧
      ∃ g : (Fin n → ℝ) → ℝ, Measurable g ∧
        (∀ x ∈ S, x ∉ E → f x = g x) ∧
        ∀ ϖ : Measure (Fin n → ℝ),
          (∀ F : Set (Fin n → ℝ), MeasurableSet F → IsPolar p F → ϖ F = 0) →
          f =ᵐ[ϖ.restrict S] g := by
  classical
  have hmono : Monotone (capacity (n := n) p) := (A1.{0} hp hpn).1.1
  have hsmall (k : ℕ) := hf (1 / ((k : ℝ) + 1)) (by positivity)
  choose G hG hcap hcont using hsmall
  let E := ⋂ k, G k
  have hEm : MeasurableSet E := MeasurableSet.iInter fun k => (hG k).measurableSet
  have hEp : IsPolar p E := by
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_antisymm (ge_of_tendsto' hlim fun k =>
      (hmono (iInter_subset G k)).trans (hcap k).le) bot_le
  let D k := S \ G k
  have hDm (k : ℕ) : MeasurableSet (D k) := hS.diff (hG k).measurableSet
  let U := ⋃ k, D k
  have hUm : MeasurableSet U := MeasurableSet.iUnion hDm
  let g := U.indicator f
  have hEq (x : Fin n → ℝ) (hx : x ∈ S) (hxE : x ∉ E) : f x = g x := by
    have hxU : x ∈ U := by
      have : ∃ k, x ∉ G k := by simpa [E] using hxE
      obtain ⟨k, hk⟩ := this
      exact mem_iUnion.2 ⟨k, hx, hk⟩
    exact (indicator_of_mem hxU f).symm
  have hg : Measurable g := by
    intro T hT
    have hpieces (k : ℕ) : MeasurableSet ((D k) ∩ g ⁻¹' T) := by
      have hm : Measurable ((D k).domRestrict f) :=
        (continuousOn_iff_continuous_domRestrict.mp (hcont k)).measurable
      have heq : (D k).domRestrict g = (D k).domRestrict f :=
        funext fun x => indicator_of_mem (mem_iUnion.2 ⟨k, x.property⟩) f
      have h := (hDm k).subtype_image ((heq ▸ hm) hT)
      change MeasurableSet (Subtype.val '' (Subtype.val ⁻¹' (g ⁻¹' T) : Set (D k))) at h
      simpa only [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm] using h
    have hout : MeasurableSet (Uᶜ ∩ g ⁻¹' T) := by
      have heq : Uᶜ ∩ g ⁻¹' T = if 0 ∈ T then Uᶜ else ∅ := by
        ext x
        by_cases hx : x ∈ U <;> by_cases ht : 0 ∈ T <;>
          simp [g, hx, ht, indicator_of_notMem]
      rw [heq]
      split_ifs
      · exact hUm.compl
      · exact MeasurableSet.empty
    have hall : g ⁻¹' T = (⋃ k, D k ∩ g ⁻¹' T) ∪ (Uᶜ ∩ g ⁻¹' T) := by
      rw [← iUnion_inter, ← union_inter_distrib_right]
      simp [← show U = ⋃ k, D k from rfl]
    rw [hall]
    exact (MeasurableSet.iUnion hpieces).union hout
  refine ⟨E, hEm, hEp, g, hg, hEq, fun ϖ hϖ => ?_⟩
  have hnull : (ϖ.restrict S) E = 0 := by
    rw [Measure.restrict_apply hEm]
    exact measure_mono_null inter_subset_left (hϖ E hEm hEp)
  have hAE : ∀ᵐ x ∂ϖ.restrict S, x ∉ E := ae_iff.2 (by simpa using hnull)
  filter_upwards [ae_restrict_mem hS, hAE] with x hx hxE
  exact hEq x hx hxE

end PLaplace.Paper

end
