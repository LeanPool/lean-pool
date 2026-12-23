/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
import LeanPool.SolaUnique.Library.Classical.Vitali.Strong

/-! # Compact: Strong Values -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem compact_len_const_fin_one (a : ℝ) : len (fun _ : Fin 1 => a) = |a| := by
  rw [len, dot, Fin.sum_univ_one, ← pow_two, Real.sqrt_sq_eq_abs]

/-- `lem:compact#strong-values`: the values on the extracted subsequence
converge strongly at every subcritical exponent. -/
theorem lem_compact.strong_values {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (U : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ)
    (hW : ∀ r : ℝ, 1 ≤ r → r < sStar n p hp hpn →
      (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) +
        eLpNorm (⇑(U j).grad) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤)
    (hL1 : Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hAE : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (U j).value x) atTop (𝓝 (u x))) :
    ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      MemLp u (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
  intro s hs hss
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hfin : μ Set.univ < ⊤ := by simpa only [μ, Measure.restrict_apply_univ] using
      hΩb.measure_lt_top
  let : IsFiniteMeasure μ := ⟨hfin⟩
  obtain ⟨r, hsr, hrs⟩ := exists_between hss
  have hr : 1 < r := hs.trans_lt hsr
  let e (a : ℝ) : Fin 1 → ℝ := fun _ => a
  have he : Continuous e := continuous_pi fun _ => continuous_id
  let V := fun j x => e ((U j).value x)
  let v := fun x => e (u x)
  have hm (j : ℕ) : AEStronglyMeasurable (V j) μ :=
    he.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have ha : ∀ᵐ x ∂μ, Tendsto (fun j => V j x) atTop (𝓝 (v x)) :=
    hAE.mono fun _ hx => (he.tendsto _).comp hx
  let C := ⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal r) μ +
    eLpNorm (⇑(U j).grad) (ENNReal.ofReal r) μ
  have hC : C < ⊤ := hW r hr.le hrs
  have hb (j : ℕ) : eLpNorm (fun x => len (V j x)) (ENNReal.ofReal r) μ ≤
      (C.toNNReal : ENNReal) := by
    rw [ENNReal.coe_toNNReal hC.ne]
    simp only [V, e, compact_len_const_fin_one, ← Real.norm_eq_abs]
    rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
    exact le_trans le_self_add (le_iSup (fun i => eLpNorm (⇑(U i).value) (ENNReal.ofReal r) μ +
      eLpNorm (⇑(U i).grad) (ENNReal.ofReal r) μ) j)
  obtain ⟨-, hv, hlim⟩ := vec_vitali_below_exponent Ω.isOpen.measurableSet.nullMeasurableSet
    hfin V v hm (tendstoInMeasure_of_tendsto_ae hm ha) r hr C.toNNReal hb s hs hsr
  have humeas : AEStronglyMeasurable u μ :=
    (continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable hv.1
  have hu : MemLp u (ENNReal.ofReal s) μ := by
    rw [memLp_iff]
    rw [← eLpNorm_norm _ humeas]
    simpa only [v, e, compact_len_const_fin_one, ← Real.norm_eq_abs] using hv.2.eLpNorm_lt_top
  refine ⟨hu, ?_⟩
  rcases hs.eq_or_lt with rfl | _
  · simpa only [ENNReal.ofReal_one] using hL1
  · refine hlim.congr fun j => ?_
    have hmeas : AEStronglyMeasurable (fun x => (U j).value x - u x) μ :=
      (Lp.aestronglyMeasurable _).sub humeas
    change eLpNorm (fun x => len (fun _ : Fin 1 => (U j).value x - u x)) _ _ = _
    simp only [compact_len_const_fin_one, ← Real.norm_eq_abs]
    exact eLpNorm_norm _ hmeas

end PLaplace.Paper

end
