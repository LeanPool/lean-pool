/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague

/-! # prop:lift#weighted-level-compactness

The weights enter only through domination. The proof of the mass limit uses tightness
of the original levels and the compact-set upper bound for the extracted vague limit.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Paper.prop_lift

variable {X : Type} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private theorem dominated_limit {b w : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hb : Tendsto b atTop (𝓝 μ)) (hw : ∀ j, (w j : Measure X) ≤ (b j : Measure X))
    {P : Measure X} [P.Regular]
    (hv : ∀ f : C_c(X, ℝ), Tendsto (fun j => ∫ x, f x ∂(w j : Measure X)) atTop
      (𝓝 (∫ x, f x ∂P))) : P ≤ (μ : Measure X) := by
  refine Measure.le_iff.mpr fun A _ => ?_
  rw [A.measure_eq_iInf_isOpen (μ : Measure X)]
  refine le_iInf₂ fun U hAU => le_iInf fun hU => (measure_mono hAU).trans ?_
  rw [hU.measure_eq_iSup_isCompact P]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  obtain ⟨f, hf, hs, h01⟩ := Radon.R5_exists_cutoff hK hU hKU
  refine (Radon.R5_measure_le_integral P f hf fun x => (h01 x).1).trans
    ((ENNReal.ofReal_le_ofReal ?_).trans
      (Radon.R5_integral_le_measure _ f hU.measurableSet hs h01))
  refine le_of_tendsto_of_tendsto (hv f)
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hb f.toBoundedContinuousFunction) ?_
  exact Eventually.of_forall fun j => integral_mono_measure (hw j)
    (Eventually.of_forall fun x => (h01 x).1) (f.toBoundedContinuousFunction.integrable _)

private theorem tight_mass {w : ℕ → FiniteMeasure X} {P : FiniteMeasure X}
    (hv : ∀ f : C_c(X, ℝ), Tendsto (fun j => ∫ x, f x ∂(w j : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(P : Measure X))))
    (ht : ∀ ε : NNReal, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ j, (w j : Measure X) Kᶜ ≤ (ε : ENNReal)) :
    Tendsto (fun j => (w j).mass) atTop (𝓝 P.mass) := by
  rw [← ENNReal.tendsto_coe]
  simp only [FiniteMeasure.ennreal_mass]
  refine tendsto_order.mpr ⟨fun a ha => eventually_lt_of_lt_liminf
    (ha.trans_le (Radon.open_le_liminf_of_vague hv isOpen_univ)), ?_⟩
  intro b hb
  obtain ⟨r, hr, hrb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨s, hs, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hsr' := ENNReal.coe_lt_coe.mp hsr
  obtain ⟨K, hK, htail⟩ := ht (r - s) (tsub_pos_of_lt hsr')
  have hlim := Radon.compact_limsup_of_vague hv hK
  filter_upwards [eventually_lt_of_limsup_lt
    (hlim.trans_lt ((measure_mono (Set.subset_univ K)).trans_lt hs))] with j hj
  calc (w j : Measure X) Set.univ
      = (w j : Measure X) K + (w j : Measure X) Kᶜ :=
        (measure_add_measure_compl hK.measurableSet).symm
    _ ≤ (s : ENNReal) + ((r - s : NNReal) : ENNReal) := add_le_add hj.le (htail j)
    _ = r := by rw [← ENNReal.coe_add, add_tsub_cancel_of_le hsr'.le]
    _ < b := hrb

private theorem extract_one (b w : ℕ → FiniteMeasure X) (μ : FiniteMeasure X)
    (hb : Tendsto b atTop (𝓝 μ)) (hw : ∀ j, (w j : Measure X) ≤ (b j : Measure X)) :
    ∃ (k : ℕ → ℕ) (P : FiniteMeasure X), StrictMono k ∧
      (P : Measure X) ≤ (μ : Measure X) ∧ Tendsto (w ∘ k) atTop (𝓝 P) := by
  have hv : ∀ f : C_c(X, ℝ), Tendsto (fun j => ∫ x, f x ∂(b j : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure X))) :=
    fun f => FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hb f.toBoundedContinuousFunction
  obtain ⟨k, hk, P, hP, hlim⟩ := Radon.K2_exists_subseq_pos (fun j => (w j : Measure X))
    (fun K hK => (Radon.compact_bound_of_vague hv hK).imp fun M hM j =>
      (hw j K).trans (hM j))
  have hle := dominated_limit (b := b ∘ k) (w := w ∘ k) (P := P)
    (hb.comp hk.tendsto_atTop) (fun j => hw (k j)) hlim
  let Q : FiniteMeasure X := ⟨P, isFiniteMeasure_of_le _ hle⟩
  refine ⟨k, Q, hk, hle, Radon.narrow_of_vague_mass hlim (tight_mass (P := Q)
    (w := w ∘ k) hlim ?_)⟩
  intro ε hε
  obtain ⟨K, hK, htail⟩ := Radon.tight_of_vague_mass hv hb.mass ε hε
  exact ⟨K, hK, fun j => (hw (k j) _).trans (htail (k j))⟩

/-- prop:lift#weighted-level-compactness. Every subsequence of the
two weighted level families admits a common further subsequence converging narrowly,
including convergence of both masses. Here each weight acts through the domination
proved in the cutoff construction. The index zero can denote the first positive height. -/
theorem weighted_level_compactness (bp bm wp wm : ℕ → FiniteMeasure X)
    (μp μm : FiniteMeasure X) (hp : Tendsto bp atTop (𝓝 μp)) (hm : Tendsto bm atTop (𝓝 μm))
    (hpw : ∀ j, (wp j : Measure X) ≤ (bp j : Measure X))
    (hmw : ∀ j, (wm j : Measure X) ≤ (bm j : Measure X))
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ (k : ℕ → ℕ) (P M : FiniteMeasure X), StrictMono k ∧
      Tendsto (wp ∘ s ∘ k) atTop (𝓝 P) ∧ Tendsto (wm ∘ s ∘ k) atTop (𝓝 M) ∧
      Tendsto (fun j => (wp (s (k j))).mass) atTop (𝓝 P.mass) ∧
      Tendsto (fun j => (wm (s (k j))).mass) atTop (𝓝 M.mass) ∧
      (P : Measure X) ≤ (μp : Measure X) ∧ (M : Measure X) ≤ (μm : Measure X) := by
  obtain ⟨i, P, hi, hP, hp'⟩ := extract_one (bp ∘ s) (wp ∘ s) μp
    (hp.comp hs.tendsto_atTop) (fun j => hpw (s j))
  obtain ⟨j, M, hj, hM, hm'⟩ := extract_one (bm ∘ s ∘ i) (wm ∘ s ∘ i) μm
    (hm.comp (hs.comp hi).tendsto_atTop) (fun j => hmw (s (i j)))
  have ht := hp'.comp hj.tendsto_atTop
  exact ⟨i ∘ j, P, M, hi.comp hj, ht, hm', ht.mass, hm'.mass, hP, hM⟩

end PLaplace.Paper.prop_lift

end
