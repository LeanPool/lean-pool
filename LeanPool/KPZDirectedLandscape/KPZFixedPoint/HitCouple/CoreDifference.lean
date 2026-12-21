/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitCouple.L2Control
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitCouple.Partition
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitCouple.Transport

/-! Compact hit coupling with exact real marginals and a vanishing difference cost. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem hitCouple_finset_marginal {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y] (κ : ι → Measure Y) (μ : Measure X)
    {g : Y → Unit ⊕ X} (hg : Measurable g)
    {S : ι → Set X} (hS : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hm : ∀ i, ((κ i).map g).restrict (range Sum.inr) = (μ.restrict (S i)).map Sum.inr) :
    (((∑ i, κ i) : Measure Y).map g).restrict (range Sum.inr) =
      (μ.restrict (⋃ i, S i)).map Sum.inr := by
  rw [← Measure.sum_fintype, Measure.map_sum hg.aemeasurable,
    Measure.restrict_sum _ measurableSet_range_inr]
  simp_rw [hm]
  rw [← Measure.map_sum measurable_inr.aemeasurable, Measure.restrict_iUnion hdisj hS]

theorem packedHit_core_coupling {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (R η : ℝ) (hR : 0 < R) (hη : 0 < η)
    (hnull : continuumHitMeasure h (frontier (hitCore R)) = 0) :
    let μ := fredholmMeasure b
    ∀ᶠ ε in positiveAtZero, ∃ ν : Measure ((Unit ⊕ HitPoint) × (Unit ⊕ HitPoint)),
      IsFiniteMeasure ν ∧
      ((ν.map Prod.fst).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
        ((packedHitMeasure h ε).restrict (hitCore R)).map Sum.inr ∧
      ((ν.map Prod.snd).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
        ((continuumHitMeasure h).restrict (hitCore R)).map Sum.inr ∧
      let A := fun p : (Unit ⊕ HitPoint) =>
        Sum.elim (fun _ => 0) (packedHittingFactor h ε r ξ b) p
      let B := fun p : (Unit ⊕ HitPoint) =>
        Sum.elim (fun _ => 0) (fun q => packedFreeFactor h ε r ξ b q.1) p
      let a := fun p : (Unit ⊕ HitPoint) =>
        Sum.elim (fun _ => 0) (continuumHittingFactor h r ξ) p
      let c := fun p : (Unit ⊕ HitPoint) =>
        Sum.elim (fun _ => 0) (fun q => continuumFreeFactor h r ξ q.1) p
      let mass := fun p : (Unit ⊕ HitPoint) × (Unit ⊕ HitPoint) =>
        factorL2 μ (A p.1 - a p.2) * factorL2 μ (B p.1) +
          factorL2 μ (a p.2) * factorL2 μ (B p.1 - c p.2)
      Integrable mass ν ∧ (∫ p, mass p ∂ν) ≤ η := by
  classical
  let μ := continuumHitMeasure h
  let B := 1 + μ.real (hitCore R)
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg
  let e := η / (2 * B)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨M, hM, hcost⟩ := hitCouple_cost_control h r ξ b R hR.le
  obtain ⟨d, hd, hcost⟩ := hcost e he
  obtain ⟨ι, hι, S, hS, hdisj, hcover, hcompact, hboundary, hdiam⟩ := hitCouple_partition h R d hd
    hnull
  let : Fintype ι := hι
  have hsub (i : ι) : S i ⊆ hitCore R := hcover ▸ subset_iUnion S i
  have hfin (ν : Measure HitPoint) [IsLocallyFiniteMeasure ν] (i : ι) : ν (S i) ≠ ∞ :=
    ne_top_of_le_ne_top (hcompact i).measure_ne_top (measure_mono subset_closure)
  have hsum : (∑ i, μ.real (S i)) = μ.real (hitCore R) := by
    rw [← hcover, measureReal_iUnion_fintype hdisj hS (hfin μ)]
  have hdisc : Tendsto (fun ε =>
      ∑ i, |(packedHitMeasure h ε).real (S i) - μ.real (S i)|) positiveAtZero (𝓝 0) := by
    have hc (i : ι) : Tendsto (fun ε => |(packedHitMeasure h ε).real (S i) - μ.real (S i)|)
        positiveAtZero (𝓝 0) := by
      have ht : Tendsto (fun ε => (packedHitMeasure h ε).real (S i)) positiveAtZero
          (𝓝 (μ.real (S i))) := hitCouple_tendsto_cell_real h (hcompact i) (hboundary i)
      simpa only [sub_self, abs_zero] using (ht.sub (tendsto_const_nhds (x := μ.real (S i)))).abs
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => hc i)
  filter_upwards [hcost, hdisc.eventually_lt_const (show 0 < η / (2 * M) by positivity)]
    with ε hε hsmall
  let P := packedHitMeasure h ε
  let f := hitCouple_cost h ε r ξ b
  let U (i : ι) := S i ∩ {p : HitPoint | 0 ≤ p.2.1}
  have hU (i : ι) : MeasurableSet (U i) :=
    (hS i).inter (measurableSet_le measurable_const (measurable_fst.comp measurable_snd))
  have hP (i : ι) : ∀ᵐ p ∂P.restrict (S i), p ∈ U i :=
    (ae_restrict_mem (hS i)).and (ae_restrict_of_ae (hitCouple_packed_time h ε))
  have hcell (i : ι) : ∃ ν : Measure ((Unit ⊕ HitPoint) × (Unit ⊕ HitPoint)),
      IsFiniteMeasure ν ∧
      ((ν.map Prod.fst).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
        (P.restrict (S i)).map Sum.inr ∧
      ((ν.map Prod.snd).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
        (μ.restrict (S i)).map Sum.inr ∧
      Integrable f ν ∧ (∫ p, f p ∂ν) ≤
        e * min (P.real (S i)) (μ.real (S i)) + M * |P.real (S i) - μ.real (S i)| := by
    let : IsFiniteMeasure (P.restrict (S i)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (hfin P i)⟩
    let : IsFiniteMeasure (μ.restrict (S i)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (hfin μ i)⟩
    have hm (x : HitPoint) (hx : x ∈ U i) (y : HitPoint) (hy : y ∈ S i) :
        f (Sum.inr x, Sum.inr y) ≤ e :=
      hε.1 x (hsub i hx.1) hx.2 y (hsub i hy) (hdiam i x y hx.1 hy)
    simpa only [measureReal_def, Measure.restrict_apply_univ] using
      hitCouple_transport_cell (P.restrict (S i)) (μ.restrict (S i))
        (hU i) (hS i) (hP i) (ae_restrict_mem (hS i))
        f (hitCouple_cost_measurable h ε r ξ b) (hitCouple_cost_nonneg h ε r ξ b) e M hm
        (fun x hx => hε.2.1 x (hsub i hx.1) hx.2)
        (fun y hy => hε.2.2 y (hsub i hy))
  choose ν hν hleft hright hint hbound using hcell
  let (i : ι) : IsFiniteMeasure (ν i) := hν i
  have hνfin : IsFiniteMeasure (∑ i, ν i) := by infer_instance
  refine ⟨∑ i, ν i, hνfin, ?_, ?_, integrable_finsetSum_measure.2 (fun i _ => hint i), ?_⟩
  · rw [← hcover]
    exact hitCouple_finset_marginal ν P measurable_fst hS hdisj hleft
  · rw [← hcover]
    exact hitCouple_finset_marginal ν μ measurable_snd hS hdisj hright
  change (∫ p, f p ∂(∑ i, ν i)) ≤ η
  rw [integral_finsetSum_measure (fun i _ => hint i)]
  calc
    _ ≤ ∑ i, (e * μ.real (S i) + M * |P.real (S i) - μ.real (S i)|) := by
      exact Finset.sum_le_sum fun i _ => (hbound i).trans
        (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le) le_rfl)
    _ = e * μ.real (hitCore R) + M * ∑ i, |P.real (S i) - μ.real (S i)| := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    _ ≤ η / 2 + η / 2 := by
      have hb₁ : μ.real (hitCore R) ≤ B := le_add_of_nonneg_left zero_le_one
      have h₁ : e * μ.real (hitCore R) ≤ η / 2 := by
        apply (mul_le_mul_of_nonneg_left hb₁ he.le).trans_eq
        dsimp [e]
        field_simp
      have h₂ : M * (∑ i, |P.real (S i) - μ.real (S i)|) ≤ η / 2 := by
        apply (mul_le_mul_of_nonneg_left hsmall.le hM.le).trans_eq
        field_simp
      exact add_le_add h₁ h₂
    _ = η := by ring

end KPZDirectedLandscape.KPZFixedPoint
