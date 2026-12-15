/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone

/-!
# Soft minima in an intrinsic strip

The two objectives and the meeting event implement the physical costs of
`intrinsic.tex`, lines 295–319. The limit estimate abstracts the integrated
gain bound in lines 321–325.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- The soft minimum over the bounded entrance domain and all terminal heights. -/
@[expose] noncomputable def intSoftMinimum (μ : PtNorm 1) (t b q w M ε : ℝ)
    (_hq : 0 < q) (hw : 0 < w) (N A : ℕ) (I Y : Set ℝ)
    (_hI : I.Nonempty) (_hY : Y.Nonempty)
    (ω : Config 1) : EReal :=
  ⨅ (i : ℤ) (_ : |i| ≤ (A : ℤ)) (j : ℤ),
    let x := intSpace t w hw 0 i
    let y := intSpace t w hw N j
    let z := vtx N (j - i)
    ((q⁻¹ : ℝ) : EReal) *
      ((stripTime 0 N ω (vtx 0 i) (vtx N j) : EReal) +
        ((-scLinear μ t b z + q * M * (Metric.infDist x I + Metric.infDist y Y) + ε * i : ℝ) :
          EReal))

/-- The real normalized cost of an individual walk with the prescribed endpoint offers. -/
@[expose] noncomputable def intSoftPathCost (μ : PtNorm 1) (t b q w M ε : ℝ)
    (_hq : 0 < q) (hw : 0 < w) (N : ℕ) (I Y : Set ℝ)
    (_hI : I.Nonempty) (_hY : Y.Nonempty) (ω : Config 1) {i j : ℤ}
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) : ℝ :=
  ((walkCost ω p : ℝ) - scLinear μ t b (vtx N (j - i)) +
    q * M * (Metric.infDist (intSpace t w hw 0 i) I +
      Metric.infDist (intSpace t w hw N j) Y) + ε * i) / q

/-- Two soft minima in the specified window are attained by intersecting paths
starting near their respective source sets. -/
@[expose] noncomputable def intSoftMeet (μ : PtNorm 1) (t b q w M ε δ gap : ℝ)
    (hq : 0 < q) (hw : 0 < w) (N A : ℕ) (I J Y : Set ℝ)
    (hI : I.Nonempty) (hJ : J.Nonempty) (hY : Y.Nonempty) : Set (Config 1) :=
  {ω | let f := intSoftMinimum μ t b q w M ε hq hw N A I Y hI hY ω
       let g := intSoftMinimum μ t b q w M (-ε) hq hw N A J Y hJ hY ω
       f ∈ Icc ((-δ : ℝ) : EReal) (δ : EReal) ∧
       g ∈ Icc ((-δ : ℝ) : EReal) (δ : EReal) ∧
       ∃ i j i' j' : ℤ, |i| ≤ (A : ℤ) ∧ |i'| ≤ (A : ℤ) ∧
         Metric.infDist (intSpace t w hw 0 i) I < gap / 8 ∧
         Metric.infDist (intSpace t w hw 0 i') J < gap / 8 ∧
         ∃ (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j))
           (p' : (latticeGraph 1).Walk (vtx 0 i') (vtx N j')),
           p.IsPath ∧ p'.IsPath ∧ IsStripWalk 0 N p ∧ IsStripWalk 0 N p' ∧
           (intSoftPathCost μ t b q w M ε hq hw N I Y hI hY ω p : EReal) = f ∧
           (intSoftPathCost μ t b q w M (-ε) hq hw N J Y hJ hY ω p' : EReal) = g ∧
           ∃ z, z ∈ p.support ∧ z ∈ p'.support}

/-- The soft minimum is a measurable extended-real random variable. -/
theorem measurable_intSoftMinimum (μ : PtNorm 1) (t b q w M ε : ℝ)
    (hq : 0 < q) (hw : 0 < w) (N A : ℕ) (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) :
    Measurable (intSoftMinimum μ t b q w M ε hq hw N A I Y hI hY) := by
  unfold intSoftMinimum
  refine Measurable.iInf fun i => Measurable.iInf fun _ => Measurable.iInf fun j => ?_
  exact measurable_const.mul
    ((measurable_stripTime 0 N (vtx 0 i) (vtx N j)).coe_ereal_ennreal.add_const _)

/-- The normalized cost of a fixed walk is measurable in the weights. -/
theorem measurable_intSoftPathCost (μ : PtNorm 1) (t b q w M ε : ℝ)
    (hq : 0 < q) (hw : 0 < w) (N : ℕ) (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) {i j : ℤ}
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) :
    Measurable fun ω => intSoftPathCost μ t b q w M ε hq hw N I Y hI hY ω p := by
  unfold intSoftPathCost
  exact
    ((((measurable_walkCost p).coe_nnreal_real.sub_const _).add_const _).add_const _).div_const _

private theorem intSoft_measurableSet_exists {ι : Sort*} [Countable ι]
    {f : ι → Config 1 → Prop} (h : ∀ i, MeasurableSet {ω | f i ω}) :
    MeasurableSet {ω | ∃ i, f i ω} := by
  rw [show {ω | ∃ i, f i ω} = ⋃ i, {ω | f i ω} by ext ω; simp]
  exact MeasurableSet.iUnion h

private theorem intSoft_measurableSet_and {p : Prop} {f : Config 1 → Prop}
    (h : MeasurableSet {ω | f ω}) : MeasurableSet {ω | p ∧ f ω} :=
  (MeasurableSet.const p).inter h

/-- The meeting event is measurable by a countable union over pairs of walks. -/
theorem measurableSet_intSoftMeet (μ : PtNorm 1) (t b q w M ε δ gap : ℝ)
    (hq : 0 < q) (hw : 0 < w) (N A : ℕ) (I J Y : Set ℝ)
    (hI : I.Nonempty) (hJ : J.Nonempty) (hY : Y.Nonempty) :
    MeasurableSet (intSoftMeet μ t b q w M ε δ gap hq hw N A I J Y hI hJ hY) := by
  have hf := measurable_intSoftMinimum μ t b q w M ε hq hw N A I Y hI hY
  have hg := measurable_intSoftMinimum μ t b q w M (-ε) hq hw N A J Y hJ hY
  simp only [intSoftMeet, Set.ofPred_and]
  refine (hf measurableSet_Icc).inter ((hg measurableSet_Icc).inter ?_)
  refine intSoft_measurableSet_exists fun i => intSoft_measurableSet_exists fun j =>
    intSoft_measurableSet_exists fun i' => intSoft_measurableSet_exists fun j' => ?_
  refine intSoft_measurableSet_and (intSoft_measurableSet_and
    (intSoft_measurableSet_and (intSoft_measurableSet_and ?_)))
  refine intSoft_measurableSet_exists fun p => intSoft_measurableSet_exists fun p' => ?_
  refine intSoft_measurableSet_and (intSoft_measurableSet_and
    (intSoft_measurableSet_and (intSoft_measurableSet_and ?_)))
  have hp := measurable_intSoftPathCost μ t b q w M ε hq hw N I Y hI hY p
  have hp' := measurable_intSoftPathCost μ t b q w M (-ε) hq hw N J Y hJ hY p'
  exact (measurableSet_eq_fun hp.coe_real_ereal hf).inter
    ((measurableSet_eq_fun hp'.coe_real_ereal hg).inter (MeasurableSet.const _))

private theorem intSoft_normalize_iInf {ι : Sort*} (u : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q)
    (c : ℝ) :
    ((q⁻¹ : ℝ) : EReal) * ((↑(⨅ i, u i) : EReal) + (c : EReal)) =
      ⨅ i, ((q⁻¹ : ℝ) : EReal) * ((u i : EReal) + (c : EReal)) := by
  let f : ℝ≥0∞ → EReal := fun x => ((q⁻¹ : ℝ) : EReal) * ((x : EReal) + (c : EReal))
  change f (⨅ i, u i) = ⨅ i, f (u i)
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hadd : ContinuousAt (fun y : ℝ≥0∞ => (y : EReal) + (c : EReal)) x :=
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inr (EReal.coe_ne_top c))).comp
        (continuous_coe_ennreal_ereal.continuousAt.prodMk continuousAt_const)
    exact EReal.Tendsto.const_mul hadd (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hm : Monotone f := fun _ _ h =>
    mul_le_mul_of_nonneg_left (add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) _)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hq.le))
  have ht : f ⊤ = ⊤ := by
    simp only [f, EReal.coe_ennreal_top, EReal.top_add_coe, EReal.coe_mul_top_of_pos (inv_pos.mpr
    hq)]
  exact hm.map_iInf_of_continuousAt hc.continuousAt ht

/-- Taking the infimum of normalized walk costs gives the same extended minimum.
An empty walk family contributes the top value. -/
theorem intSoftMinimum_eq_iInf_intSoftPathCost (μ : PtNorm 1) (t b q w M ε : ℝ)
    (hq : 0 < q) (hw : 0 < w) (N A : ℕ) (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) (ω : Config 1) :
    intSoftMinimum μ t b q w M ε hq hw N A I Y hI hY ω =
      ⨅ (i : ℤ) (_ : |i| ≤ (A : ℤ)) (j : ℤ)
        (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) (_ : IsStripWalk 0 N p),
        (intSoftPathCost μ t b q w M ε hq hw N I Y hI hY ω p : EReal) := by
  unfold intSoftMinimum
  refine iInf_congr fun i => iInf_congr fun _ => iInf_congr fun j => ?_
  dsimp only
  unfold stripTime
  rw [intSoft_normalize_iInf _ hq]
  refine iInf_congr fun p => ?_
  rw [intSoft_normalize_iInf _ hq]
  refine iInf_congr fun _ => ?_
  rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  unfold intSoftPathCost
  rw [div_eq_inv_mul]
  congr 1
  ring

/-- In the meeting window the normalized minimum equals the coercion of its real value,
and the real value lies in the same window. -/
theorem intSoftMinimum_toReal_of_mem_Icc (μ : PtNorm 1) (t b q w M ε δ : ℝ)
    (hq : 0 < q) (hw : 0 < w) (N A : ℕ) (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) (ω : Config 1)
    (h : intSoftMinimum μ t b q w M ε hq hw N A I Y hI hY ω ∈
      Icc ((-δ : ℝ) : EReal) (δ : EReal)) :
    let f := intSoftMinimum μ t b q w M ε hq hw N A I Y hI hY ω
    (f.toReal : EReal) = f ∧ f.toReal ∈ Icc (-δ) δ := by
  dsimp only
  have hlo := (EReal.bot_lt_coe (-δ)).trans_le h.1
  have hhi := h.2.trans_lt (EReal.coe_lt_top δ)
  have hcoe := EReal.coe_toReal hhi.ne hlo.ne'
  exact ⟨hcoe, EReal.coe_le_coe_iff.mp (hcoe ▸ h.1), EReal.coe_le_coe_iff.mp (hcoe ▸ h.2)⟩

/-- In physical units the start carries the signed perturbation and the terminal offer
depends on the common target set. -/
theorem intSoftPathCost_mul_eq_offers (μ : PtNorm 1) (t b q w M ε : ℝ)
    (hq : 0 < q) (hw : 0 < w) (N : ℕ) (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) (ω : Config 1) {i j : ℤ}
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) :
    intSoftPathCost μ t b q w M ε hq hw N I Y hI hY ω p * q =
      (walkCost ω p : ℝ) +
        (b * i + q * M * Metric.infDist (intSpace t w hw 0 i) I + ε * i) +
        (-(N : ℝ) * slopeCost μ t - b * ((j : ℝ) - t * N) +
          q * M * Metric.infDist (intSpace t w hw N j) Y) := by
  rw [intSoftPathCost, div_mul_cancel₀ _ hq.ne']
  simp only [scLinear, vtx, Int.cast_sub, Int.cast_natCast]
  ring

/-- The integrated comparison bound forces the successive small-tolerance limit. -/
theorem int_nomeet_of_lag_gain
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (E : ℝ → ℕ → Set (Config 1))
    (hgain : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∃ e : ℕ → ℝ,
      Tendsto e atTop (𝓝 0) ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        b * (Filter.limsup (fun n => P (E δ n)) atTop).toReal ≤ ε * b + e m + C * δ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Filter.limsup (fun n => P (E δ n)) atTop ≤ ENNReal.ofReal ε := by
  have hprob (δ : ℝ) : Filter.limsup (fun n => P (E δ n)) atTop ≤ 1 :=
    limsup_le_of_le isCobounded_le_of_bot (Eventually.of_forall fun _ => prob_le_one)
  intro ε hε
  by_cases hlarge : 1 ≤ ε
  · exact ⟨1, zero_lt_one, fun δ _ _ =>
      (hprob δ).trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlarge)⟩
  obtain ⟨b, hb, e, he, m₀, hgain⟩ := hgain (ε / 2) (half_pos hε)
  have hbudget : 0 < ε * b / 4 := div_pos (mul_pos hε hb) (by norm_num)
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 he).2 _ hbudget)
  obtain ⟨C, hC, hbound⟩ := hgain (max k m₀) (le_max_right _ _)
  refine ⟨min 1 (ε * b / 4 / C), lt_min zero_lt_one (div_pos hbudget hC), ?_⟩
  intro δ hδ hδ₀
  have htol : C * δ ≤ ε * b / 4 :=
    by simpa only [mul_comm δ C] using
      (le_div_iff₀ hC).mp (hδ₀.trans (min_le_right _ _))
  have herror := hk (max k m₀) (le_max_left _ _)
  have hest := hbound δ hδ (hδ₀.trans (min_le_left _ _))
  have hreal : (Filter.limsup (fun n => P (E δ n)) atTop).toReal ≤ ε := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [htol, herror, hest]
  have hfinite := (hprob δ).trans_lt ENNReal.one_lt_top
  rw [← ENNReal.ofReal_toReal hfinite.ne]
  exact ENNReal.ofReal_le_ofReal hreal

end FPPLattice
