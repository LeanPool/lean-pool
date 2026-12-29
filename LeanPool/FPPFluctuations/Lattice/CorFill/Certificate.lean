/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
import LeanPool.FPPFluctuations.Lattice.CorChart.Tube
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorChart.Refill
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.MeasureTheory.Measure.Prod

/-! Fine corridor certificates and their determining edges
(corridors.tex, lines 317–339). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Edges available for refill inside both the strip and the local box. -/
def corFillEdges (k N : ℤ) (x : Vertex 1) (r : ℕ) : Set (Edge 1) :=
  corStripEdges k 0 N ∩ corInternalEdges (corBox k x r)

/-- Upper passage-time test for endpoints in the same local box and strip. -/
def corFineUpper (μ : PtNorm 1) (k N : ℤ) (x : Vertex 1) (r : ℕ) (u : ℝ)
    (ω : Config 1) : Prop :=
  ∀ y ∈ corBox k x r, ∀ z ∈ corBox k x r,
    corInStrip k 0 N y → corInStrip k 0 N z →
      ω ∈ corCheapPath (corFillEdges k N x r) y z (μ.val (point (z - y)) + u)

/-- Lower passage-time test in the enlarged box with the deleted edges omitted. -/
def corFineLower (μ : PtNorm 1) (k N : ℤ) (x : Vertex 1) (r s : ℕ) (h : ℝ)
    (A : Set (Edge 1)) (ω : Config 1) : Prop :=
  corLowerTest μ ω (corFillEdges k N x s \ A) (corFillEdges k N x s \ A) k x r s h

/-- A good local box satisfies both cost tests and retains the lower test under likely refill.
-/
noncomputable def corGood (P : Measure (Config 1)) (μ : PtNorm 1) (k N : ℤ)
    (x : Vertex 1) (r s : ℕ) (h u : ℝ) (ω : Config 1) : Prop :=
  corFineUpper μ k N x r u ω ∧ corFineLower μ k N x r s h ∅ ω ∧
    (99 / 100 : ℝ≥0∞) ≤
      P {ξ | corFineLower μ k N x r s h ∅ (corRefill (corFillEdges k N x r) ω ξ)}

/-- A strip path with a prescribed displacement carrying a chain of bad local regions. -/
def corBadChain (P : Measure (Config 1)) (μ : PtNorm 1) (k N : ℤ)
    (p : Vertex 1) (R r s : ℕ) (h u : ℝ) (ω : Config 1) : Prop :=
  ∃ (x y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧
    R ≤ 2 * corRadius k (y - x) ∧
    ∀ z ∈ γ.support, corInStrip k 0 N z ∧ z ∈ corBox k p (2 * R) ∧
      ¬corGood P μ k N z r s h u ω

theorem corFillEdges_mono {k N : ℤ} {x : Vertex 1} {r s : ℕ} (hrs : r ≤ s) :
    corFillEdges k N x r ⊆ corFillEdges k N x s :=
  fun _ he => ⟨he.1, fun v hv => corCoarse_box_mono hrs (he.2 v hv)⟩

private theorem corFill_measurable_forall {ι : Type*} [Countable ι]
    {f : ι → Config 1 → Prop} (h : ∀ i, MeasurableSet {ω | f i ω}) :
    MeasurableSet {ω | ∀ i, f i ω} := by
  rw [show {ω | ∀ i, f i ω} = ⋂ i, {ω | f i ω} by ext ω; simp]
  exact MeasurableSet.iInter h

private theorem corFill_measurable_imp {a : Prop} {f : Config 1 → Prop}
    (h : MeasurableSet {ω | f ω}) : MeasurableSet {ω | a → f ω} := by
  by_cases ha : a
  · simpa only [ha, true_implies] using h
  · simp [ha]

theorem measurableSet_corFineUpper (μ : PtNorm 1) (k N : ℤ) (x : Vertex 1)
    (r : ℕ) (u : ℝ) : MeasurableSet {ω | corFineUpper μ k N x r u ω} :=
  corFill_measurable_forall fun _y => corFill_measurable_imp
    (corFill_measurable_forall fun _z => corFill_measurable_imp
      (corFill_measurable_imp (corFill_measurable_imp (measurableSet_corCheapPath ..))))

theorem measurableSet_corFineLower (μ : PtNorm 1) (k N : ℤ) (x : Vertex 1)
    (r s : ℕ) (h : ℝ) (A : Set (Edge 1)) :
    MeasurableSet {ω | corFineLower μ k N x r s h A ω} :=
  measurableSet_corLowerTest ..

theorem measurableSet_corGood (P : Measure (Config 1)) [SFinite P] (μ : PtNorm 1)
    (k N : ℤ) (x : Vertex 1) (r s : ℕ) (h u : ℝ) :
    MeasurableSet {ω | corGood P μ k N x r s h u ω} := by
  simp only [corGood, Set.ofPred_and]
  refine (measurableSet_corFineUpper ..).inter ((measurableSet_corFineLower ..).inter ?_)
  exact measurableSet_le measurable_const (measurable_measure_prodMk_left
    (ν := P) ((measurableSet_corFineLower μ k N x r s h ∅).preimage (measurable_corRefill _)))

theorem corFineUpper_congr {μ : PtNorm 1} {k N : ℤ} {x : Vertex 1}
    {r : ℕ} {u : ℝ} {ω ξ : Config 1}
    (h : ∀ e ∈ corFillEdges k N x r, ω e = ξ e) :
    corFineUpper μ k N x r u ω ↔ corFineUpper μ k N x r u ξ :=
  ⟨fun hω y hy z hz hys hzs =>
    mem_corCheapPath_of_le (fun e he => (h e he).ge) (hω y hy z hz hys hzs),
    fun hξ y hy z hz hys hzs =>
      mem_corCheapPath_of_le (fun e he => (h e he).le) (hξ y hy z hz hys hzs)⟩

theorem corFineLower_congr {μ : PtNorm 1} {k N : ℤ} {x : Vertex 1}
    {r s : ℕ} {h : ℝ} {A : Set (Edge 1)} {ω ξ : Config 1}
    (he : ∀ e ∈ corFillEdges k N x s \ A, ω e = ξ e) :
    corFineLower μ k N x r s h A ω ↔ corFineLower μ k N x r s h A ξ :=
  corLowerTest_congr he he

theorem corFineLower_mono_avoidance {μ : PtNorm 1} {k N : ℤ} {x : Vertex 1}
    {r s : ℕ} {h : ℝ} {A B : Set (Edge 1)} {ω : Config 1}
    (hAB : A ⊆ B) (hω : corFineLower μ k N x r s h A ω) :
    corFineLower μ k N x r s h B ω := by
  have hsub : corFillEdges k N x s \ B ⊆ corFillEdges k N x s \ A :=
    fun _ e => ⟨e.1, fun he => e.2 (hAB he)⟩
  have hle (y z : Vertex 1) :
      (corTimeIn (corFillEdges k N x s \ A) ω y z : EReal) ≤
      (corTimeIn (corFillEdges k N x s \ B) ω y z : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_anti hsub ω y z)
  exact ⟨fun y hy z hz => (hω.1 y hy z hz).trans (hle y z),
    fun y hy z hz a ha b hb => (hω.2 y hy z hz a ha b hb).trans (hle y z)⟩

theorem corGood_congr {P : Measure (Config 1)} {μ : PtNorm 1} {k N : ℤ} {x : Vertex 1}
    {r s : ℕ} {h u : ℝ} {ω ξ : Config 1} (hrs : r ≤ s)
    (he : ∀ e ∈ corFillEdges k N x s, ω e = ξ e) :
    corGood P μ k N x r s h u ω ↔ corGood P μ k N x r s h u ξ := by
  have hf : {η | corFineLower μ k N x r s h ∅ (corRefill (corFillEdges k N x r) ω η)} =
      {η | corFineLower μ k N x r s h ∅ (corRefill (corFillEdges k N x r) ξ η)} := by
    ext η
    apply corFineLower_congr
    intro e hae
    by_cases hr : e ∈ corFillEdges k N x r
    · rw [corRefill_apply_mem ω η hr, corRefill_apply_mem ξ η hr]
    · rw [corRefill_apply_notMem ω η hr, corRefill_apply_notMem ξ η hr, he e hae.1]
  unfold corGood
  rw [hf, corFineUpper_congr (fun e hmem => he e (corFillEdges_mono hrs hmem)),
    corFineLower_congr (fun e hmem => he e hmem.1)]

theorem measurableSet_corBadChain (P : Measure (Config 1)) [SFinite P] (μ : PtNorm 1)
    (k N : ℤ) (p : Vertex 1) (R r s : ℕ) (h u : ℝ) :
    MeasurableSet {ω | corBadChain P μ k N p R r s h u ω} := by
  rw [show {ω | corBadChain P μ k N p R r s h u ω} =
    ⋃ x : Vertex 1, ⋃ y : Vertex 1, ⋃ γ : (latticeGraph 1).Walk x y,
      {ω | γ.IsPath ∧ R ≤ 2 * corRadius k (y - x) ∧
        ∀ z ∈ γ.support, corInStrip k 0 N z ∧ z ∈ corBox k p (2 * R) ∧
          ¬corGood P μ k N z r s h u ω} by ext ω; simp [corBadChain]]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun γ => ?_
  by_cases hγ : γ.IsPath ∧ R ≤ 2 * corRadius k (y - x)
  · simp only [hγ.1, hγ.2, true_and]
    refine corFill_measurable_forall fun z => corFill_measurable_imp ?_
    by_cases hz : corInStrip k 0 N z ∧ z ∈ corBox k p (2 * R)
    · simp only [hz.1, hz.2, true_and]
      exact (measurableSet_corGood P μ k N z r s h u).compl
    · simp [← and_assoc, hz]
  · have heq : {ω | γ.IsPath ∧ R ≤ 2 * corRadius k (y - x) ∧
        ∀ z ∈ γ.support, corInStrip k 0 N z ∧ z ∈ corBox k p (2 * R) ∧
          ¬corGood P μ k N z r s h u ω} = ∅ := by
      ext ω
      exact ⟨fun hw => (hγ ⟨hw.1, hw.2.1⟩).elim, False.elim⟩
    rw [heq]
    exact MeasurableSet.empty

theorem corBadChain_congr {P : Measure (Config 1)} {μ : PtNorm 1} {k N : ℤ}
    {p : Vertex 1} {R r s T : ℕ} {h u : ℝ} {ω ξ : Config 1}
    (hrs : r ≤ s) (hT : 2 * R + s ≤ T)
    (he : ∀ e ∈ corInternalEdges (corBox k p T), ω e = ξ e) :
    corBadChain P μ k N p R r s h u ω ↔ corBadChain P μ k N p R r s h u ξ := by
  have hlocal (z : Vertex 1) (hz : z ∈ corBox k p (2 * R)) :
      corGood P μ k N z r s h u ω ↔ corGood P μ k N z r s h u ξ := by
    apply corGood_congr hrs
    intro e hmem
    apply he e
    intro v hv
    have hvz : corRadius k (v - z) ≤ s := hmem.2 v hv
    have hzp : corRadius k (z - p) ≤ 2 * R := hz
    exact (corCoarse_radius_sub_le_add k p z v).trans
      ((add_le_add hvz hzp).trans (by simpa only [add_comm s] using hT))
  constructor
  · rintro ⟨x, y, γ, hp, hd, hg⟩
    exact ⟨x, y, γ, hp, hd, fun z hz => ⟨(hg z hz).1, (hg z hz).2.1,
      fun hgood => (hg z hz).2.2 ((hlocal z (hg z hz).2.1).mpr hgood)⟩⟩
  · rintro ⟨x, y, γ, hp, hd, hg⟩
    exact ⟨x, y, γ, hp, hd, fun z hz => ⟨(hg z hz).1, (hg z hz).2.1,
      fun hgood => (hg z hz).2.2 ((hlocal z (hg z hz).2.1).mp hgood)⟩⟩

end FPPLattice
