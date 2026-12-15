/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Geometry
public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.IntSoft
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
The soft objectives in the proof of the zero-projection independence lemma
(`intrinsic.tex`, lines 431–438).
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace FPPLattice

/-- The two signed discrete objectives use the same frame as the no-meeting event. -/
@[expose] noncomputable def intZeroSoftSample
    (μ : PtNorm 1) (n : ℕ+) (t γ ξ M : ℝ) (positive : Bool)
    (I Y : Set ℝ) (hI : I.Nonempty) (hY : Y.Nonempty)
    (hq : 0 < scaleR μ (n : ℕ) t) (ω : Config 1) : EReal :=
  let q := scaleR μ (n : ℕ) t
  intSoftMinimum μ t (intNomeetTilt μ n t γ) q (q ^ 2) M
    (if positive then intNomeetPerturbation n else -intNomeetPerturbation n)
    hq (sq_pos_of_pos hq) (intNomeetLength n 1) (intNomeetCutoff n ξ) I Y hI hY ω

/-- The infimum of penalized finite triples in a compactified epigraph. -/
@[expose] noncomputable def intZeroSoftValue
    (E : intEpiSpace) (I Y : Set ℝ) (_hI : I.Nonempty) (_hY : Y.Nonempty)
    (γ M : ℝ) : EReal :=
  sInf {c | ∃ x y z : ℝ, intEpiReach E x y z ∧
    c = ((z - γ * (y - x) + M * (Metric.infDist x I + Metric.infDist y Y) : ℝ) : EReal)}

/-- The real objective on finite triples. -/
@[expose] noncomputable def intZeroSoftCost (I Y : Set ℝ) (γ M : ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.2 - γ * (p.2.1 - p.1) + M * (Metric.infDist p.1 I + Metric.infDist p.2.1 Y)

theorem int_zero_softCost_continuous (I Y : Set ℝ) (γ M : ℝ) :
    Continuous (intZeroSoftCost I Y γ M) := by
  have hx : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hy : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hz : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  exact (hz.sub (continuous_const.mul (hy.sub hx))).add (continuous_const.mul
    (((Metric.continuous_infDist_pt I).comp hx).add ((Metric.continuous_infDist_pt Y).comp hy)))

theorem int_zero_softValue_lt_iff (E : intEpiSpace) (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) (γ M : ℝ) (a : EReal) :
    intZeroSoftValue E I Y hI hY γ M < a ↔
      ∃ p : ℝ × ℝ × ℝ, intEpiReach E p.1 p.2.1 p.2.2 ∧
        (intZeroSoftCost I Y γ M p : EReal) < a := by
  rw [intZeroSoftValue, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨x, y, z, hr, rfl⟩, hlt⟩
    exact ⟨(x, y, z), hr, hlt⟩
  · rintro ⟨⟨x, y, z⟩, hr, hlt⟩
    exact ⟨_, ⟨x, y, z, hr, rfl⟩, hlt⟩

/-- Strict sublevels are open hit events, even for sets with no finite triples. -/
theorem int_zero_softValue_isOpen_lt (I Y : Set ℝ) (hI : I.Nonempty) (hY : Y.Nonempty)
    (γ M : ℝ) (a : EReal) :
    IsOpen {E : intEpiSpace | intZeroSoftValue E I Y hI hY γ M < a} := by
  let U : Set (ℝ × ℝ × ℝ) := {p | (intZeroSoftCost I Y γ M p : EReal) < a}
  have hU : IsOpen U :=
    isOpen_lt (continuous_coe_real_ereal.comp (int_zero_softCost_continuous I Y γ M))
      continuous_const
  let f : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ) := (↑)
  have heq : {E : intEpiSpace | intZeroSoftValue E I Y hI hY γ M < a} =
      {E : intEpiSpace | ((E : Set (OnePoint (ℝ × ℝ × ℝ))) ∩ f '' U).Nonempty} := by
    ext E
    change intZeroSoftValue E I Y hI hY γ M < a ↔ _
    rw [int_zero_softValue_lt_iff]
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨f p, hp, p, hc, rfl⟩
    · rintro ⟨_, hp, p, hc, rfl⟩
      exact ⟨p, hp, hc⟩
  rw [heq]
  exact NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (OnePoint.isOpen_image_coe.mpr hU)

theorem int_zero_softValue_measurable (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) (γ M : ℝ) :
    Measurable (fun E : intEpiSpace => intZeroSoftValue E I Y hI hY γ M) :=
  measurable_of_Iio fun a => (int_zero_softValue_isOpen_lt I Y hI hY γ M a).measurableSet

theorem int_zero_softSample_measurable
    (μ : PtNorm 1) (n : ℕ+) (t γ ξ M : ℝ) (positive : Bool)
    (I Y : Set ℝ) (hI : I.Nonempty) (hY : Y.Nonempty)
    (hq : 0 < scaleR μ (n : ℕ) t) :
    Measurable (intZeroSoftSample μ n t γ ξ M positive I Y hI hY hq) :=
  measurable_intSoftMinimum μ t _ _ _ M _ hq _ _ _ I Y hI hY

private theorem int_zero_soft_abs_le_infDist {S : Set ℝ} (hS : IsCompact S)
    {s : ℝ} (hs : s ∈ S) (x : ℝ) :
    |x| ≤ Metric.infDist x S + (Metric.diam S + |s|) := by
  have hd := Metric.dist_le_infDist_add_diam (x := x) hS.isBounded hs
  rw [Real.dist_eq] at hd
  have ht := abs_add_le (x - s) s
  rw [sub_add_cancel] at ht
  linarith only [hd, ht]

private theorem int_zero_softCost_box
    (I Y : Set ℝ) (γ M : ℝ)
    (hI : IsCompact I) (hY : IsCompact Y) {i y : ℝ} (hi : i ∈ I) (hy : y ∈ Y)
    (hM : 0 < M) (p : ℝ × ℝ × ℝ) (hs : γ * (p.2.1 - p.1) ≤ p.2.2)
    (hc : intZeroSoftCost I Y γ M p ≤ 1) :
    let A := 1 / M + Metric.diam I + |i|
    let B := 1 / M + Metric.diam Y + |y|
    let C := 1 + |γ| * (A + B)
    p ∈ Icc (-A) A ×ˢ (Icc (-B) B ×ˢ Icc (-C) C) := by
  dsimp only [intZeroSoftCost] at hc
  have hx₀ := Metric.infDist_nonneg (x := p.1) (s := I)
  have hy₀ := Metric.infDist_nonneg (x := p.2.1) (s := Y)
  have hx : Metric.infDist p.1 I ≤ 1 / M := by
    apply (le_div_iff₀ hM).2
    nlinarith only [hc, hs, mul_nonneg hM.le hy₀]
  have hy' : Metric.infDist p.2.1 Y ≤ 1 / M := by
    apply (le_div_iff₀ hM).2
    nlinarith only [hc, hs, mul_nonneg hM.le hx₀]
  have hA := int_zero_soft_abs_le_infDist hI hi p.1
  have hB := int_zero_soft_abs_le_infDist hY hy p.2.1
  have hxa : |p.1| ≤ 1 / M + Metric.diam I + |i| := by linarith only [hx, hA]
  have hyb : |p.2.1| ≤ 1 / M + Metric.diam Y + |y| := by linarith only [hy', hB]
  have htilt : |γ * (p.2.1 - p.1)| ≤ |γ| *
      ((1 / M + Metric.diam I + |i|) + (1 / M + Metric.diam Y + |y|)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith only [hxa, hyb])) (abs_nonneg _)
  have hz : p.2.2 ≤ 1 + γ * (p.2.1 - p.1) := by
    linarith only [hc, mul_nonneg hM.le (add_nonneg hx₀ hy₀)]
  have hzc : |p.2.2| ≤ 1 + |γ| *
      ((1 / M + Metric.diam I + |i|) + (1 / M + Metric.diam Y + |y|)) := by
    rw [abs_le] at htilt ⊢
    constructor <;> linarith only [htilt.1, htilt.2, hs, hz]
  exact ⟨abs_le.mp hxa, abs_le.mp hyb, abs_le.mp hzc⟩

theorem int_zero_softValue_eq_zero_iff
    (E : intEpiSpace) (I Y : Set ℝ) (γ M : ℝ)
    (hI : IsCompact I) (hY : IsCompact Y) (hneI : I.Nonempty) (hneY : Y.Nonempty)
    (hM : 0 < M) (hs : ∀ x y z, intEpiReach E x y z → γ * (y - x) ≤ z) :
    intZeroSoftValue E I Y hneI hneY γ M = 0 ↔ intEpiHit E I Y γ 0 := by
  let cost := intZeroSoftCost I Y γ M
  have hcost (p : ℝ × ℝ × ℝ) (hr : intEpiReach E p.1 p.2.1 p.2.2) : 0 ≤ cost p := by
    have hpen := mul_nonneg hM.le
      (add_nonneg (Metric.infDist_nonneg (x := p.1) (s := I))
        (Metric.infDist_nonneg (x := p.2.1) (s := Y)))
    change 0 ≤ p.2.2 - γ * (p.2.1 - p.1) + _
    linarith only [hs _ _ _ hr, hpen]
  constructor
  · intro hzero
    obtain ⟨i, hi⟩ := (show ∃ i, i ∈ I from hneI)
    obtain ⟨y, hy⟩ := (show ∃ y, y ∈ Y from hneY)
    let A := 1 / M + Metric.diam I + |i|
    let B := 1 / M + Metric.diam Y + |y|
    let C := 1 + |γ| * (A + B)
    let T := Icc (-A) A ×ˢ (Icc (-B) B ×ˢ Icc (-C) C)
    let S : Set (ℝ × ℝ × ℝ) := {p | intEpiReach E p.1 p.2.1 p.2.2} ∩ T
    have hcS : IsCompact S := by
      have hclosed : IsClosed {p : ℝ × ℝ × ℝ | intEpiReach E p.1 p.2.1 p.2.2} :=
        (E.isCompact.isClosed).preimage OnePoint.continuous_coe
      exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
        (hclosed.inter (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))) inter_subset_right
    have hwitness (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : ∃ p ∈ S, cost p < a := by
      have hlt : intZeroSoftValue E I Y hneI hneY γ M < (a : EReal) := by
        rw [hzero]
        exact EReal.coe_pos.mpr ha
      obtain ⟨p, hp, hpa⟩ := (int_zero_softValue_lt_iff E I Y hneI hneY γ M _).1 hlt
      have hp' := EReal.coe_lt_coe_iff.mp hpa
      exact ⟨p, ⟨hp, int_zero_softCost_box I Y γ M hI hY hi hy hM p
        (hs _ _ _ hp) (hp'.le.trans ha')⟩, hp'⟩
    obtain ⟨p₀, hp₀, _⟩ := hwitness 1 one_pos le_rfl
    obtain ⟨p, hp, hmin⟩ := hcS.exists_isMinOn ⟨p₀, hp₀⟩
      (int_zero_softCost_continuous I Y γ M).continuousOn
    have hpzero : cost p = 0 := by
      apply le_antisymm _ (hcost p hp.1)
      by_contra! hpos
      obtain ⟨p', hp', hlt⟩ := hwitness (min 1 (cost p)) (lt_min one_pos hpos) (min_le_left _ _)
      exact ((hlt.trans_le (min_le_right _ _)).not_ge) (hmin hp')
    have hdiff := hs _ _ _ hp.1
    have hx₀ := Metric.infDist_nonneg (x := p.1) (s := I)
    have hy₀ := Metric.infDist_nonneg (x := p.2.1) (s := Y)
    change p.2.2 - γ * (p.2.1 - p.1) +
      M * (Metric.infDist p.1 I + Metric.infDist p.2.1 Y) = 0 at hpzero
    have hpen := mul_nonneg hM.le (add_nonneg hx₀ hy₀)
    have hz : p.2.2 = γ * (p.2.1 - p.1) := by linarith only [hpzero, hdiff, hpen]
    have hsum : Metric.infDist p.1 I + Metric.infDist p.2.1 Y = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hM.ne'
      linarith only [hz, hpzero]
    have hx : p.1 ∈ I := (hI.isClosed.mem_iff_infDist_zero hneI).2 (by linarith only [hsum, hy₀,
      hx₀])
    have hy' : p.2.1 ∈ Y := (hY.isClosed.mem_iff_infDist_zero hneY).2 (by linarith only [hsum, hx₀,
      hy₀])
    exact ⟨p.1, hx, p.2.1, hy', by simpa only [zero_add, ← hz] using (show intEpiReach E p.1 p.2.1
      p.2.2 from hp.1)⟩
  · rintro ⟨x, hx, y, hy, hz⟩
    unfold intZeroSoftValue
    apply le_antisymm
    · apply sInf_le
      refine ⟨x, y, 0 + γ * (y - x), hz, ?_⟩
      simp only [zero_add, sub_self, Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hy,
        add_zero, mul_zero, EReal.coe_zero]
    · apply le_sInf
      rintro _ ⟨x, y, z, hr, rfl⟩
      exact EReal.coe_nonneg.mpr (hcost (x, y, z) hr)

end FPPLattice
