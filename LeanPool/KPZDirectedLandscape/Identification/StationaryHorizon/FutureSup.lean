/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanFuturePathMap
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith

/-! # Future suprema of continuous paths

The queueing maps of Seppäläinen–Sorensen (Prob. Math. Phys. 4 (2023), arXiv:2112.10729v5,
(3.7)–(3.9)) are built from the future supremum `t ↦ sup_{s ≥ t} g s` of a continuous path `g`
that tends to `-∞` at `+∞`. This file defines it as a continuous path (with junk value `0` off
that class), through the package's future minimum, and records its elementary properties:
attainment, monotonicity, decay, behaviour under constant shifts and positive scaling, and
measurability in the path. -/

public section

open Set Filter
open scoped Pointwise Topology

namespace KPZIdentification.StationaryHorizon

/-- Decay at positive infinity: the admissible class for the future supremum. -/
@[expose] def FutureDecay (g : C(ℝ, ℝ)) : Prop := Tendsto g atTop atBot

theorem futureDecay_iff (g : C(ℝ, ℝ)) :
    FutureDecay g ↔ PathLaws.DL.FutureAdmissible (-g) := by
  unfold FutureDecay PathLaws.DL.FutureAdmissible
  rw [ContinuousMap.coe_neg]
  exact tendsto_neg_atTop_iff.symm

/-- The future supremum path `t ↦ sup_{s ≥ t} g s`, with junk value `0` when `g` does not
tend to `-∞` at `+∞`. -/
@[expose] noncomputable def fsup (g : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  open Classical in
  if h : FutureDecay g then
    ⟨fun t => -PathLaws.DL.futureMin ⟨-g, (futureDecay_iff g).1 h⟩ t,
      (PathLaws.DL.continuous_futureMin _).neg⟩
  else 0

section Basic

variable {g : C(ℝ, ℝ)}

theorem fsup_of_not (hg : ¬ FutureDecay g) : fsup g = 0 := by
  rw [fsup, dite_eq_right hg]

theorem fsup_apply (hg : FutureDecay g) (t : ℝ) : fsup g t = sSup (g '' Ici t) := by
  rw [fsup, dite_eq_left hg]
  change -sInf (((-g : C(ℝ, ℝ)) : ℝ → ℝ) '' Ici t) = _
  have himg : ((-g : C(ℝ, ℝ)) : ℝ → ℝ) '' Ici t = -(g '' Ici t) := by
    ext y
    simp only [mem_image, mem_Ici, ContinuousMap.neg_apply, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by rw [hxy, neg_neg]⟩
  rw [himg, Real.sInf_neg, neg_neg]

/-- The future supremum is attained. -/
theorem exists_isGreatest (hg : FutureDecay g) (t : ℝ) :
    ∃ s, t ≤ s ∧ IsGreatest (g '' Ici t) (g s) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hg.eventually (eventually_le_atBot (g t)))
  obtain ⟨s, hs, hmax⟩ := (isCompact_Icc : IsCompact (Icc t (max t b))).exists_isMaxOn
    (nonempty_Icc.2 (le_max_left t b)) g.continuous.continuousOn
  refine ⟨s, hs.1, ⟨s, hs.1, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxb : x ≤ max t b
  · exact hmax ⟨hx, hxb⟩
  · exact (hb x (le_trans (le_max_right _ _) (le_of_not_ge hxb))).trans
      (hmax ⟨le_rfl, le_max_left _ _⟩)

theorem bddAbove_image (hg : FutureDecay g) (t : ℝ) : BddAbove (g '' Ici t) := by
  obtain ⟨s, -, hs⟩ := exists_isGreatest hg t
  exact hs.bddAbove

theorem le_fsup (hg : FutureDecay g) {t x : ℝ} (hx : t ≤ x) : g x ≤ fsup g t := by
  rw [fsup_apply hg]
  exact le_csSup (bddAbove_image hg t) ⟨x, hx, rfl⟩

theorem fsup_le (hg : FutureDecay g) {t c : ℝ} (h : ∀ x, t ≤ x → g x ≤ c) :
    fsup g t ≤ c := by
  rw [fsup_apply hg]
  exact csSup_le ⟨g t, t, le_rfl, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem exists_fsup_eq (hg : FutureDecay g) (t : ℝ) : ∃ s, t ≤ s ∧ g s = fsup g t := by
  obtain ⟨s, hts, hs⟩ := exists_isGreatest hg t
  exact ⟨s, hts, by rw [fsup_apply hg, hs.csSup_eq]⟩

theorem self_le_fsup (hg : FutureDecay g) (t : ℝ) : g t ≤ fsup g t := le_fsup hg le_rfl

/-- Characterization of the future supremum by a bound and an attaining point. -/
theorem fsup_eq_of (hg : FutureDecay g) {t c : ℝ} (h : ∀ x, t ≤ x → g x ≤ c)
    (s : ℝ) (hs : t ≤ s) (hgs : g s = c) : fsup g t = c :=
  le_antisymm (fsup_le hg h) (hgs ▸ le_fsup hg hs)

theorem fsup_antitone (hg : FutureDecay g) : Antitone (fsup g) := fun _ _ htu =>
  fsup_le hg fun _ hx => le_fsup hg (htu.trans hx)

/-- If the future supremum strictly drops between `t` and `u`, it is attained in `[t, u]`. -/
theorem exists_mem_Icc_eq_fsup (hg : FutureDecay g) {t u : ℝ}
    (h : fsup g u < fsup g t) : ∃ r ∈ Icc t u, g r = fsup g t := by
  obtain ⟨s, hts, hs⟩ := exists_fsup_eq hg t
  refine ⟨s, ⟨hts, le_of_not_gt fun hus => ?_⟩, hs⟩
  have := le_fsup hg hus.le
  linarith

theorem fsup_futureDecay (hg : FutureDecay g) : FutureDecay (fsup g) := by
  refine tendsto_atTop_atBot.2 fun c => ?_
  obtain ⟨b, hb⟩ := tendsto_atTop_atBot.1 hg c
  exact ⟨b, fun t ht => fsup_le hg fun x hx => hb x (ht.trans hx)⟩

end Basic

section Algebra

theorem futureDecay_add_const {g : C(ℝ, ℝ)} (c : ℝ) :
    FutureDecay (g + ContinuousMap.const ℝ c) ↔ FutureDecay g := by
  unfold FutureDecay
  simp only [ContinuousMap.coe_add, ContinuousMap.coe_const]
  constructor
  · intro h
    have := tendsto_atBot_add_const_right atTop (-c) h
    simpa using this
  · exact tendsto_atBot_add_const_right atTop c

theorem fsup_add_const {g : C(ℝ, ℝ)} (hg : FutureDecay g) (c : ℝ) :
    fsup (g + ContinuousMap.const ℝ c) = fsup g + ContinuousMap.const ℝ c := by
  have hg' := (futureDecay_add_const c).2 hg
  ext t
  obtain ⟨s, hts, hs⟩ := exists_fsup_eq hg t
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  refine fsup_eq_of hg' (fun x hx => ?_) s hts ?_
  · simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    linarith [le_fsup hg hx]
  · simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, hs]

theorem futureDecay_smul {g : C(ℝ, ℝ)} {c : ℝ} (hc : 0 < c) :
    FutureDecay (c • g) ↔ FutureDecay g := by
  unfold FutureDecay
  simp only [ContinuousMap.coe_smul]
  change Tendsto (fun t => c * g t) atTop atBot ↔ _
  exact tendsto_const_mul_atBot_of_pos hc

theorem fsup_smul {g : C(ℝ, ℝ)} (hg : FutureDecay g) {c : ℝ} (hc : 0 < c) :
    fsup (c • g) = c • fsup g := by
  have hg' := (futureDecay_smul hc).2 hg
  ext t
  obtain ⟨s, hts, hs⟩ := exists_fsup_eq hg t
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  refine fsup_eq_of hg' (fun x hx => ?_) s hts ?_
  · simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_fsup hg hx) hc.le
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, hs]

end Algebra

section Measurability

private theorem measurableSet_futureDecay : MeasurableSet {g : C(ℝ, ℝ) | FutureDecay g} := by
  have hneg : Measurable (fun g : C(ℝ, ℝ) => -g) := continuous_neg.measurable
  have h := hneg PathLaws.DL.measurableSet_futureAdmissible
  convert h using 1
  ext g
  exact futureDecay_iff g

theorem measurable_fsup : Measurable fsup := by
  classical
  have hneg : Measurable (fun g : {g : C(ℝ, ℝ) // FutureDecay g} =>
      (⟨-g.1, (futureDecay_iff g.1).1 g.2⟩ : {f : C(ℝ, ℝ) // PathLaws.DL.FutureAdmissible f})) :=
    (continuous_neg.measurable.comp measurable_subtype_coe).subtype_mk
  have hpath : Measurable (fun g : {g : C(ℝ, ℝ) // FutureDecay g} =>
      (⟨fun t => -PathLaws.DL.futureMin ⟨-g.1, (futureDecay_iff g.1).1 g.2⟩ t,
        (PathLaws.DL.continuous_futureMin _).neg⟩ : C(ℝ, ℝ))) := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    exact ((PathLaws.DL.measurable_futureMin t).comp hneg).neg
  exact hpath.dite measurable_const measurableSet_futureDecay

end Measurability

end KPZIdentification.StationaryHorizon
