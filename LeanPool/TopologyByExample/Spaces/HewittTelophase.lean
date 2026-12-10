/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.Compact
public import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Theorems.HewittBaseCondensation

/-!
# Hewitt star condensation over the telophase space

We first build a compact, T₁, non-Hausdorff, locally path connected telophase base space
`TopologyByExample.TelophaseBase`: the interval `(0, 1]` with two non-Hausdorff origins
`origin false` and `origin true`.

We then form `TopologyByExample.HewittTelophase`, a Hewitt condensation over `TelophaseBase`
anchored at `base (pos 1)` in which every raw point outside
`{base (origin false), base (origin true), base (pos 1)}` is joined to `base (pos 1)` by a
copy of `TopologyByExample.BernsteinNiemytzkiCorkscrew.Space` (no corkscrew end is attached to
either origin).

* Being a condensation over the compact T₁, non-Hausdorff, locally path connected base
  `TelophaseBase`, `HewittTelophase` is T₁, non-Hausdorff, locally path connected, and countably
  metacompact.
* Every continuous real-valued function agrees with its value at `base (pos 1)` off the two
  origins, and both origins lie in the closure of the positive points, so `HewittTelophase` is
  strongly connected.
* Every point joins to `base (pos 1)` by a continuous path (via its corkscrew or along `(0, 1]`),
  so `HewittTelophase` is path connected.
* Removing either origin leaves an open Hausdorff (hence locally arc connected) subspace, and these
  two open subspaces cover `HewittTelophase`, so `HewittTelophase` is locally arc connected.
* Because no corkscrew is attached to either origin, every positive point `base (pos s)` with
  `0 < s < 1/2` separates the origin from points of coordinate `> s` inside the grown half-open
  neighbourhood `W_b` of `origin b`, so no injective path can join the two origins; hence
  `HewittTelophase` is not arc connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal unitInterval

namespace TopologyByExample

/-! ### The telophase base space -/

/-- The telophase space: `(0, 1]` with two non-Hausdorff origins `origin false` and
`origin true`. -/
inductive TelophaseBase : Type where
  /-- One of the two non-Hausdorff origins at `0`. -/
  | origin (b : Bool)
  /-- A positive point in `(0, 1]`. -/
  | pos (t : Ioc (0 : ℝ) 1)

namespace TelophaseBase

/-- The positive endpoint `1` of `(0, 1]`. -/
def onePt : Ioc (0 : ℝ) 1 :=
  ⟨1, zero_lt_one, le_rfl⟩

/-- Projection to `[0, 1]`, collapsing both origins to `0`. -/
def proj : TelophaseBase → unitInterval
  | .origin _ => 0
  | .pos t => ⟨t.val, t.property.1.le, t.property.2⟩

/-- Topology on `TelophaseBase`: positive points carry the Euclidean topology of `(0, 1]`, while
each `origin b` has basic neighbourhoods `{origin b} ∪ (0, ε)` excluding `origin (!b)`. -/
instance instTopologicalSpace : TopologicalSpace TelophaseBase where
  IsOpen U :=
    (∀ b : Bool, origin b ∈ U →
      ∃ ε > 0, ∀ y : TelophaseBase, (proj y : ℝ) < ε → y ≠ origin (!b) → y ∈ U) ∧
    (∀ t : Ioc (0 : ℝ) 1, pos t ∈ U →
      ∃ ε > 0, ∀ s : Ioc (0 : ℝ) 1, |s.val - t.val| < ε → pos s ∈ U)
  isOpen_univ :=
    ⟨fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ mem_univ _⟩,
     fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun b hb ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨ε₁, hε₁, hs₁⟩ := h₁.1 b hb.1
      obtain ⟨ε₂, hε₂, hs₂⟩ := h₂.1 b hb.2
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy hne ↦
        ⟨hs₁ y (lt_of_lt_of_le hy (min_le_left _ _)) hne,
         hs₂ y (lt_of_lt_of_le hy (min_le_right _ _)) hne⟩⟩
    · obtain ⟨ε₁, hε₁, hs₁⟩ := h₁.2 t ht.1
      obtain ⟨ε₂, hε₂, hs₂⟩ := h₂.2 t ht.2
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs ↦
        ⟨hs₁ s (lt_of_lt_of_le hs (min_le_left _ _)),
         hs₂ s (lt_of_lt_of_le hs (min_le_right _ _))⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun b ⟨U, hUS, hbU⟩ ↦ ?_, fun t ⟨U, hUS, htU⟩ ↦ ?_⟩
    · obtain ⟨ε, hε, hs⟩ := (hS U hUS).1 b hbU
      exact ⟨ε, hε, fun y hy hne ↦ ⟨U, hUS, hs y hy hne⟩⟩
    · obtain ⟨ε, hε, hs⟩ := (hS U hUS).2 t htU
      exact ⟨ε, hε, fun s hs' ↦ ⟨U, hUS, hs s hs'⟩⟩

theorem isOpen_iff {U : Set TelophaseBase} :
    IsOpen U ↔
      (∀ b : Bool, origin b ∈ U →
        ∃ ε > 0, ∀ y : TelophaseBase, (proj y : ℝ) < ε → y ≠ origin (!b) → y ∈ U) ∧
      (∀ t : Ioc (0 : ℝ) 1, pos t ∈ U →
        ∃ ε > 0, ∀ s : Ioc (0 : ℝ) 1, |s.val - t.val| < ε → pos s ∈ U) :=
  Iff.rfl

instance : Nonempty TelophaseBase := ⟨pos onePt⟩

instance : Nontrivial TelophaseBase := ⟨⟨origin false, origin true, fun h ↦ by cases h⟩⟩

/-- The projection to `[0, 1]` is continuous. -/
theorem continuous_proj : Continuous proj := by
  rw [continuous_def]
  intro V hV
  refine ⟨fun b hb ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 hb
    refine ⟨ε, hε, fun y hy _ ↦ hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_nonneg (proj y).property.1]
    exact hy
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (proj (pos t)) ht
    refine ⟨ε, hε, fun s hs ↦ hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hs

/-- The inclusion of `(0, 1]` into `TelophaseBase` is continuous. -/
theorem continuous_pos : Continuous pos := by
  rw [continuous_def]
  intro U hU
  rw [Metric.isOpen_iff]
  intro t ht
  obtain ⟨ε, hε, hs⟩ := hU.2 t ht
  refine ⟨ε, hε, fun s hball ↦ hs s ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hball
  exact hball

/-- For each `b : Bool`, the map `t ↦ if t = 0 then origin b else pos t` is continuous from
`[0, 1]` to `TelophaseBase`. -/
def fromUnitInterval (b : Bool) (t : unitInterval) : TelophaseBase :=
  if h : (t : ℝ) = 0 then origin b else
    pos ⟨t.val, lt_of_le_of_ne t.property.1 (Ne.symm h), t.property.2⟩

theorem continuous_fromUnitInterval (b : Bool) : Continuous (fromUnitInterval b) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : ℝ) = 0
  · rw [ContinuousAt, tendsto_nhds]
    intro U hU hmem
    have hbU : origin b ∈ U := by
      simpa [fromUnitInterval, ht] using hmem
    obtain ⟨ε, hε, hs⟩ := hU.1 b hbU
    have hnhds : Metric.ball t ε ∈ 𝓝 t := Metric.ball_mem_nhds t hε
    filter_upwards [hnhds] with s hs_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ht, sub_zero,
      abs_of_nonneg s.property.1] at hs_ball
    by_cases hs0 : (s : ℝ) = 0
    · simpa [fromUnitInterval, hs0] using hbU
    · refine hs (fromUnitInterval b s) ?_ ?_
      · simpa [fromUnitInterval, hs0, proj] using hs_ball
      · simp [fromUnitInterval, hs0]
  · rw [ContinuousAt, tendsto_nhds]
    intro U hU hmem
    have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    let tp : Ioc (0 : ℝ) 1 := ⟨t.val, ht_pos, t.property.2⟩
    have htpU : pos tp ∈ U := by simpa [fromUnitInterval, ht, tp] using hmem
    obtain ⟨ε, hε, hs⟩ := hU.2 tp htpU
    let δ : ℝ := min ε ((t : ℝ) / 2)
    have hδ : 0 < δ := lt_min hε (half_pos ht_pos)
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs_ball
    have hs_pos : 0 < (s : ℝ) := by
      have := (abs_lt.mp (lt_of_lt_of_le hs_ball (min_le_right _ _))).1
      linarith
    have hs0 : (s : ℝ) ≠ 0 := hs_pos.ne'
    have hmem' := hs ⟨s.val, hs_pos, s.property.2⟩ (lt_of_lt_of_le hs_ball (min_le_left _ _))
    simpa [fromUnitInterval, hs0] using hmem'

/-- `TelophaseBase` is T₁. -/
instance t1Space : T1Space TelophaseBase := by
  refine ⟨fun x ↦ ?_⟩
  rw [← isOpen_compl_iff]
  cases x with
  | origin b₀ =>
    refine ⟨fun b hb ↦ ?_, fun t _ ↦ ?_⟩
    · have hne : b ≠ b₀ := fun h ↦ hb (congrArg origin h)
      refine ⟨1, zero_lt_one, fun y _ hy hEq ↦ hy (hEq.trans ?_)⟩
      cases b <;> cases b₀ <;> first | rfl | exact (hne rfl).elim
    · exact ⟨1, zero_lt_one, fun s _ hEq ↦ by cases hEq⟩
  | pos t₀ =>
    refine ⟨fun b _ ↦ ?_, fun t ht ↦ ?_⟩
    · refine ⟨t₀.val, t₀.property.1, fun y hy _ hEq ↦ ?_⟩
      subst hEq
      exact (lt_irrefl t₀.val) hy
    · have hne : t.val ≠ t₀.val := fun h ↦ ht (congrArg pos (Subtype.ext h))
      refine ⟨|t.val - t₀.val|, abs_pos.mpr (sub_ne_zero.mpr hne), fun s hs hEq ↦ ?_⟩
      have hst : s.val = t₀.val := congrArg Subtype.val (pos.inj hEq)
      rw [hst, abs_sub_comm] at hs
      exact lt_irrefl _ hs

/-- `TelophaseBase` is not Hausdorff: `origin false` and `origin true` cannot be separated. -/
theorem not_t2Space : ¬T2Space TelophaseBase := by
  intro h
  obtain ⟨U, V, hU, hV, hfU, htV, hdisj⟩ :=
    t2_separation (show origin false ≠ origin true by intro hEq; cases hEq)
  obtain ⟨ε₁, hε₁, hs₁⟩ := hU.1 false hfU
  obtain ⟨ε₂, hε₂, hs₂⟩ := hV.1 true htV
  let r : ℝ := min (min ε₁ ε₂) 1 / 2
  have hr_pos : 0 < r := half_pos (lt_min (lt_min hε₁ hε₂) zero_lt_one)
  have hr_le : r ≤ 1 := by
    dsimp only [r]
    have : min (min ε₁ ε₂) 1 ≤ 1 := min_le_right _ _
    linarith
  have hr_lt₁ : r < ε₁ := by
    dsimp only [r]
    have h1 : min (min ε₁ ε₂) 1 ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : 0 < min (min ε₁ ε₂) 1 := lt_min (lt_min hε₁ hε₂) zero_lt_one
    linarith
  have hr_lt₂ : r < ε₂ := by
    dsimp only [r]
    have h1 : min (min ε₁ ε₂) 1 ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : 0 < min (min ε₁ ε₂) 1 := lt_min (lt_min hε₁ hε₂) zero_lt_one
    linarith
  exact hdisj.le_bot ⟨hs₁ (pos ⟨r, hr_pos, hr_le⟩) hr_lt₁ (fun hEq ↦ by cases hEq),
    hs₂ (pos ⟨r, hr_pos, hr_le⟩) hr_lt₂ (fun hEq ↦ by cases hEq)⟩

/-- `TelophaseBase` is compact. -/
instance compactSpace : CompactSpace TelophaseBase := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  obtain ⟨ifalse, hif⟩ := mem_iUnion.mp (hcov (mem_univ (origin false)))
  obtain ⟨itrue, hit⟩ := mem_iUnion.mp (hcov (mem_univ (origin true)))
  obtain ⟨ε, hε, hsf⟩ := (hUo ifalse).1 false hif
  let δ : ℝ := min ε 1 / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hε zero_lt_one)
  have hδ_lt : δ < ε := by
    dsimp only [δ]
    have h1 : min ε 1 ≤ ε := min_le_left _ _
    have h2 : 0 < min ε 1 := lt_min hε zero_lt_one
    linarith
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]
    have h1 : min ε 1 ≤ 1 := min_le_right _ _
    linarith
  let f : Icc δ 1 → TelophaseBase := fun x ↦ pos ⟨x.val, hδ_pos.trans_le x.property.1, x.property.2⟩
  have hf_cont : Continuous f :=
    continuous_pos.comp (continuous_subtype_val.subtype_mk _)
  have hcomp : IsCompact (range f) := by
    rw [← image_univ]
    exact isCompact_univ.image hf_cont
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover U hUo (fun _ _ ↦ hcov (mem_univ _))
  classical
  refine ⟨insert ifalse (insert itrue s), fun x _ ↦ ?_⟩
  cases x with
  | origin b =>
    cases b
    · exact mem_iUnion₂.mpr ⟨ifalse, Finset.mem_insert_self _ _, hif⟩
    · exact mem_iUnion₂.mpr
        ⟨itrue, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hit⟩
  | pos t =>
    by_cases ht : t.val < δ
    · exact mem_iUnion₂.mpr ⟨ifalse, Finset.mem_insert_self _ _,
        hsf (pos t) (ht.trans hδ_lt) (fun hEq ↦ by cases hEq)⟩
    · have hmem : pos t ∈ range f := ⟨⟨t.val, not_lt.mp ht, t.property.2⟩, rfl⟩
      obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hs hmem)
      exact mem_iUnion₂.mpr
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi), hti⟩

/-- `TelophaseBase` is locally path connected. -/
instance locallyPathConnectedSpace : LocallyPathConnectedSpace TelophaseBase := by
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  cases x with
  | origin b =>
    obtain ⟨ε, hε, hs⟩ := hO.1 b hxO
    let r : ℝ := min ε 1
    have hr0 : 0 < r := lt_min hε zero_lt_one
    have hrε : r ≤ ε := min_le_left _ _
    let V : Set TelophaseBase := {y | (proj y : ℝ) < r ∧ y ≠ origin (!b)}
    have hV_open : IsOpen V := by
      refine ⟨fun c hc ↦ ?_, fun t ht ↦ ?_⟩
      · have hcb : c = b := by cases c <;> cases b <;> first | rfl | exact (hc.2 rfl).elim
        subst hcb
        exact ⟨r, hr0, fun y hy hne ↦ ⟨hy, hne⟩⟩
      · refine ⟨r - t.val, sub_pos.mpr ht.1, fun s hs' ↦ ⟨?_, fun hEq ↦ by cases hEq⟩⟩
        have := (abs_lt.mp hs').2
        change s.val < r
        linarith
    have hxV : origin b ∈ V :=
      ⟨by simpa [proj] using hr0, fun hEq ↦ by cases b <;> cases hEq⟩
    have hVO : V ⊆ O := fun y ⟨hy, hne⟩ ↦ hs y (lt_of_lt_of_le hy hrε) hne
    have hV_pc : IsPathConnected V := by
      refine ⟨origin b, hxV, fun y hy ↦ ?_⟩
      cases y with
      | origin c =>
        have hcb : c = b := by cases c <;> cases b <;> first | rfl | exact (hy.2 rfl).elim
        subst hcb
        exact JoinedIn.refl hxV
      | pos t =>
        let scale : unitInterval → unitInterval := fun s ↦
          ⟨(s : ℝ) * t.val, mul_nonneg s.property.1 t.property.1.le,
            (mul_le_of_le_one_left t.property.1.le s.property.2).trans t.property.2⟩
        have hscale_cont : Continuous scale :=
          (continuous_subtype_val.mul continuous_const).subtype_mk _
        let γ : Path (origin b) (pos t) :=
          { toFun := fun s ↦ fromUnitInterval b (scale s)
            continuous_toFun := (continuous_fromUnitInterval b).comp hscale_cont
            source' := by simp [fromUnitInterval, scale]
            target' := by
              have htne : t.val ≠ 0 := t.property.1.ne'
              have h1 : (scale 1 : ℝ) = t.val := by simp [scale]
              simp [fromUnitInterval, h1, htne] }
        refine ⟨γ, fun s ↦ ?_⟩
        by_cases hs0 : (scale s : ℝ) = 0
        · change fromUnitInterval b (scale s) ∈ V
          simpa [fromUnitInterval, hs0] using hxV
        · change fromUnitInterval b (scale s) ∈ V
          simp only [fromUnitInterval, hs0, ↓reduceDIte]
          refine ⟨?_, fun hEq ↦ by cases hEq⟩
          change (s : ℝ) * t.val < r
          exact (mul_le_of_le_one_left t.property.1.le s.property.2).trans_lt hy.1
    exact ⟨V, hV_open.mem_nhds hxV, hV_pc, hVO.trans hOU⟩
  | pos t₀ =>
    obtain ⟨ε, hε, hs⟩ := hO.2 t₀ hxO
    let V : Set TelophaseBase := {y | ∃ s : Ioc (0 : ℝ) 1, y = pos s ∧ |s.val - t₀.val| < ε}
    have hV_open : IsOpen V := by
      refine ⟨fun b ⟨s, hEq, _⟩ ↦ (by cases hEq), fun t ⟨s, hEq, hsε⟩ ↦ ?_⟩
      have hts : t = s := pos.inj hEq
      subst hts
      refine ⟨ε - |t.val - t₀.val|, sub_pos.mpr hsε, fun u hu ↦ ⟨u, rfl, ?_⟩⟩
      have htri : |u.val - t₀.val| ≤ |u.val - t.val| + |t.val - t₀.val| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u.val - t.val) (t.val - t₀.val)
      linarith
    have hxV : pos t₀ ∈ V := ⟨t₀, rfl, by simpa using hε⟩
    have hVO : V ⊆ O := fun _ ⟨s, hEq, hsε⟩ ↦ hEq ▸ hs s hsε
    have hV_pc : IsPathConnected V := by
      refine ⟨pos t₀, hxV, fun _ ⟨t, hEq, htε⟩ ↦ ?_⟩
      subst hEq
      let segFun : unitInterval → Ioc (0 : ℝ) 1 := fun s ↦
        ⟨(1 - (s : ℝ)) * t₀.val + (s : ℝ) * t.val, by
          have h1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
          have h2 : 0 ≤ (s : ℝ) := s.property.1
          have hpos : 0 < (1 - (s : ℝ)) * t₀.val + (s : ℝ) * t.val := by
            rcases eq_or_lt_of_le h2 with hs0 | hspos
            · rw [← hs0, sub_zero, one_mul, zero_mul, add_zero]
              exact t₀.property.1
            · nlinarith [t₀.property.1, t.property.1]
          exact ⟨hpos, by nlinarith [t₀.property.2, t.property.2]⟩⟩
      have hseg_cont : Continuous segFun :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _
      let γ : Path (pos t₀) (pos t) :=
        { toFun := fun s ↦ pos (segFun s)
          continuous_toFun := continuous_pos.comp hseg_cont
          source' := by
            apply congrArg pos; apply Subtype.ext; simp [segFun]
          target' := by
            apply congrArg pos; apply Subtype.ext; simp [segFun] }
      refine ⟨γ, fun s ↦ ⟨segFun s, rfl, ?_⟩⟩
      have hsub : (segFun s).val - t₀.val = (s : ℝ) * (t.val - t₀.val) := by
        dsimp only [segFun]; ring
      rw [hsub, abs_mul, abs_of_nonneg s.property.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) s.property.2).trans_lt htε
    exact ⟨V, hV_open.mem_nhds hxV, hV_pc, hVO.trans hOU⟩

/-- Any two distinct points of `TelophaseBase` outside `{origin (!b)}` have disjoint open
neighbourhoods. -/
theorem exists_disjoint_open_of_ne_origin (b : Bool) {p₁ p₂ : TelophaseBase}
    (hp₁ : p₁ ≠ origin (!b)) (hp₂ : p₂ ≠ origin (!b)) (hne : p₁ ≠ p₂) :
    ∃ U V : Set TelophaseBase, IsOpen U ∧ IsOpen V ∧ p₁ ∈ U ∧ p₂ ∈ V ∧ Disjoint U V := by
  have hproj_ne : (proj p₁ : ℝ) ≠ (proj p₂ : ℝ) := by
    cases p₁ with
    | origin c₁ =>
      cases p₂ with
      | origin c₂ =>
        cases b <;> cases c₁ <;> cases c₂ <;> first
          | exact (hp₁ rfl).elim
          | exact (hp₂ rfl).elim
          | exact (hne rfl).elim
      | pos t₂ => exact t₂.property.1.ne
    | pos t₁ =>
      cases p₂ with
      | origin c₂ => exact t₁.property.1.ne'
      | pos t₂ => exact fun h ↦ hne (congrArg pos (Subtype.ext h))
  let m : ℝ := ((proj p₁ : ℝ) + (proj p₂ : ℝ)) / 2
  rcases lt_or_gt_of_ne hproj_ne with hlt | hgt
  · refine ⟨{y | (proj y : ℝ) < m}, {y | m < (proj y : ℝ)},
      (isOpen_lt (continuous_subtype_val.comp continuous_proj) continuous_const),
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_proj)),
      by change (proj p₁ : ℝ) < m; dsimp only [m]; linarith,
      by change m < (proj p₂ : ℝ); dsimp only [m]; linarith,
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        have h1' : (proj _ : ℝ) < m := h1
        have h2' : m < (proj _ : ℝ) := h2
        linarith⟩
  · refine ⟨{y | m < (proj y : ℝ)}, {y | (proj y : ℝ) < m},
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_proj)),
      (isOpen_lt (continuous_subtype_val.comp continuous_proj) continuous_const),
      by change m < (proj p₁ : ℝ); dsimp only [m]; linarith,
      by change (proj p₂ : ℝ) < m; dsimp only [m]; linarith,
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        have h1' : m < (proj _ : ℝ) := h1
        have h2' : (proj _ : ℝ) < m := h2
        linarith⟩

end TelophaseBase

/-! ### Star Hewitt condensation over `TelophaseBase` -/

namespace HewittTelophase

open HewittBaseCondensation DoubleJones TelophaseBase

/-- The anchor point `pos onePt` (`t = 1`) in `TelophaseBase`. -/
def anchorBase : TelophaseBase :=
  .pos onePt

/-- Raw points outside `{base (origin false), base (origin true), base (pos 1)}`. -/
abbrev Attachable :=
  {x : RawPoint TelophaseBase //
    x ≠ .base (.origin false) ∧ x ≠ .base (.origin true) ∧ x ≠ .base anchorBase}

/-- The attachable raw points have the same cardinality as `TelophaseBase ⊕ ℝ`. -/
theorem cardinal_attachable : #Attachable = #(TelophaseBase ⊕ ℝ) := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans (cardinal_rawPoint TelophaseBase).le
  · exact Cardinal.mk_le_of_injective
      (f := fun i : TelophaseBase ⊕ ℝ ↦
        (⟨.cork i 0 (Niemytzki.axisPt 0),
          ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩ : Attachable))
      fun _ _ h ↦ by
        have := congrArg Subtype.val h
        cases this
        rfl

/-- A fixed bijection indexing all attachable points by `TelophaseBase ⊕ ℝ`. -/
def starEnum : (TelophaseBase ⊕ ℝ) ≃ Attachable :=
  Classical.choice (Cardinal.eq.mp cardinal_attachable.symm)

/-- The star attachment map: every corkscrew copy `i` joins `(starEnum i).val` at `.pos` to
`.base anchorBase` at `.neg`, never touching either origin. -/
def starAttach (i : TelophaseBase ⊕ ℝ) : RawPoint TelophaseBase × RawPoint TelophaseBase :=
  ((starEnum i).val, .base anchorBase)

end HewittTelophase

/-- The Hewitt star condensation over the telophase space: a T₁, non-Hausdorff, strongly
connected, path-connected, non-arc-connected, locally arc-connected, countably metacompact
space. -/
abbrev HewittTelophase : Type :=
  HewittBaseCondensation.Condensed TelophaseBase HewittTelophase.starAttach

namespace HewittTelophase

open HewittBaseCondensation DoubleJones TelophaseBase

/-- The anchor point `base starAttach anchorBase`. -/
def anchorPt : HewittTelophase :=
  base starAttach anchorBase

/-- `HewittTelophase` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton HewittTelophase :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- `HewittTelophase` is T₁. -/
theorem t1Space : T1Space HewittTelophase := inferInstance

/-- `HewittTelophase` is not Hausdorff, since `TelophaseBase` embeds into it. -/
theorem not_t2Space : ¬T2Space HewittTelophase := by
  intro h
  exact TelophaseBase.not_t2Space
    (isClosedEmbedding_base (attach := starAttach)).isEmbedding.t2Space

/-- `HewittTelophase` is countably metacompact, as `TelophaseBase` is compact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace HewittTelophase :=
  countablyMetacompactSpace_condensed

/-- `HewittTelophase` is strongly connected: every non-origin point agrees with `anchorPt` via a
corkscrew copy, and both origins lie in the closure of the positive points. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace HewittTelophase := by
  refine ⟨fun f x y ↦ ?_⟩
  have hnon_origin : ∀ z : HewittTelophase,
      z ≠ base starAttach (.origin false) → z ≠ base starAttach (.origin true) →
      f z = f anchorPt := by
    intro z hf ht
    by_cases hz : z = anchorPt
    · exact congrArg f hz
    · have hne1 : z.toRaw ≠ .base (.origin false) := fun h ↦ hf (Condensed.ext h)
      have hne2 : z.toRaw ≠ .base (.origin true) := fun h ↦ ht (Condensed.ext h)
      have hne3 : z.toRaw ≠ .base anchorBase := fun h ↦ hz (Condensed.ext h)
      let i := starEnum.symm ⟨z.toRaw, hne1, hne2, hne3⟩
      have h := BernsteinNiemytzkiCorkscrew.ideal_values_eq
        (f.comp ⟨copy starAttach i, continuous_copy i⟩)
      change f (copy starAttach i .neg) = f (copy starAttach i .pos) at h
      have hpos : copy starAttach i .pos = z := Condensed.ext (by
        change (starEnum i).val = z.toRaw
        simp [i])
      rw [hpos] at h
      exact h.symm
  have horigin (b : Bool) : f (base starAttach (.origin b)) = f anchorPt := by
    let γ : unitInterval → HewittTelophase :=
      fun t ↦ base starAttach (fromUnitInterval b t)
    have hγ_cont : Continuous γ := continuous_base.comp (continuous_fromUnitInterval b)
    let a : ℕ → unitInterval := fun n ↦
      ⟨1 / ((n : ℝ) + 2), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have ha_tend : Tendsto a atTop (𝓝 (0 : unitInterval)) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      exact hinv.congr fun n ↦ (one_div _).symm
    have hfa : ∀ n : ℕ, f (γ (a n)) = f anchorPt := by
      intro n
      have hpos : (0 : ℝ) < (a n : ℝ) := by dsimp only [a]; positivity
      have hne0 : (a n : ℝ) ≠ 0 := hpos.ne'
      apply hnon_origin
      · intro hEq
        have := base_injective hEq
        simp [fromUnitInterval, hne0] at this
      · intro hEq
        have := base_injective hEq
        simp [fromUnitInterval, hne0] at this
    have ht1 : Tendsto (fun n ↦ f (γ (a n))) atTop (𝓝 (f (γ 0))) :=
      ((f.continuous.comp hγ_cont).tendsto 0).comp ha_tend
    have ht2 : Tendsto (fun n ↦ f (γ (a n))) atTop (𝓝 (f anchorPt)) := by
      simp [hfa]
    have hγ0 : γ 0 = base starAttach (.origin b) := by simp [γ, fromUnitInterval]
    rw [hγ0] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hconst (z : HewittTelophase) : f z = f anchorPt := by
    by_cases hf : z = base starAttach (.origin false)
    · exact hf ▸ horigin false
    · by_cases ht : z = base starAttach (.origin true)
      · exact ht ▸ horigin true
      · exact hnon_origin z hf ht
  exact (hconst x).trans (hconst y).symm

/-- `HewittTelophase` is path connected: every point joins to `anchorPt`. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace HewittTelophase := by
  refine ⟨fun x y ↦ ?_⟩
  have hjoin (z : HewittTelophase) : Joined z anchorPt := by
    by_cases hf : z = base starAttach (.origin false)
    · subst hf
      refine ⟨{
        toFun := fun t ↦ base starAttach (fromUnitInterval false t)
        continuous_toFun := continuous_base.comp (continuous_fromUnitInterval false)
        source' := by simp [fromUnitInterval]
        target' := by simp [fromUnitInterval, anchorPt, anchorBase, onePt] }⟩
    · by_cases ht : z = base starAttach (.origin true)
      · subst ht
        refine ⟨{
          toFun := fun t ↦ base starAttach (fromUnitInterval true t)
          continuous_toFun := continuous_base.comp (continuous_fromUnitInterval true)
          source' := by simp [fromUnitInterval]
          target' := by simp [fromUnitInterval, anchorPt, anchorBase, onePt] }⟩
      · by_cases hz : z = anchorPt
        · subst hz; exact Joined.refl _
        · have hne1 : z.toRaw ≠ .base (.origin false) := fun h ↦ hf (Condensed.ext h)
          have hne2 : z.toRaw ≠ .base (.origin true) := fun h ↦ ht (Condensed.ext h)
          have hne3 : z.toRaw ≠ .base anchorBase := fun h ↦ hz (Condensed.ext h)
          let i := starEnum.symm ⟨z.toRaw, hne1, hne2, hne3⟩
          have h := (BernsteinNiemytzkiCorkscrew.pathConnectedSpace.joined
            DoubleJones.Space.pos .neg).map (continuous_copy (attach := starAttach) i)
          have hpos : copy starAttach i .pos = z := Condensed.ext (by
            change (starEnum i).val = z.toRaw
            simp [i])
          have hneg : copy starAttach i .neg = anchorPt := rfl
          rwa [hpos, hneg] at h
  exact (hjoin x).trans (hjoin y).symm

/-! ### Disjoint open growth and local arc connectedness -/

private def starEndTail (b : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  if b then h.choose_spec.choose else h.choose

private theorem isOpen_starEndTail (b : Bool) : IsOpen (starEndTail b) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  cases b
  · exact h.choose_spec.choose_spec.1
  · exact h.choose_spec.choose_spec.2.1

private theorem disjoint_starEndTail : Disjoint (starEndTail false) (starEndTail true) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  exact h.choose_spec.choose_spec.2.2.2.2

private theorem tip_mem_starEndTail_iff (b c : Bool) : tip c ∈ starEndTail b ↔ c = b := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  have hneg : tip false ∈ starEndTail false := h.choose_spec.choose_spec.2.2.1
  have hpos : tip true ∈ starEndTail true := h.choose_spec.choose_spec.2.2.2.1
  have hdisj := disjoint_starEndTail
  cases b <;> cases c
  · simp [hneg]
  · simp [disjoint_right.mp hdisj hpos]
  · simp [disjoint_left.mp hdisj hneg]
  · simp [hpos]

private theorem disjoint_grow {U₀ V₀ : Set TelophaseBase}
    {S₁ S₂ : (TelophaseBase ⊕ ℝ) → Set BernsteinNiemytzkiCorkscrew.Space}
    {T : (TelophaseBase ⊕ ℝ) → Bool → Set BernsteinNiemytzkiCorkscrew.Space}
    (hUV : Disjoint U₀ V₀)
    (hS : ∀ i, Disjoint (S₁ i) (S₂ i))
    (hS₁T : ∀ i c, Disjoint (S₁ i) (T i c))
    (hS₂T : ∀ i c, Disjoint (S₂ i) (T i c))
    (hT : ∀ i, Disjoint (T i false) (T i true)) :
    Disjoint (grow starAttach U₀ S₁ T) (grow starAttach V₀ S₂ T) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  change Reached starAttach U₀ S₁ T x at hx₁
  induction hx₁ with
  | baseSeed b hb =>
    cases (show Reached starAttach V₀ S₂ T (base starAttach b) from hx₂) with
    | baseSeed _ hb₂ => exact hUV.le_bot ⟨hb, hb₂⟩
  | corkSeed i k w hs₁ =>
    cases (show Reached starAttach V₀ S₂ T ⟨.cork i k w⟩ from hx₂) with
    | corkSeed _ _ _ hs₂ => exact (hS i).le_bot ⟨hs₁, hs₂⟩
    | child _ _ _ c _ ht₂ => exact (hS₁T i c).le_bot ⟨hs₁, ht₂⟩
  | child i k w c₁ _ ht₁ ih =>
    cases (show Reached starAttach V₀ S₂ T ⟨.cork i k w⟩ from hx₂) with
    | corkSeed _ _ _ hs₂ => exact (hS₂T i c₁).le_bot ⟨hs₂, ht₁⟩
    | child _ _ _ c₂ hp₂ ht₂ =>
      have hc : c₁ = c₂ := by
        cases c₁ <;> cases c₂
        · rfl
        · exact False.elim ((hT i).le_bot ⟨ht₁, ht₂⟩)
        · exact False.elim ((hT i).le_bot ⟨ht₂, ht₁⟩)
        · rfl
      subst hc
      exact ih hp₂

private theorem exists_three_disjoint_corkscrew (p : BernsteinNiemytzkiCorkscrew.Space)
    (hp_neg : p ≠ .neg) (hp_pos : p ≠ .pos) :
    ∃ Ef Et S : Set BernsteinNiemytzkiCorkscrew.Space,
      IsOpen Ef ∧ IsOpen Et ∧ IsOpen S ∧
      tip false ∈ Ef ∧ tip true ∈ Et ∧ p ∈ S ∧
      Disjoint Ef Et ∧ Disjoint S Ef ∧ Disjoint S Et := by
  obtain ⟨U₁, V₁, hU₁, hV₁, h1, h2, h12⟩ := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  obtain ⟨U₂, W₁, hU₂, hW₁, h3, h4, h34⟩ := t2_separation hp_neg.symm
  obtain ⟨V₂, W₂, hV₂, hW₂, h5, h6, h56⟩ := t2_separation hp_pos.symm
  refine ⟨U₁ ∩ U₂, V₁ ∩ V₂, W₁ ∩ W₂, hU₁.inter hU₂, hV₁.inter hV₂, hW₁.inter hW₂,
    ⟨h1, h3⟩, ⟨h2, h5⟩, ⟨h4, h6⟩, ?_, ?_, ?_⟩
  · exact h12.mono inter_subset_left inter_subset_left
  · exact h34.symm.mono inter_subset_left inter_subset_right
  · exact h56.symm.mono inter_subset_right inter_subset_right

private theorem exists_four_disjoint_corkscrew (p q : BernsteinNiemytzkiCorkscrew.Space)
    (hpq : p ≠ q) (hp_neg : p ≠ .neg) (hp_pos : p ≠ .pos)
    (hq_neg : q ≠ .neg) (hq_pos : q ≠ .pos) :
    ∃ Ef Et Sp Sq : Set BernsteinNiemytzkiCorkscrew.Space,
      IsOpen Ef ∧ IsOpen Et ∧ IsOpen Sp ∧ IsOpen Sq ∧
      tip false ∈ Ef ∧ tip true ∈ Et ∧ p ∈ Sp ∧ q ∈ Sq ∧
      Disjoint Ef Et ∧ Disjoint Sp Sq ∧
      Disjoint Sp Ef ∧ Disjoint Sp Et ∧ Disjoint Sq Ef ∧ Disjoint Sq Et := by
  obtain ⟨Ef₁, Et₁, Sp₁, hEf₁, hEt₁, hSp₁, hf₁, ht₁, hp₁, dft₁, dpf₁, dpt₁⟩ :=
    exists_three_disjoint_corkscrew p hp_neg hp_pos
  obtain ⟨Ef₂, Et₂, Sq₁, hEf₂, hEt₂, hSq₁, hf₂, ht₂, hq₁, _, dqf₁, dqt₁⟩ :=
    exists_three_disjoint_corkscrew q hq_neg hq_pos
  obtain ⟨Ap, Aq, hAp, hAq, hpA, hqA, dpq⟩ := t2_separation hpq
  refine ⟨Ef₁ ∩ Ef₂, Et₁ ∩ Et₂, Sp₁ ∩ Ap, Sq₁ ∩ Aq,
    hEf₁.inter hEf₂, hEt₁.inter hEt₂, hSp₁.inter hAp, hSq₁.inter hAq,
    ⟨hf₁, hf₂⟩, ⟨ht₁, ht₂⟩, ⟨hp₁, hpA⟩, ⟨hq₁, hqA⟩,
    dft₁.mono inter_subset_left inter_subset_left,
    dpq.mono inter_subset_right inter_subset_right,
    dpf₁.mono inter_subset_left inter_subset_left,
    dpt₁.mono inter_subset_left inter_subset_left,
    dqf₁.mono inter_subset_left inter_subset_right,
    dqt₁.mono inter_subset_left inter_subset_right⟩

private theorem t2_sep_base_cork (p : TelophaseBase) (i₀ : TelophaseBase ⊕ ℝ) (k₀ : ℤ)
    (w₀ : Niemytzki) :
    ∃ U V : Set HewittTelophase, IsOpen U ∧ IsOpen V ∧
      base starAttach p ∈ U ∧ (⟨.cork i₀ k₀ w₀⟩ : HewittTelophase) ∈ V ∧ Disjoint U V := by
  classical
  obtain ⟨Ef, Et, S₀, hEf, hEt, hS₀, hf, ht, hp₀, dft, dsf, dst⟩ :=
    exists_three_disjoint_corkscrew (.point k₀ w₀) (fun h ↦ by cases h) (fun h ↦ by cases h)
  let T (i : TelophaseBase ⊕ ℝ) (c : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
    if i = i₀ then (if c then Et else Ef) else starEndTail c
  let S₂ (i : TelophaseBase ⊕ ℝ) : Set BernsteinNiemytzkiCorkscrew.Space :=
    if i = i₀ then S₀ else ∅
  have hT_tip (i : TelophaseBase ⊕ ℝ) (c d : Bool) : tip d ∈ T i c ↔ d = c := by
    dsimp only [T]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]
      cases c <;> cases d <;> simp [hf, ht, dft.notMem_of_mem_left hf, dft.notMem_of_mem_right ht]
    · simp only [hi, ↓reduceIte]
      exact tip_mem_starEndTail_iff c d
  have hS₂_tip (i : TelophaseBase ⊕ ℝ) (c : Bool) : tip c ∉ S₂ i := by
    dsimp only [S₂]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]
      cases c
      · exact dsf.notMem_of_mem_right hf
      · exact dst.notMem_of_mem_right ht
    · simp [hi]
  have hTo (i : TelophaseBase ⊕ ℝ) (c : Bool) : IsOpen (T i c) := by
    dsimp only [T]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]; cases c <;> assumption
    · simp only [hi, ↓reduceIte]; exact isOpen_starEndTail c
  refine ⟨grow starAttach univ (fun _ ↦ ∅) T, grow starAttach ∅ S₂ T,
    isOpen_grow (fun _ _ h ↦ h) hT_tip isOpen_univ (fun _ ↦ isOpen_empty) hTo,
    isOpen_grow hS₂_tip hT_tip isOpen_empty
      (fun i ↦ by dsimp only [S₂]; split_ifs <;> first | exact hS₀ | exact isOpen_empty) hTo,
    Reached.baseSeed p (mem_univ _), Reached.corkSeed i₀ k₀ w₀ (by simp [S₂, hp₀]), ?_⟩
  refine disjoint_grow disjoint_bot_right (fun _ ↦ disjoint_bot_left)
    (fun _ _ ↦ disjoint_bot_left) (fun i c ↦ ?_) (fun i ↦ ?_)
  · dsimp only [S₂, T]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]; cases c <;> assumption
    · simp [hi]
  · dsimp only [T]
    by_cases hi : i = i₀
    · simp only [hi, ↓reduceIte]; exact dft
    · simp only [hi, ↓reduceIte]; exact disjoint_starEndTail

private theorem t2_separation_of_ne_origin (b : Bool) {x y : HewittTelophase}
    (hx : x ≠ base starAttach (.origin (!b))) (hy : y ≠ base starAttach (.origin (!b)))
    (hxy : x ≠ y) :
    ∃ U V : Set HewittTelophase, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  classical
  rcases x with ⟨rx⟩
  rcases y with ⟨ry⟩
  cases rx with
  | base p₁ =>
    cases ry with
    | base p₂ =>
      have hp₁ : p₁ ≠ .origin (!b) := fun h ↦ hx (congrArg (base starAttach) h)
      have hp₂ : p₂ ≠ .origin (!b) := fun h ↦ hy (congrArg (base starAttach) h)
      have hne : p₁ ≠ p₂ := fun h ↦ hxy (congrArg (base starAttach) h)
      obtain ⟨U₀, V₀, hU₀, hV₀, h1, h2, hUV⟩ :=
        exists_disjoint_open_of_ne_origin b hp₁ hp₂ hne
      refine ⟨grow starAttach U₀ (fun _ ↦ ∅) (fun _ ↦ starEndTail),
        grow starAttach V₀ (fun _ ↦ ∅) (fun _ ↦ starEndTail),
        isOpen_grow (fun _ _ h ↦ h) (fun _ c d ↦ tip_mem_starEndTail_iff c d) hU₀
          (fun _ ↦ isOpen_empty) (fun _ c ↦ isOpen_starEndTail c),
        isOpen_grow (fun _ _ h ↦ h) (fun _ c d ↦ tip_mem_starEndTail_iff c d) hV₀
          (fun _ ↦ isOpen_empty) (fun _ c ↦ isOpen_starEndTail c),
        Reached.baseSeed p₁ h1, Reached.baseSeed p₂ h2,
        disjoint_grow hUV (fun _ ↦ disjoint_bot_left) (fun _ _ ↦ disjoint_bot_left)
          (fun _ _ ↦ disjoint_bot_left) (fun _ ↦ disjoint_starEndTail)⟩
    | cork i₂ k₂ w₂ => exact t2_sep_base_cork p₁ i₂ k₂ w₂
  | cork i₁ k₁ w₁ =>
    cases ry with
    | base p₂ =>
      obtain ⟨U, V, hU, hV, hp, hc, hdisj⟩ := t2_sep_base_cork p₂ i₁ k₁ w₁
      exact ⟨V, U, hV, hU, hc, hp, hdisj.symm⟩
    | cork i₂ k₂ w₂ =>
      by_cases hi : i₁ = i₂
      · subst hi
        have hne : (DoubleJones.Space.point k₁ w₁ : BernsteinNiemytzkiCorkscrew.Space) ≠
            .point k₂ w₂ := fun h ↦ hxy (by cases h; rfl)
        obtain ⟨Ef, Et, S₁₀, S₂₀, hEf, hEt, hS₁₀, hS₂₀, hf, ht, hp₁, hp₂,
          dft, d12, d1f, d1t, d2f, d2t⟩ :=
          exists_four_disjoint_corkscrew (.point k₁ w₁) (.point k₂ w₂) hne
            (fun h ↦ by cases h) (fun h ↦ by cases h)
            (fun h ↦ by cases h) (fun h ↦ by cases h)
        let T (i : TelophaseBase ⊕ ℝ) (c : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
          if i = i₁ then (if c then Et else Ef) else starEndTail c
        let S₁ (i : TelophaseBase ⊕ ℝ) : Set BernsteinNiemytzkiCorkscrew.Space :=
          if i = i₁ then S₁₀ else ∅
        let S₂ (i : TelophaseBase ⊕ ℝ) : Set BernsteinNiemytzkiCorkscrew.Space :=
          if i = i₁ then S₂₀ else ∅
        have hT_tip (i : TelophaseBase ⊕ ℝ) (c d : Bool) : tip d ∈ T i c ↔ d = c := by
          dsimp only [T]
          by_cases h : i = i₁
          · simp only [h, ↓reduceIte]
            cases c <;> cases d <;> simp [hf, ht, dft.notMem_of_mem_left hf,
              dft.notMem_of_mem_right ht]
          · simp only [h, ↓reduceIte]
            exact tip_mem_starEndTail_iff c d
        have hS₁_tip (i : TelophaseBase ⊕ ℝ) (c : Bool) : tip c ∉ S₁ i := by
          dsimp only [S₁]
          by_cases h : i = i₁
          · simp only [h, ↓reduceIte]
            cases c
            · exact d1f.notMem_of_mem_right hf
            · exact d1t.notMem_of_mem_right ht
          · simp [h]
        have hS₂_tip (i : TelophaseBase ⊕ ℝ) (c : Bool) : tip c ∉ S₂ i := by
          dsimp only [S₂]
          by_cases h : i = i₁
          · simp only [h, ↓reduceIte]
            cases c
            · exact d2f.notMem_of_mem_right hf
            · exact d2t.notMem_of_mem_right ht
          · simp [h]
        have hTo (i : TelophaseBase ⊕ ℝ) (c : Bool) : IsOpen (T i c) := by
          dsimp only [T]
          by_cases h : i = i₁
          · simp only [h, ↓reduceIte]; cases c <;> assumption
          · simp only [h, ↓reduceIte]; exact isOpen_starEndTail c
        refine ⟨grow starAttach ∅ S₁ T, grow starAttach ∅ S₂ T,
          isOpen_grow hS₁_tip hT_tip isOpen_empty
            (fun i ↦ by dsimp only [S₁]; split_ifs <;> first | exact hS₁₀ | exact isOpen_empty) hTo,
          isOpen_grow hS₂_tip hT_tip isOpen_empty
            (fun i ↦ by dsimp only [S₂]; split_ifs <;> first | exact hS₂₀ | exact isOpen_empty) hTo,
          Reached.corkSeed i₁ k₁ w₁ (by simp [S₁, hp₁]),
          Reached.corkSeed i₁ k₂ w₂ (by simp [S₂, hp₂]),
          disjoint_grow disjoint_bot_left
            (fun i ↦ by
              dsimp only [S₁, S₂]
              split_ifs <;> first | exact d12 | exact disjoint_bot_left)
            (fun i c ↦ by
              dsimp only [S₁, T]
              by_cases h : i = i₁
              · simp only [h, ↓reduceIte]; cases c <;> assumption
              · simp [h])
            (fun i c ↦ by
              dsimp only [S₂, T]
              by_cases h : i = i₁
              · simp only [h, ↓reduceIte]; cases c <;> assumption
              · simp [h])
            (fun i ↦ by
              dsimp only [T]
              by_cases h : i = i₁
              · simp only [h, ↓reduceIte]; exact dft
              · simp only [h, ↓reduceIte]; exact disjoint_starEndTail)⟩
      · obtain ⟨Ef₁, Et₁, S₁₀, hEf₁, hEt₁, hS₁₀, hf₁, ht₁, hp₁, dft₁, d1f, d1t⟩ :=
          exists_three_disjoint_corkscrew (.point k₁ w₁) (fun h ↦ by cases h) (fun h ↦ by cases h)
        obtain ⟨Ef₂, Et₂, S₂₀, hEf₂, hEt₂, hS₂₀, hf₂, ht₂, hp₂, dft₂, d2f, d2t⟩ :=
          exists_three_disjoint_corkscrew (.point k₂ w₂) (fun h ↦ by cases h) (fun h ↦ by cases h)
        let T (i : TelophaseBase ⊕ ℝ) (c : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
          if i = i₁ then (if c then Et₁ else Ef₁)
          else if i = i₂ then (if c then Et₂ else Ef₂)
          else starEndTail c
        let S₁ (i : TelophaseBase ⊕ ℝ) : Set BernsteinNiemytzkiCorkscrew.Space :=
          if i = i₁ then S₁₀ else ∅
        let S₂ (i : TelophaseBase ⊕ ℝ) : Set BernsteinNiemytzkiCorkscrew.Space :=
          if i = i₂ then S₂₀ else ∅
        have hi21 : i₂ ≠ i₁ := Ne.symm hi
        have hT_tip (i : TelophaseBase ⊕ ℝ) (c d : Bool) : tip d ∈ T i c ↔ d = c := by
          dsimp only [T]
          by_cases h1 : i = i₁
          · subst h1
            simp only [↓reduceIte]
            cases c <;> cases d <;> simp [hf₁, ht₁, dft₁.notMem_of_mem_left hf₁,
              dft₁.notMem_of_mem_right ht₁]
          · by_cases h2 : i = i₂
            · subst h2
              simp only [hi21, ↓reduceIte]
              cases c <;> cases d <;> simp [hf₂, ht₂, dft₂.notMem_of_mem_left hf₂,
                dft₂.notMem_of_mem_right ht₂]
            · simp only [h1, h2, ↓reduceIte]
              exact tip_mem_starEndTail_iff c d
        have hS₁_tip (i : TelophaseBase ⊕ ℝ) (c : Bool) : tip c ∉ S₁ i := by
          dsimp only [S₁]
          by_cases h1 : i = i₁
          · subst h1
            simp only [↓reduceIte]
            cases c
            · exact d1f.notMem_of_mem_right hf₁
            · exact d1t.notMem_of_mem_right ht₁
          · simp [h1]
        have hS₂_tip (i : TelophaseBase ⊕ ℝ) (c : Bool) : tip c ∉ S₂ i := by
          dsimp only [S₂]
          by_cases h2 : i = i₂
          · subst h2
            simp only [↓reduceIte]
            cases c
            · exact d2f.notMem_of_mem_right hf₂
            · exact d2t.notMem_of_mem_right ht₂
          · simp [h2]
        have hTo (i : TelophaseBase ⊕ ℝ) (c : Bool) : IsOpen (T i c) := by
          dsimp only [T]
          by_cases h1 : i = i₁
          · subst h1; simp only [↓reduceIte]; cases c <;> assumption
          · by_cases h2 : i = i₂
            · subst h2; simp only [hi21, ↓reduceIte]; cases c <;> assumption
            · simp only [h1, h2, ↓reduceIte]; exact isOpen_starEndTail c
        refine ⟨grow starAttach ∅ S₁ T, grow starAttach ∅ S₂ T,
          isOpen_grow hS₁_tip hT_tip isOpen_empty
            (fun i ↦ by dsimp only [S₁]; split_ifs <;> first | exact hS₁₀ | exact isOpen_empty) hTo,
          isOpen_grow hS₂_tip hT_tip isOpen_empty
            (fun i ↦ by dsimp only [S₂]; split_ifs <;> first | exact hS₂₀ | exact isOpen_empty) hTo,
          Reached.corkSeed i₁ k₁ w₁ (by simp [S₁, hp₁]),
          Reached.corkSeed i₂ k₂ w₂ (by simp [S₂, hp₂]),
          disjoint_grow disjoint_bot_left
            (fun i ↦ by
              dsimp only [S₁, S₂]
              by_cases h1 : i = i₁
              · subst h1; simp [hi]
              · simp [h1])
            (fun i c ↦ by
              dsimp only [S₁, T]
              by_cases h1 : i = i₁
              · subst h1; simp only [↓reduceIte]; cases c <;> assumption
              · simp [h1])
            (fun i c ↦ by
              dsimp only [S₂, T]
              by_cases h2 : i = i₂
              · subst h2; simp only [hi21, ↓reduceIte]; cases c <;> assumption
              · simp [h2])
            (fun i ↦ by
              dsimp only [T]
              by_cases h1 : i = i₁
              · subst h1; simp only [↓reduceIte]; exact dft₁
              · by_cases h2 : i = i₂
                · subst h2; simp only [hi21, ↓reduceIte]; exact dft₂
                · simp only [h1, h2, ↓reduceIte]; exact disjoint_starEndTail)⟩

/-- Removing either origin from `HewittTelophase` leaves a Hausdorff open subspace. -/
private theorem t2Space_compl_origin (b : Bool) :
    T2Space {x : HewittTelophase // x ≠ base starAttach (.origin (!b))} := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    t2_separation_of_ne_origin b x.property y.property (fun h ↦ hxy (Subtype.ext h))
  exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
    hU.preimage continuous_subtype_val, hV.preimage continuous_subtype_val,
    hxU, hyV, hUV.preimage Subtype.val⟩

/-- `HewittTelophase` is locally arc connected: the complements of the two origins are open
Hausdorff locally path connected (hence locally arc connected) subspaces covering the space. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace HewittTelophase := by
  refine ⟨fun x U hU hxU ↦ ?_⟩
  have hcover : x ≠ base starAttach (.origin true) ∨ x ≠ base starAttach (.origin false) := by
    by_cases h : x = base starAttach (.origin true)
    · right
      rw [h]
      intro hEq
      have := base_injective hEq
      cases this
    · exact Or.inl h
  have hopen_lac (b : Bool) (hxb : x ≠ base starAttach (.origin (!b))) :
      ∃ V : Set HewittTelophase, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ArcConnectedSpace V := by
    let S : Set HewittTelophase := {z | z ≠ base starAttach (.origin (!b))}
    have hS_open : IsOpen S := isOpen_compl_singleton
    let _ : T2Space S := t2Space_compl_origin b
    let _ : LocallyPathConnectedSpace S :=
      hS_open.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
    let _ : LocallyArcConnectedSpace S := locallyArcConnectedSpace_of_t2_locallyPathConnected
    obtain ⟨V', hV'_open, hxV', hV'U, hV'_arc⟩ :=
      LocallyArcConnectedSpace.exists_open (⟨x, hxb⟩ : S) (Subtype.val ⁻¹' U)
        (hU.preimage continuous_subtype_val) hxU
    have hval_open : IsOpenEmbedding (Subtype.val : S → HewittTelophase) :=
      hS_open.isOpenEmbedding_subtypeVal
    refine ⟨Subtype.val '' V', hval_open.isOpenMap _ hV'_open, ⟨⟨x, hxb⟩, hxV', rfl⟩,
      fun _ ⟨z, hz, heq⟩ ↦ heq ▸ hV'U hz, ⟨fun a b hab ↦ ?_⟩⟩
    obtain ⟨za, hza, haeq⟩ := a.property
    obtain ⟨zb, hzb, hbeq⟩ := b.property
    have hzne : (⟨za, hza⟩ : V') ≠ ⟨zb, hzb⟩ := fun h ↦
      hab (Subtype.ext (haeq.symm.trans ((congrArg (fun u : V' ↦ u.val.val) h).trans hbeq)))
    obtain ⟨p, hp⟩ := hV'_arc.exists_injective_path ⟨za, hza⟩ ⟨zb, hzb⟩ hzne
    refine ⟨{
      toFun := fun t ↦ ⟨(p t).val.val, ⟨(p t).val, (p t).property, rfl⟩⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (continuous_subtype_val.comp p.continuous)).subtype_mk _
      source' := Subtype.ext (by simp [haeq])
      target' := Subtype.ext (by simp [hbeq]) },
      fun s t h ↦ hp (Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : (Subtype.val '' V' : Set HewittTelophase) → HewittTelophase) h)))⟩
  rcases hcover with h | h
  · exact hopen_lac false h
  · exact hopen_lac true h

/-! ### Failure of arc connectedness between the two origins -/

private def starTailGrow (V : Set TelophaseBase) : Set HewittTelophase :=
  grow starAttach V (fun _ ↦ ∅) (fun _ ↦ starEndTail)

private theorem isOpen_starTailGrow {V : Set TelophaseBase} (hV : IsOpen V) :
    IsOpen (starTailGrow V) :=
  isOpen_grow (fun _ _ h ↦ h) (fun _ b c ↦ tip_mem_starEndTail_iff b c) hV
    (fun _ ↦ isOpen_empty) (fun _ b ↦ isOpen_starEndTail b)

private theorem mem_starTailGrow_iff {V : Set TelophaseBase} {x : HewittTelophase} :
    x ∈ starTailGrow V ↔ ∃ b ∈ V, x ∈ starTailGrow {b} := by
  constructor
  · intro hx
    change Reached starAttach V (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at hx
    induction hx with
    | baseSeed b hb => exact ⟨b, hb, Reached.baseSeed b rfl⟩
    | corkSeed _ _ _ h => exact False.elim h
    | child i k y c _ ht ih =>
      obtain ⟨b, hb, hrb⟩ := ih
      exact ⟨b, hb, Reached.child i k y c hrb ht⟩
  · rintro ⟨b, hb, hrb⟩
    exact grow_mono (singleton_subset_iff.mpr hb) (fun _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl) hrb

private theorem eq_of_mem_starTailGrow_singleton {b₁ b₂ : TelophaseBase} {x : HewittTelophase}
    (h₁ : x ∈ starTailGrow {b₁}) (h₂ : x ∈ starTailGrow {b₂}) : b₁ = b₂ := by
  change Reached starAttach {b₁} (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at h₁
  induction h₁ with
  | baseSeed b hb =>
    have hb₁ : b = b₁ := hb
    cases (show Reached starAttach {b₂} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        (base starAttach b) from h₂) with
    | baseSeed _ hb₂ => exact hb₁.symm.trans hb₂
  | corkSeed _ _ _ h => exact False.elim h
  | child i k y c₁ _ ht₁ ih =>
    cases (show Reached starAttach {b₂} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        ⟨.cork i k y⟩ from h₂) with
    | corkSeed _ _ _ h => exact False.elim h
    | child _ _ _ c₂ hp₂ ht₂ =>
      have hc : c₁ = c₂ := by
        cases c₁ <;> cases c₂
        · rfl
        · exact False.elim (disjoint_left.mp disjoint_starEndTail ht₁ ht₂)
        · exact False.elim (disjoint_left.mp disjoint_starEndTail ht₂ ht₁)
        · rfl
      subst hc
      exact ih hp₂

/-- No corkscrew end is attached to either origin, so `starTailGrow {origin b}` is a singleton. -/
private theorem starTailGrow_origin_eq_singleton (b : Bool) :
    starTailGrow {origin b} = {base starAttach (origin b)} := by
  ext x
  constructor
  · intro hx
    change Reached starAttach {origin b} (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at hx
    induction hx with
    | baseSeed p hp =>
      have : p = origin b := hp
      exact congrArg (base starAttach) this
    | corkSeed _ _ _ h => exact False.elim h
    | child i k y c _ _ ih =>
      exfalso
      cases c
      · have hEq : anchorBase = origin b := base_injective ih
        cases hEq
      · have hEq : (starEnum i).val = .base (origin b) := congrArg Condensed.toRaw ih
        cases b
        · exact (starEnum i).property.1 hEq
        · exact (starEnum i).property.2.1 hEq
  · rintro rfl
    exact Reached.baseSeed (origin b) rfl

/-- For any base point `b₀ ≠ anchorBase`, removing `base starAttach b₀` from `starTailGrow {b₀}`
leaves an open set in `HewittTelophase`. -/
private theorem isOpen_starTailGrow_singleton_sdiff {b₀ : TelophaseBase}
    (hb₀ : b₀ ≠ anchorBase) :
    IsOpen (starTailGrow {b₀} \ {base starAttach b₀}) := by
  classical
  let S : Set HewittTelophase := starTailGrow {b₀} \ {base starAttach b₀}
  refine isOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · have hpre : base starAttach ⁻¹' S = ∅ := by
      ext b
      simp only [S, preimage_sdiff, starTailGrow, preimage_base_grow, Set.mem_sdiff,
        mem_singleton_iff, mem_preimage, base_injective.eq_iff, and_not_self, mem_empty_iff_false]
    rw [hpre]
    exact isOpen_empty
  · have hanchor_not : anchor starAttach i false ∉ starTailGrow {b₀} := by
      intro hmem
      have : anchorBase ∈ base starAttach ⁻¹' starTailGrow {b₀} := hmem
      dsimp only [starTailGrow] at this
      rw [preimage_base_grow] at this
      exact hb₀ this.symm
    have hpre_grow : copy starAttach i ⁻¹' starTailGrow {b₀} =
        if anchor starAttach i true ∈ starTailGrow {b₀} then starEndTail true else ∅ := by
      dsimp only [starTailGrow]
      rw [preimage_copy_grow (S := fun _ ↦ ∅) (fun _ _ h ↦ h)
        (fun _ b c ↦ tip_mem_starEndTail_iff b c)]
      ext t
      simp only [empty_union, mem_iUnion]
      constructor
      · rintro ⟨b, hb, ht⟩
        cases b
        · exact (hanchor_not hb).elim
        · simpa [hb] using ht
      · intro ht
        by_cases hpos : anchor starAttach i true ∈
            grow starAttach {b₀} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        · simp only [hpos, ↓reduceIte] at ht
          exact ⟨true, hpos, ht⟩
        · simp only [hpos, ↓reduceIte] at ht
          exact ht.elim
    have hpre_pt : copy starAttach i ⁻¹' {base starAttach b₀} =
        if anchor starAttach i true = base starAttach b₀ then
          ({DoubleJones.Space.pos} : Set BernsteinNiemytzkiCorkscrew.Space)
        else ∅ := by
      ext t
      cases t with
      | neg =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · exact ⟨fun hEq ↦ (hb₀ (base_injective hEq).symm).elim, fun h ↦ by cases h⟩
        · exact ⟨fun hEq ↦ (hb₀ (base_injective hEq).symm).elim, False.elim⟩
      | pos =>
        change anchor starAttach i true = base starAttach b₀ ↔ _
        split_ifs with hEq <;> simp [hEq]
      | point k y =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · constructor
          · intro hEq; have := congrArg Condensed.toRaw hEq; cases this
          · intro h; cases h
        · constructor
          · intro hEq; have := congrArg Condensed.toRaw hEq; cases this
          · exact False.elim
    rw [preimage_sdiff, hpre_grow, hpre_pt]
    split_ifs
    · exact (isOpen_starEndTail true).sdiff isClosed_singleton
    · exact (isOpen_starEndTail true).sdiff isClosed_empty
    · exact isOpen_empty.sdiff isClosed_singleton
    · exact isOpen_empty.sdiff isClosed_empty

/-- Cut-point lemma inside the half-open neighbourhood `W_b = starTailGrow U_b`: any continuous
path staying in `W_b` from `base (origin b)` to a point with root coordinate `> s` (`0 < s < 1/2`)
must hit `base (pos s)`. -/
private theorem exists_hit_pos_of_origin_to_gt (b : Bool)
    {γ : unitInterval → HewittTelophase} (hγ_cont : Continuous γ)
    {a c : unitInterval} (hac : a ≤ c)
    (hγ_in : ∀ t ∈ Icc a c,
      γ t ∈ starTailGrow {y : TelophaseBase | (proj y : ℝ) < 1 / 2 ∧ y ≠ origin (!b)})
    {s : Ioc (0 : ℝ) 1} (hs_lt : s.val < 1 / 2)
    {p₁ p₂ : TelophaseBase}
    (hp₁_reach : γ a ∈ starTailGrow {p₁}) (hp₂_reach : γ c ∈ starTailGrow {p₂})
    (hcross : ((proj p₁ : ℝ) < s.val ∧ s.val < (proj p₂ : ℝ)) ∨
      (s.val < (proj p₁ : ℝ) ∧ (proj p₂ : ℝ) < s.val)) :
    ∃ t ∈ Ioo a c, γ t = base starAttach (pos s) := by
  let U_b : Set TelophaseBase := {y | (proj y : ℝ) < 1 / 2 ∧ y ≠ origin (!b)}
  let L : Set TelophaseBase := {y | (proj y : ℝ) < s.val ∧ y ≠ origin (!b)}
  let R : Set TelophaseBase := {y | s.val < (proj y : ℝ) ∧ (proj y : ℝ) < 1 / 2}
  have hL_open : IsOpen L :=
    (isOpen_lt (continuous_subtype_val.comp continuous_proj) continuous_const).inter
      isOpen_compl_singleton
  have hR_open : IsOpen R :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_proj)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_proj) continuous_const)
  have hs_ne_anchor : pos s ≠ anchorBase := fun hEq ↦ by
    have : s.val = 1 := congrArg Subtype.val (pos.inj hEq)
    linarith
  let O_L : Set HewittTelophase := starTailGrow L
  let O_R : Set HewittTelophase := starTailGrow R
  let O_C : Set HewittTelophase := starTailGrow {pos s} \ {base starAttach (pos s)}
  have hOL_open : IsOpen O_L := isOpen_starTailGrow hL_open
  have hOR_open : IsOpen O_R := isOpen_starTailGrow hR_open
  have hOC_open : IsOpen O_C := isOpen_starTailGrow_singleton_sdiff hs_ne_anchor
  by_contra hno
  push Not at hno
  have hp₁U : p₁ ∈ U_b := by
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp (hγ_in a (left_mem_Icc.mpr hac))
    exact (eq_of_mem_starTailGrow_singleton hp₁_reach hqr) ▸ hqU
  have hp₂U : p₂ ∈ U_b := by
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp (hγ_in c (right_mem_Icc.mpr hac))
    exact (eq_of_mem_starTailGrow_singleton hp₂_reach hqr) ▸ hqU
  have hne_all : ∀ t ∈ Icc a c, γ t ≠ base starAttach (pos s) := by
    intro t ht hEq
    have hta : t ≠ a := by
      intro h; subst h
      have heq := eq_of_mem_starTailGrow_singleton hp₁_reach (hEq ▸ Reached.baseSeed _ rfl)
      have : (proj p₁ : ℝ) = s.val := by simp [heq, proj]
      rcases hcross with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have htc : t ≠ c := by
      intro h; subst h
      have heq := eq_of_mem_starTailGrow_singleton hp₂_reach (hEq ▸ Reached.baseSeed _ rfl)
      have : (proj p₂ : ℝ) = s.val := by simp [heq, proj]
      rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact hno t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htc⟩ hEq
  have hpart : ∀ t ∈ Icc a c, γ t ∈ O_L ∨ γ t ∈ O_R ∪ O_C := by
    intro t ht
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp (hγ_in t ht)
    rcases lt_trichotomy (proj q : ℝ) s.val with hlt | heq | hgt
    · exact Or.inl (mem_starTailGrow_iff.mpr ⟨q, ⟨hlt, hqU.2⟩, hqr⟩)
    · right; right
      have hq_eq : q = pos s := by
        cases q with
        | origin _ => exact (s.property.1.ne heq).elim
        | pos u => exact congrArg pos (Subtype.ext heq)
      exact ⟨hq_eq ▸ hqr, hne_all t ht⟩
    · exact Or.inr (Or.inl (mem_starTailGrow_iff.mpr ⟨q, ⟨hgt, hqU.1⟩, hqr⟩))
  have hdisj : Disjoint (γ ⁻¹' O_L) (γ ⁻¹' (O_R ∪ O_C)) := by
    rw [Set.disjoint_left]
    intro t htL htRC
    obtain ⟨q₁, hq₁, hr₁⟩ := mem_starTailGrow_iff.mp htL
    rcases htRC with htR | htC
    · obtain ⟨q₂, hq₂, hr₂⟩ := mem_starTailGrow_iff.mp htR
      have heq := eq_of_mem_starTailGrow_singleton hr₁ hr₂
      subst heq
      linarith [hq₁.1, hq₂.1]
    · have heq := eq_of_mem_starTailGrow_singleton hr₁ htC.1
      subst heq
      exact lt_irrefl s.val hq₁.1
  have hne1 : (Icc a c ∩ γ ⁻¹' O_L).Nonempty := by
    rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨a, left_mem_Icc.mpr hac, mem_starTailGrow_iff.mpr ⟨p₁, ⟨h1, hp₁U.2⟩, hp₁_reach⟩⟩
    · exact ⟨c, right_mem_Icc.mpr hac, mem_starTailGrow_iff.mpr ⟨p₂, ⟨h2, hp₂U.2⟩, hp₂_reach⟩⟩
  have hne2 : (Icc a c ∩ γ ⁻¹' (O_R ∪ O_C)).Nonempty := by
    rcases hcross with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨c, right_mem_Icc.mpr hac,
        Or.inl (mem_starTailGrow_iff.mpr ⟨p₂, ⟨h2, hp₂U.1⟩, hp₂_reach⟩)⟩
    · exact ⟨a, left_mem_Icc.mpr hac,
        Or.inl (mem_starTailGrow_iff.mpr ⟨p₁, ⟨h1, hp₁U.1⟩, hp₁_reach⟩)⟩
  obtain ⟨t, -, ht1, ht2⟩ := isPreconnected_Icc (a := a) (b := c)
    (γ ⁻¹' O_L) (γ ⁻¹' (O_R ∪ O_C))
    (hOL_open.preimage hγ_cont) ((hOR_open.union hOC_open).preimage hγ_cont)
    (fun t ht ↦ hpart t ht) hne1 hne2
  exact hdisj.le_bot ⟨ht1, ht2⟩

/-- `HewittTelophase` is not arc connected: no injective path joins `base (origin false)` to
`base (origin true)`. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace HewittTelophase := by
  intro hArc
  have hne : base starAttach (.origin false) ≠ base starAttach (.origin true) := fun h ↦ by
    have := base_injective h
    cases this
  obtain ⟨γ, hγ_inj⟩ := hArc.exists_injective_path _ _ hne
  let U_f : Set TelophaseBase := {y | (proj y : ℝ) < 1 / 2 ∧ y ≠ origin true}
  let U_t : Set TelophaseBase := {y | (proj y : ℝ) < 1 / 2 ∧ y ≠ origin false}
  have hUf_open : IsOpen U_f :=
    (isOpen_lt (continuous_subtype_val.comp continuous_proj) continuous_const).inter
      isOpen_compl_singleton
  have hUt_open : IsOpen U_t :=
    (isOpen_lt (continuous_subtype_val.comp continuous_proj) continuous_const).inter
      isOpen_compl_singleton
  let W_f : Set HewittTelophase := starTailGrow U_f
  let W_t : Set HewittTelophase := starTailGrow U_t
  have h0Wf : (0 : unitInterval) ∈ γ ⁻¹' W_f := by
    rw [mem_preimage, γ.source]
    exact Reached.baseSeed (origin false) ⟨by norm_num [proj], fun h ↦ by cases h⟩
  have h1Wt : (1 : unitInterval) ∈ γ ⁻¹' W_t := by
    rw [mem_preimage, γ.target]
    exact Reached.baseSeed (origin true) ⟨by norm_num [proj], fun h ↦ by cases h⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp
    ((isOpen_starTailGrow hUf_open).preimage γ.continuous) 0 h0Wf
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp
    ((isOpen_starTailGrow hUt_open).preimage γ.continuous) 1 h1Wt
  let d₁ : ℝ := min (ε₁ / 2) (1 / 4)
  let d₂ : ℝ := min (ε₂ / 2) (1 / 4)
  have hd₁_pos : 0 < d₁ := lt_min (half_pos hε₁) (by norm_num)
  have hd₂_pos : 0 < d₂ := lt_min (half_pos hε₂) (by norm_num)
  have hd₁_le : d₁ ≤ 1 / 4 := min_le_right _ _
  have hd₂_le : d₂ ≤ 1 / 4 := min_le_right _ _
  let t₁ : unitInterval := ⟨d₁, hd₁_pos.le, by linarith⟩
  let t₂ : unitInterval := ⟨1 - d₂, by linarith, by linarith⟩
  have hIcc₁ : ∀ t ∈ Icc (0 : unitInterval) t₁, γ t ∈ W_f := by
    intro t ht
    apply hball₁
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt ht.2 ((min_le_left _ _).trans_lt (half_lt_self hε₁))
  have hIcc₂ : ∀ t ∈ Icc t₂ (1 : unitInterval), γ t ∈ W_t := by
    intro t ht
    apply hball₂
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    have hle : -((t : ℝ) - 1) ≤ d₂ := by linarith [show 1 - d₂ ≤ (t : ℝ) from ht.1]
    exact lt_of_le_of_lt hle ((min_le_left _ _).trans_lt (half_lt_self hε₂))
  obtain ⟨p₁, hp₁U, hp₁r⟩ := mem_starTailGrow_iff.mp (hIcc₁ t₁ (right_mem_Icc.mpr t₁.property.1))
  obtain ⟨p₂, hp₂U, hp₂r⟩ := mem_starTailGrow_iff.mp (hIcc₂ t₂ (left_mem_Icc.mpr t₂.property.2))
  have hp₁_pos : 0 < (proj p₁ : ℝ) := by
    cases p₁ with
    | origin c =>
      cases c
      · rw [starTailGrow_origin_eq_singleton false] at hp₁r
        have ht₁0 : t₁ = 0 := hγ_inj (hp₁r.trans γ.source.symm)
        exact (hd₁_pos.ne' (congrArg Subtype.val ht₁0)).elim
      · exact (hp₁U.2 rfl).elim
    | pos u => exact u.property.1
  have hp₂_pos : 0 < (proj p₂ : ℝ) := by
    cases p₂ with
    | origin c =>
      cases c
      · exact (hp₂U.2 rfl).elim
      · rw [starTailGrow_origin_eq_singleton true] at hp₂r
        have ht₂1 : t₂ = 1 := hγ_inj (hp₂r.trans γ.target.symm)
        have hval : 1 - d₂ = 1 := congrArg Subtype.val ht₂1
        linarith
    | pos u => exact u.property.1
  let sval : ℝ := min (proj p₁ : ℝ) (proj p₂ : ℝ) / 2
  have hs_pos : 0 < sval := half_pos (lt_min hp₁_pos hp₂_pos)
  have hs_lt₁ : sval < (proj p₁ : ℝ) :=
    lt_of_lt_of_le (half_lt_self (lt_min hp₁_pos hp₂_pos)) (min_le_left _ _)
  have hs_lt₂ : sval < (proj p₂ : ℝ) :=
    lt_of_lt_of_le (half_lt_self (lt_min hp₁_pos hp₂_pos)) (min_le_right _ _)
  have hs_half : sval < 1 / 2 := hs_lt₁.trans hp₁U.1
  let s : Ioc (0 : ℝ) 1 := ⟨sval, hs_pos, by linarith⟩
  have h0r : γ 0 ∈ starTailGrow {origin false} := by
    rw [γ.source]
    exact Reached.baseSeed _ rfl
  have h1r : γ 1 ∈ starTailGrow {origin true} := by
    rw [γ.target]
    exact Reached.baseSeed _ rfl
  obtain ⟨a₁, ha₁, hγ₁⟩ := exists_hit_pos_of_origin_to_gt false γ.continuous t₁.property.1
    hIcc₁ (s := s) hs_half (p₁ := origin false) (p₂ := p₁) h0r hp₁r
    (Or.inl ⟨by simpa [proj] using hs_pos, hs_lt₁⟩)
  obtain ⟨a₂, ha₂, hγ₂⟩ := exists_hit_pos_of_origin_to_gt true γ.continuous t₂.property.2
    hIcc₂ (s := s) hs_half (p₁ := p₂) (p₂ := origin true) hp₂r h1r
    (Or.inr ⟨hs_lt₂, by simpa [proj] using hs_pos⟩)
  have ha_lt : a₁ < a₂ := by
    have ht12 : t₁ < t₂ := Subtype.mk_lt_mk.mpr (by linarith)
    exact (ha₁.2.trans ht12).trans ha₂.1
  exact ha_lt.ne (hγ_inj (hγ₁.trans hγ₂.symm))

end HewittTelophase

end TopologyByExample
