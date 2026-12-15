/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.TopologyByExample.Theorems.StationaryGraphFrame

/-!
# Stationary colour classes on a successor cardinal

Ulam's matrix partitions the ordinals of a prescribed cofinality into stationary sets.
Below any one index, the first member of a short enumeration bounding a point is
locally constant from the left at the represented levels.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public noncomputable section
open Set Ordinal Cardinal Order
namespace TopologyByExample.StationaryOrdinal

/-- The regular cardinal immediately above the continuum. -/
abbrev width := succ continuum.{0}
/-- The successor of the prescribed cofinality. -/
abbrev height := succ width
/-- The well-ordered set of levels below the initial ordinal of the height cardinal. -/
abbrev Index := height.ord.ToType
/-- The index type of the columns in Ulam’s matrix. -/
abbrev Column := width.ord.ToType

private theorem width_reg : width.IsRegular := isRegular_succ aleph0_le_continuum
private theorem height_reg : height.IsRegular := isRegular_succ width_reg.aleph0_le

instance : Nonempty Index := Cardinal.nonempty_ord_toType height_reg.ne_zero

private theorem cof_index : Order.cof Index = height :=
  (Ordinal.cof_toType _).trans height_reg.cof_ord
private theorem mk_index : #Index = height := by simp [Index]
private theorem mk_column : #Column = width := by simp [Column]
private theorem big : ℵ₀ < Order.cof Index := by
  rw [cof_index]
  exact width_reg.aleph0_le.trans_lt (lt_succ _)

instance : IsRegularCardinalOrder Index where
  type_lt_le_ord_cof := by rw [cof_index, Ordinal.type_toType]

private theorem below_size (b : Index) : #(Iio b) ≤ width := by
  have h := Cardinal.mk_Iio_lt b (by rw [mk_index, Ordinal.type_toType])
  rw [mk_index] at h
  exact lt_succ_iff.mp h

/-- Ordinals of the prescribed cofinality below its successor cardinal. -/
def levels : Set Index := {x | Order.cof (Iio x) = width}

private theorem stationary_levels : IsStationary levels := by
  classical
  intro C hC
  have ht : width.ord < typeLT Index := by
    rw [Ordinal.type_toType]
    exact ord_strictMono (lt_succ _)
  let x : Index := Ordinal.enum (α := Index) (· < ·) ⟨width.ord, ht⟩
  have hx : Order.cof (Iio x) = width := by
    rw [Order.cof_Iio, Ordinal.typein_enum, width_reg.cof_ord]
  let f := Subtype.val ∘ Order.enum C hC.isCofinal
  have hf := hC.isNormal_enum
  have hn : Nonempty (Iio x) := by
    by_contra! he
    have : IsEmpty (Iio x) := he
    have hzero : Order.cof (Iio x) = 0 := by simp
    exact width_reg.aleph0_le.not_gt (by rw [← hx, hzero]; exact aleph0_pos)
  have hsup : IsLUB (Iio x) x := by
    refine ⟨fun a ha ↦ ha.le, fun a ha ↦ le_of_not_gt fun hax ↦ ?_⟩
    have top : IsTop (⟨a, hax⟩ : Iio x) := fun z ↦ ha z.property
    have hc : Order.cof (Iio x) = 1 := Order.cof_eq_one_iff.mpr ⟨_, top⟩
    exact width_reg.aleph0_le.not_gt (by rw [← hx, hc]; exact one_lt_aleph0)
  let g : Iio x → Iio (f x) := fun z ↦ ⟨f z, hf.strictMono z.property⟩
  have hg : StrictMono g := fun _ _ h ↦ hf.strictMono h
  have hcof : IsCofinal (range g) := by
    intro z
    obtain ⟨_, ⟨a, ha, rfl⟩, hz, _⟩ :=
      (hf.leftOrdContinuous (Set.nonempty_coe_sort.mp hn) hsup).exists_between z.property
    exact ⟨g ⟨a, ha⟩, mem_range_self _, hz.le⟩
  exact ⟨f x, (Order.cof_congr_of_strictMono hg hcof).symm.trans hx,
    (Order.enum C hC.isCofinal x).property⟩


private instance : NoMaxOrder Index where
  exists_gt a := by
    by_contra! h
    have hc : Order.cof Index = 1 := Order.cof_eq_one_iff.mpr ⟨a, h⟩
    exact (big.trans_le (by rw [hc]; exact one_le_aleph0)).false

private def code (b : Index) : Iio b ↪ Column :=
  ((Cardinal.le_def _ _).mp ((below_size b).trans_eq mk_column.symm)).some

private def cell (a : Index) (i : Column) : Set Index :=
  {b | b ∈ levels ∧ ∃ h : a < b, code b ⟨a, h⟩ = i}

private theorem stationary_column (a : Index) : ∃ i, IsStationary (cell a i) := by
  apply (isStationary_iUnion_iff big.ne' (by
    simpa only [Cardinal.lift_id, mk_column, cof_index] using lt_succ width)).mp
  intro C hC
  obtain ⟨b, hb, hbc, hab⟩ := stationary_levels (hC.inter_Ioi a)
  exact ⟨b, mem_iUnion.mpr ⟨_, hb, hab, rfl⟩, hbc⟩

private theorem disjoint_colors :
    ∃ s : unitInterval → Set Index, (∀ t, IsStationary (s t)) ∧
      (∀ t, s t ⊆ levels) ∧ ∀ t u b, b ∈ s t → b ∈ s u → t = u := by
  classical
  choose i hi using stationary_column
  obtain ⟨j, hj⟩ := Cardinal.infinite_pigeonhole i
    (by rw [mk_index]; exact height_reg.aleph0_le)
    (by rw [mk_index, mk_column, height_reg.cof_ord]; exact lt_succ _)
  have hle : #unitInterval ≤ #(i ⁻¹' {j}) := by
    rw [hj, mk_index, Cardinal.mk_unitInterval]
    exact (le_succ _).trans (le_succ _)
  let e := ((Cardinal.le_def _ _).mp hle).some
  refine ⟨fun t ↦ cell (e t).val j, fun t ↦ ?_, fun _ _ h ↦ h.1, ?_⟩
  · have h : i (e t).val = j := (e t).property
    simpa only [← h] using hi (e t).val
  · rintro t u b ⟨_, h, hh⟩ ⟨_, k, hk⟩
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun v : Iio b ↦ v.val) ((code b).injective (hh.trans hk.symm))

private theorem coloring :
    ∃ f : levels → unitInterval, ∀ t, IsStationary {b | ∃ h : b ∈ levels, f ⟨b, h⟩ = t} := by
  classical
  obtain ⟨s, hs, hsub, hu⟩ := disjoint_colors
  let f (b : levels) : unitInterval := if h : ∃ t, b.val ∈ s t then h.choose else 0
  refine ⟨f, fun t ↦ (hs t).mono fun b hb ↦ ⟨hsub t hb, ?_⟩⟩
  have h : ∃ u, b ∈ s u := ⟨t, hb⟩
  exact (dite_eq_left h).trans (hu _ _ b h.choose_spec hb)

private theorem pressing (f : levels → unitInterval)
    (hf : ∀ t, IsStationary {b | ∃ h : b ∈ levels, f ⟨b, h⟩ = t})
    (t : unitInterval) (cut : levels → Index) (label : levels → ℕ)
    (hc : ∀ x, f x = t → cut x < x.val) :
    ∃ l n, ∀ a : Index, ∃ x : levels,
      a < x.val ∧ f x = t ∧ cut x = l ∧ label x = n := by
  classical
  let part (n : ℕ) : Set Index := {b | ∃ h : b ∈ levels, f ⟨b, h⟩ = t ∧ label ⟨b, h⟩ = n}
  have hp : IsStationary (⋃ n, part n) := (hf t).mono fun b ⟨h, ht⟩ ↦
    mem_iUnion.mpr ⟨_, h, ht, rfl⟩
  obtain ⟨n, hn⟩ := (isStationary_iUnion_iff_of_countable big.ne').mp hp
  let g (b : Index) := if h : b ∈ levels then cut ⟨b, h⟩ else b
  obtain ⟨l, hl⟩ := exists_isStationary_preimage_singleton (f := g) big.ne' hn (by
    rintro b ⟨h, ht, _⟩
    simpa only [g, dite_eq_left h] using hc ⟨b, h⟩ ht)
  refine ⟨l, n, fun a ↦ ?_⟩
  obtain ⟨a', ha'⟩ := exists_gt a
  obtain ⟨b, ⟨⟨h, ht, hj⟩, hbl⟩, hab⟩ := hl.isCofinal a'
  refine ⟨⟨b, h⟩, ha'.trans_le hab, ht, ?_, hj⟩
  simpa only [mem_preimage, mem_singleton_iff, g, dite_eq_left h] using hbl

private theorem lower (x : levels) : ∃ a : Index, a < x.val := by
  by_contra! h
  have : IsEmpty (Iio x.val) := ⟨fun z ↦ (h z.val).not_gt z.property⟩
  have hz : Order.cof (Iio x.val) = 0 := by simp
  exact width_reg.aleph0_le.not_gt (by rw [← x.property, hz]; exact aleph0_pos)

private theorem bounded_blocks (b : Index) : ∃ c : levels → Index,
    (∀ x, x.val < b → x.val ≤ c x ∧ c x < b) ∧
    ∀ x, x.val < b → ∃ l < x.val, ∀ y, l < y.val → y.val ≤ x.val → c y = c x := by
  classical
  by_cases h : Nonempty (Iio b)
  · let g : Column → Iio b := Function.invFun (code b)
    have hg : Function.Surjective g := Function.invFun_surjective (code b).injective
    have minBound (x : Iio b) : ∃ i : Column, x ≤ g i ∧ ∀ j, x ≤ g j → i ≤ j := by
      obtain ⟨k, hk⟩ := hg x
      obtain ⟨m, hm, hmin⟩ :=
        (wellFounded_lt : WellFounded ((· < ·) : Column → Column → Prop)).has_min {i | x ≤ g i}
        ⟨k, hk.ge⟩
      exact ⟨m, hm, fun j hj ↦ le_of_not_gt (hmin j hj)⟩
    choose idx hlarge hfirst using minBound
    let c (x : levels) := if hx : x.val < b then (g (idx ⟨x.val, hx⟩)).val else b
    refine ⟨c, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [c, dite_eq_left hx]
      exact And.intro (hlarge ⟨x.val, hx⟩) (g (idx ⟨x.val, hx⟩)).property
    · let z : Iio b := ⟨x.val, hx⟩
      let k := idx z
      have he (j : Iio k) : (g j.val).val < x.val :=
        lt_of_not_ge fun hj ↦ j.property.not_ge (hfirst z j.val hj)
      let prev (j : Iio k) : Iio x.val := ⟨(g j.val).val, he j⟩
      have small : #(Iio k) < width := (Cardinal.mk_Iio_lt k (by
        rw [mk_column, Ordinal.type_toType])).trans_eq mk_column
      have hn : ¬IsCofinal (range prev) := fun hh ↦
        (Order.cof_le hh).not_gt ((Cardinal.mk_range_le.trans_lt small).trans_eq x.property.symm)
      obtain ⟨l, hl⟩ := not_isCofinal_iff.mp hn
      refine ⟨l.val, l.property, fun y hly hyx ↦ ?_⟩
      let w : Iio b := ⟨y.val, hyx.trans_lt hx⟩
      have hidx : idx w = k := le_antisymm
        (hfirst w k (le_trans (show w ≤ z from hyx) (hlarge z)))
        (le_of_not_gt fun hj ↦ by
          have hp := hl (prev ⟨idx w, hj⟩) (mem_range_self _)
          exact hly.not_ge ((show (g (idx w)).val < l.val from hp).le.trans' (hlarge w)))
      simp only [c, dite_eq_left hx, dite_eq_left (hyx.trans_lt hx)]
      exact congrArg (fun j ↦ (g j).val) hidx
  · have hn (x : levels) : ¬x.val < b := fun hx ↦ h ⟨⟨_, hx⟩⟩
    exact ⟨fun _ ↦ b, fun x hx ↦ (hn x hx).elim, fun x hx ↦ (hn x hx).elim⟩

/-- The stationary graph frame on the successor of the successor of the continuum. -/
def frame : StationaryGraph.Frame Index where
  levels := levels
  color := coloring.choose
  below := lower
  press := pressing _ coloring.choose_spec
  blocks := bounded_blocks

end TopologyByExample.StationaryOrdinal
