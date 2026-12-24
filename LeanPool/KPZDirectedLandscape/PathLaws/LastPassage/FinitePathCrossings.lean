/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.HasJumpTimes
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-! Level cuts of the finite paths in DOV, §2.1, E:jump. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace PathLaws.DL

/-- DOV, E:jump: an integer level cut has a first time, including either endpoint. -/
theorem exists_level_crossing {xy : TimeInterval}
    (f : Icc xy.val.1 xy.val.2 → ℤ) (hf : Antitone f)
    (hr : IsRightContinuous f) (r : ℤ)
    (hy : f ⟨xy.val.2, xy.property, le_rfl⟩ ≤ r) :
    ∃ t : Icc xy.val.1 xy.val.2, ∀ s : Icc xy.val.1 xy.val.2,
      (s.val < t.val → r + 1 ≤ f s) ∧ (t.val ≤ s.val → f s ≤ r) := by
  -- The terminal point belongs to the upward-closed level cut.
  let S : Set ℝ := Subtype.val '' {s | f s ≤ r}
  have hne : S.Nonempty := ⟨xy.val.2, ⟨⟨xy.val.2, xy.property, le_rfl⟩, hy, rfl⟩⟩
  have hb : BddBelow S := ⟨xy.val.1, by
    rintro _ ⟨s, _, rfl⟩
    exact s.property.1⟩
  -- Its infimum still lies in the compact time interval.
  have hx : xy.val.1 ≤ sInf S := le_csInf hne (by
    rintro _ ⟨s, _, rfl⟩
    exact s.property.1)
  have hz : sInf S ≤ xy.val.2 := csInf_le hb
    ⟨⟨xy.val.2, xy.property, le_rfl⟩, hy, rfl⟩
  let t : Icc xy.val.1 xy.val.2 := ⟨sInf S, hx, hz⟩
  have hafter (s : Icc xy.val.1 xy.val.2) (hs : t.val < s.val) : f s ≤ r := by
    obtain ⟨q, hq, hqs⟩ := exists_lt_of_csInf_lt hne hs
    obtain ⟨u, hu, rfl⟩ := hq
    exact (hf (le_of_lt hqs)).trans hu
  -- Right continuity attains the cut; at the terminal endpoint use its given value.
  have hat : f t ≤ r := by
    by_cases ht : t.val = xy.val.2
    · have he : t = ⟨xy.val.2, xy.property, le_rfl⟩ := Subtype.ext ht
      rw [he]
      exact hy
    · have hlt : t < (⟨xy.val.2, xy.property, le_rfl⟩ : Icc xy.val.1 xy.val.2) :=
        show t.val < xy.val.2 from lt_of_le_of_ne hz ht
      have : NeBot (𝓝[>] t) := nhdsGT_neBot_of_exists_gt ⟨_, hlt⟩
      apply le_of_tendsto (hr t)
      filter_upwards [self_mem_nhdsWithin (s := Ioi t) (a := t)] with s hs
      exact hafter s hs
  refine ⟨t, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    have hn : ¬ f s ≤ r := by
      intro h
      exact (not_le_of_gt hs) (csInf_le hb ⟨s, h, rfl⟩)
    omega
  · intro hs
    exact (hf hs).trans hat

/-- DOV, E:jump: the crossing times of a finite path form a weakly ordered tuple. -/
theorem path_has_jump_times {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) : ∃ t : jumpSimplex k xy, HasJumpTimes π t := by
  -- Each row cut is nonempty because the path ends at the lowest level.
  have hcross (j : Fin k) : ∃ t : Icc xy.val.1 xy.val.2,
      ∀ s : Icc xy.val.1 xy.val.2,
        (s.val < t.val → rowLevel ℓ j.castSucc ≤ π.val s) ∧
        (t.val ≤ s.val → π.val s ≤ rowLevel ℓ j.succ) := by
    have hy : π.val ⟨xy.val.2, xy.property, le_rfl⟩ ≤ rowLevel ℓ j.succ := by
      rw [π.property.2.2.2]
      dsimp [rowLevel]
      have hj := j.isLt
      omega
    obtain ⟨t, ht⟩ := exists_level_crossing π.val π.property.1
      π.property.2.1.isRightContinuous (rowLevel ℓ j.succ) hy
    refine ⟨t, fun s => ⟨?_, (ht s).2⟩⟩
    intro hs
    have hh := (ht s).1 hs
    dsimp [rowLevel] at hh ⊢
    omega
  choose c hc using hcross
  -- Nested cuts force weak order, even when several rows cross simultaneously.
  have hmono : Monotone (fun j => (c j).val) := by
    intro i j hij
    by_contra h
    have hlt : (c j).val < (c i).val := lt_of_not_ge h
    have hbefore := (hc i (c j)).1 hlt
    have hpost := (hc j (c j)).2 le_rfl
    have hij' : i.val ≤ j.val := hij
    dsimp [rowLevel] at hbefore hpost
    omega
  let t : jumpSimplex k xy := ⟨fun j => (c j).val,
    ⟨⟨fun j => (c j).property.1, fun j => (c j).property.2⟩, hmono⟩⟩
  exact ⟨t, hc⟩

/-- DOV, E:jump: the strict-before and post-crossing inequalities determine the tuple. -/
theorem jump_times_unique {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    {π : Path k ℓ xy} {t u : jumpSimplex k xy}
    (ht : HasJumpTimes π t) (hu : HasJumpTimes π u) : t = u := by
  apply Subtype.ext
  funext j
  have hnot (a b : jumpSimplex k xy) (ha : HasJumpTimes π a)
      (hb : HasJumpTimes π b) : ¬ a.val j < b.val j := by
    intro hab
    let s : Icc xy.val.1 xy.val.2 := ⟨a.val j, a.property.1.1 j, a.property.1.2 j⟩
    have hpost := (ha j s).2 le_rfl
    have hbefore := (hb j s).1 hab
    dsimp [rowLevel] at hpost hbefore
    omega
  exact le_antisymm (le_of_not_gt (hnot u t hu ht)) (le_of_not_gt (hnot t u ht hu))

end PathLaws.DL

end
