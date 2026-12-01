/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Max
public import Lean.Elab.Tactic.Omega

/-! # Long ordered intervals crossing one cut -/

@[expose] public section

namespace ART

/-- If distinct ordered intervals overlap by less than half of a middle
interval, three cannot cross one cut. The periods may differ between labels. -/
theorem long_intervals_crossing_card_le_two {ι : Type*}
    (S : Finset ι) (start length period : ι → ℕ) (cut : ℕ)
    (hinj : Set.InjOn start (↑S : Set ι))
    (hordered : ∀ i ∈ S, ∀ j ∈ S, start i < start j →
      start i + length i < start j + length j)
    (hlong : ∀ i ∈ S, 32 * period i ≤ length i)
    (hoverlap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      min (start i + length i) (start j + length j) - max (start i) (start j) <
        16 * period j) :
    (S.filter (fun i => start i < cut ∧ cut < start i + length i)).card ≤ 2 := by
  classical
  let T := S.filter (fun i => start i < cut ∧ cut < start i + length i)
  change T.card ≤ 2
  by_cases hT : T.Nonempty
  · obtain ⟨x, hx, hxmin⟩ := T.exists_min_image start hT
    obtain ⟨z, hz, hzmax⟩ := T.exists_max_image start hT
    have hsub : T ⊆ {x, z} := by
      intro y hy
      by_cases hyx : y = x
      · exact Finset.mem_insert.mpr (Or.inl hyx)
      by_cases hyz : y = z
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hyz))
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hzS := (Finset.mem_filter.mp hz).1
      have hxy : start x < start y := lt_of_le_of_ne (hxmin y hy)
        (fun h => hyx (hinj hyS hxS h.symm))
      have hyz' : start y < start z := lt_of_le_of_ne (hzmax y hy)
        (fun h => hyz (hinj hyS hzS h))
      have hxyEnd := hordered x hxS y hyS hxy
      have hyzEnd := hordered y hyS z hzS hyz'
      have hleft := hoverlap x hxS y hyS (Ne.symm hyx)
      have hright := hoverlap z hzS y hyS (Ne.symm hyz)
      rw [min_eq_left hxyEnd.le, max_eq_right hxy.le] at hleft
      rw [min_eq_right hyzEnd.le, max_eq_left hyz'.le] at hright
      have hxcut := (Finset.mem_filter.mp hx).2
      have hzcut := (Finset.mem_filter.mp hz).2
      have hsize := hlong y hyS
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty, Nat.zero_le]

end ART
