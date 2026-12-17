/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicAllOrderAnchored

/-! # Cubic Zero Anchor Packing -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- For a zero relation on distinct cubic sites, one- and two-point subrelations
are impossible. Weighted derivative rows are deliberately not used here. -/
theorem native_minimal_three {I : Type*} (p : I → Site) (inj : Function.Injective p)
    {u : Finset I} (hm : MinimalBlock (fun i => siteM (p i)) u) : 3 ≤ u.card := by
  classical
  have pos := card_pos.mpr hm.1
  by_contra! h
  have z := hm.2.1
  obtain e | e : u.card = 1 ∨ u.card = 2 := by omega
  · obtain ⟨a, rfl⟩ := card_eq_one.mp e
    exact siteM_nonzero _ (by simpa using z)
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp e
    simp only [sum_insert (notMem_singleton.mpr hab), sum_singleton] at z
    have dbl : siteM (p b) + siteM (p b) = 0 :=
      by
      have e : (2 : RF) = 0 := CharP.cast_eq_zero RF 2
      rw [← two_mul, e, zero_mul]
    exact hab (inj (siteM_injective (add_right_cancel (z.trans dbl.symm))))

/-- A finite vanishing support is covered by disjoint minimal blocks. It suffices
to record one physical anchor per block, so at most floor(k/3) anchors are needed.
This version keeps exactly the displacement cover used by the shell count. -/
theorem pack_shell_anchors {I : Type*} (p : I → Site) (inj : Function.Injective p)
    (s : Finset I) (D : Finset Site)
    (bank : ∀ u ⊆ s, MinimalBlock (fun i => siteM (p i)) u → ∀ i ∈ u, ∀ j ∈ u, p j - p i ∈ D)
    (hz : (∑ i ∈ s, siteM (p i)) = 0) :
    ∃ A ⊆ s, 3 * A.card ≤ s.card ∧ ∀ i ∈ s, ∃ a ∈ A, p i - p a ∈ D := by
  classical
    induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · by_cases min : MinimalBlock (fun i => siteM (p i)) s
      · obtain ⟨a, ha⟩ := hn
        exact
          ⟨{ a }, singleton_subset_iff.mpr ha, by simpa using native_minimal_three p inj min,
            fun i hi => ⟨a, mem_singleton_self _, bank _ Subset.rfl min _ ha _ hi⟩⟩
      · have witness : ∃ t ⊂ s, t.Nonempty ∧ (∑ i ∈ t, siteM (p i)) = 0 :=
          by
          by_contra! no
          exact min ⟨hn, hz, no⟩
        obtain ⟨t, ts, nt, zt⟩ := witness
        have zd : (∑ i ∈ s \ t, siteM (p i)) = 0 :=
          by
          have E := Finset.sum_sdiff (f := fun i => siteM (p i)) ts.le
          rwa [hz, zt, add_zero] at E
        obtain ⟨A, At, ba, ha⟩ := ih t ts (fun u h => bank u (h.trans ts.le)) zt
        obtain ⟨B, Bd, bb, hb⟩ :=
          ih _ (sdiff_ssubset ts.le nt) (fun u h => bank u (h.trans sdiff_subset)) zd
        refine ⟨A ∪ B, union_subset (At.trans ts.le) (Bd.trans sdiff_subset), ?_, ?_⟩
        · have cnt := card_union_le A B
          have eq := card_sdiff_add_card_eq_card ts.le
          omega
        · intro i hi
          by_cases hit : i ∈ t
          · obtain ⟨a, mem, off⟩ := ha i hit
            exact ⟨a, mem_union_left _ mem, off⟩
          · obtain ⟨a, mem, off⟩ := hb i (mem_sdiff.mpr ⟨hi, hit⟩)
            exact ⟨a, mem_union_right _ mem, off⟩
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅, Subset.rfl, by simp, by simp⟩

end
end U1.Chi.Descent
