/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- step: the strong-limit levels of an eligible subclass form an eligible subclass of it.
- excerpt: aec.tex 4466 "at all sufficiently closed uniform levels µ"; 4490 "2^ε ≤ 2^χ < µ"; 2130
  Convention 5.3 "closed under suprema of strictly increasing countable sequences".
- note: the tree needs `2^χ < µ` for `χ < µ`, i.e. a strong limit level; a countable supremum of a
  sequence climbing past `2^{μ_n}` is a strong limit, so the strong limits of an eligible subclass
  are cofinal in it.
-/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

open FirstOrder Cardinal

/-- The strong limits of an eligible subclass are an eligible subclass of it. -/
theorem infra_11_10_strong_part {E T : Set Cardinal.{u}} (h : EligibleSubclass E T) :
    EligibleSubclass T {μ | μ ∈ T ∧ μ.IsStrongLimit} := by
  classical
  obtain ⟨-, hunb, hsup⟩ := h
  have hle : ∀ (f : ℕ → Cardinal.{u}) n, f n ≤ sSup (Set.range f) := fun f n =>
    le_csSup bddAbove_of_small (Set.mem_range_self n)
  refine ⟨fun μ hμ => hμ.1, fun κ => ?_, ⟨fun f hf hs => ?_⟩⟩
  · -- climb past `2^{μ_n}` at each step; the supremum is a strong limit in `T`
    let g : ℕ → Cardinal.{u} := fun n => Nat.rec (Classical.choose (hunb κ))
      (fun _ c => Classical.choose (hunb (Order.succ ((2 : Cardinal.{u}) ^ c)))) n
    have hgT : ∀ n, g n ∈ T := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hunb κ)).2
      | succ n => exact (Classical.choose_spec (hunb (Order.succ ((2 : Cardinal.{u}) ^ g n)))).2
    have hstep : ∀ n, (2 : Cardinal.{u}) ^ g n < g (n + 1) := fun n =>
      (Order.lt_succ _).trans_le
        (Classical.choose_spec (hunb (Order.succ ((2 : Cardinal.{u}) ^ g n)))).1
    have hmono : StrictMono g :=
      strictMono_nat_of_lt_succ fun n => (cantor _).trans (hstep n)
    refine ⟨sSup (Set.range g), (Classical.choose_spec (hunb κ)).1.trans (hle g 0),
      hsup.sup g hgT hmono, ⟨fun h0 => ?_, fun x hx => ?_⟩⟩
    · have := (hstep 0).trans_le (hle g 1)
      rw [h0] at this
      exact absurd this (by simp)
    · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty g)).1 hx
      exact ((power_le_power_left two_ne_zero hn.le).trans_lt (hstep n)).trans_le (hle g (n + 1))
  · refine ⟨hsup.sup f (fun n => (hf n).1) hs, ⟨fun h0 => ?_, fun x hx => ?_⟩⟩
    · exact (hf 0).2.ne_zero (le_antisymm ((hle f 0).trans h0.le) bot_le)
    · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hx
      exact ((hf n).2.isStrongPrelimit hn).trans_le (hle f n)

end
end AEC
