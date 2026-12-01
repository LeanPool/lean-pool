/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Semicanonical.Termination
public import LeanPool.BurnsideX.ART.Semicanonical.CertificationChoice

/-! # The finite deterministic threshold scan behind certification -/

@[expose] public section

namespace ART

/-- When toggling crosses a threshold, exactly one orientation is below
it. This is the continuation choice in certification condition 4. -/
theorem exists_unique_threshold_toggle_choice {α : Type*} [LinearOrder α]
    (f : Bool → α) (threshold : α)
    (hcross : ¬(f false ≤ threshold ↔ f true ≤ threshold)) :
    ∃! b : Bool, f b ≤ threshold ∧ threshold < f (!b) := by
  by_cases hf : f false ≤ threshold
  · have ht : threshold < f true := lt_of_not_ge (fun ht => hcross ⟨fun _ => ht, fun _ => hf⟩)
    refine ⟨false, ⟨hf, ht⟩, ?_⟩
    intro b hb
    cases b with
    | false => rfl
    | true => exact False.elim ((not_lt_of_ge hb.1) ht)
  · have ht : f true ≤ threshold := by
      by_contra ht
      exact hcross ⟨fun h => False.elim (hf h), fun h => False.elim (ht h)⟩
    refine ⟨true, ⟨ht, lt_of_not_ge hf⟩, ?_⟩
    intro b hb
    cases b with
    | false => exact False.elim (hf hb.1)
    | true => rfl

/-- Local threshold comparisons give a unique terminal scan state.
The state records the current index and its two selected sides. At each
nonterminal state the next side is the unique one leaving the current
member below its threshold while its toggle crosses above it.

This is the finite combinatorial part only. The supplied paper still requires
the actual marked word family, locality of these comparisons, the initial
orientation, and interpretation of the terminal outcome. -/
theorem exists_unique_terminal_threshold_scan {α : Type*} [LinearOrder α]
    (cost : ℕ → Bool → Bool → Bool → α) (threshold : ℕ → α) (last : ℕ)
    (hboundary : ∀ left own, cost last left own false = cost last left own true)
    (step : (ℕ × Bool × Bool) → (ℕ × Bool × Bool) → Prop)
    (hstep : ∀ s t, step s t ↔ s.1 < last ∧ t.1 = s.1 + 1 ∧ t.2.1 = s.2.2 ∧
      cost s.1 s.2.1 s.2.2 t.2.2 ≤ threshold s.1 ∧
      threshold s.1 < cost s.1 s.2.1 s.2.2 (!t.2.2))
    (start : ℕ × Bool × Bool) (hstart : start.1 ≤ last) :
    ∃! finish : ℕ × Bool × Bool, finish.1 ≤ last ∧
      (cost finish.1 finish.2.1 finish.2.2 false ≤ threshold finish.1 ↔
        cost finish.1 finish.2.1 finish.2.2 true ≤ threshold finish.1) ∧
      Relation.ReflTransGen step start finish := by
  let terminal := fun s : ℕ × Bool × Bool =>
    cost s.1 s.2.1 s.2.2 false ≤ threshold s.1 ↔ cost s.1 s.2.1 s.2.2 true ≤ threshold s.1
  have progress : ∀ s : ℕ × Bool × Bool, s.1 ≤ last → ¬terminal s →
      ∃ t : ℕ × Bool × Bool, t.1 ≤ last ∧ step s t ∧ last - t.1 < last - s.1 := by
    intro s hs hnot
    have hlt : s.1 < last := by
      by_contra h
      have heq : s.1 = last := by omega
      exact hnot (by dsimp only [terminal]; rw [heq, hboundary])
    obtain ⟨b, hb, _⟩ := exists_unique_threshold_toggle_choice
      (cost s.1 s.2.1 s.2.2) (threshold s.1) hnot
    refine ⟨(s.1 + 1, s.2.2, b), by dsimp; omega, ?_, by dsimp; omega⟩
    exact (hstep s _).mpr ⟨hlt, rfl, rfl, hb.1, hb.2⟩
  have hright : Relator.RightUnique step := by
    intro s t u ht hu
    obtain ⟨_, htidx, htleft, htlo, hthi⟩ := (hstep s t).mp ht
    obtain ⟨_, huidx, huleft, hulo, huhi⟩ := (hstep s u).mp hu
    have hcross : ¬terminal s := by
      intro hterm
      cases hb : t.2.2 with
      | false =>
        exact (not_lt_of_ge (hterm.mp (by simpa only [hb] using htlo)))
          (by simpa only [hb, Bool.not_false] using hthi)
      | true =>
        exact (not_lt_of_ge (hterm.mpr (by simpa only [hb] using htlo)))
          (by simpa only [hb, Bool.not_true] using hthi)
    obtain ⟨_, _, huniq⟩ := exists_unique_threshold_toggle_choice
      (cost s.1 s.2.1 s.2.2) (threshold s.1) hcross
    have hown : t.2.2 = u.2.2 := (huniq _ ⟨htlo, hthi⟩).trans (huniq _ ⟨hulo, huhi⟩).symm
    exact Prod.ext (htidx.trans huidx.symm) (Prod.ext (htleft.trans huleft.symm) hown)
  have hstop : ∀ s, terminal s → ∀ t, ¬step s t := by
    intro s hs t ht
    obtain ⟨_, _, _, hlo, hhi⟩ := (hstep s t).mp ht
    cases hb : t.2.2 with
    | false =>
      exact (not_lt_of_ge (hs.mp (by simpa only [hb] using hlo)))
        (by simpa only [hb, Bool.not_false] using hhi)
    | true =>
      exact (not_lt_of_ge (hs.mpr (by simpa only [hb] using hlo)))
        (by simpa only [hb, Bool.not_true] using hhi)
  have terminal_chain_eq : ∀ s t, terminal s → Relation.ReflTransGen step s t → s = t := by
    intro s t hs hchain
    rcases hchain.cases_head with heq | ⟨u, hsu, _⟩
    · exact heq
    · exact False.elim (hstop s hs u hsu)
  obtain ⟨finish, hfinish, hterm, hchain⟩ := exists_terminal_of_nat_descent step
    (fun s => s.1 ≤ last) terminal (fun s => last - s.1) progress start hstart
  refine ⟨finish, ⟨hfinish, hterm, hchain⟩, ?_⟩
  intro other hother
  rcases Relation.ReflTransGen.total_of_right_unique hright hchain hother.2.2 with h | h
  · exact (terminal_chain_eq finish other hterm h).symm
  · exact terminal_chain_eq other finish hother.2.1 h

end ART
