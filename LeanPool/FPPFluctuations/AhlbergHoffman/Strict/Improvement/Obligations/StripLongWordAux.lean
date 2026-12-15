/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowInBoxAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.WalkBounds
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Long strips and the first level reached by a walk. -/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.StripLongWordAux

open SimpleGraph

/-- Stop a walk the first time it reaches a level. -/
theorem first_level {V : Type*} {G : SimpleGraph V} (q : V → ℝ) (U e : ℝ)
    (hstep : ∀ a b, G.Adj a b → |q b - q a| ≤ e)
    {x y : V} (p : G.Walk x y) (hx : q x ≤ U + e) (hy : U ≤ q y) :
    ∃ b, ∃ r : G.Walk x b, U ≤ q b ∧ q b ≤ U + e ∧
      (∀ v ∈ r.support, q v ≤ U + e) ∧
      r.support ⊆ p.support ∧ r.edges ⊆ p.edges := by
  induction p with
  | nil =>
    exact ⟨_, .nil, hy, hx, by simpa, fun _ h => h, fun _ h => h⟩
  | @cons x z y h p ih =>
    by_cases hxu : U ≤ q x
    · refine ⟨x, .nil, hxu, hx, ?_, ?_, ?_⟩
      · simpa using hx
      · intro v hv
        simp only [Walk.support_nil, List.mem_singleton] at hv
        subst v
        exact Walk.start_mem_support _
      · exact List.nil_subset _
    · have hz : q z ≤ U + e := by
        have hh := (abs_le.mp (hstep x z h)).2
        linarith only [hh, lt_of_not_ge hxu]
      obtain ⟨b, r, hb, hb', hr, hs, hed⟩ := ih hz hy
      refine ⟨b, r.cons h, hb, hb', ?_, ?_, ?_⟩
      · intro v hv
        simp only [Walk.support_cons, List.mem_cons] at hv
        exact hv.elim (fun hv => hv ▸ hx) (hr v)
      · intro v hv
        simp only [Walk.support_cons, List.mem_cons] at hv ⊢
        exact hv.imp_right (hs ·)
      · intro ed he'
        simp only [Walk.edges_cons, List.mem_cons] at he' ⊢
        exact he'.imp_right (hed ·)

/-- Two first-hit operations give a word whose whole support lies between interior levels. -/
theorem middle_word {V : Type*} {G : SimpleGraph V} (q : V → ℝ) (L U e : ℝ)
    (he : 0 ≤ e) (hLU : L + e ≤ U)
    (hstep : ∀ a b, G.Adj a b → |q b - q a| ≤ e)
    {x y : V} (p : G.Walk x y) (hx : q x ≤ L) (hy : U ≤ q y) :
    ∃ a b, ∃ r : G.Walk a b, r.IsPath ∧ q a ≤ L + e ∧ U ≤ q b ∧
      (∀ v ∈ r.support, L ≤ q v ∧ q v ≤ U + e) ∧ r.support ⊆ p.support ∧ r.edges ⊆ p.edges := by
  classical
  obtain ⟨b, r, hb, hb', hr, hrs, hed⟩ :=
    first_level q U e hstep p (by linarith only [hx, hLU, he]) hy
  have hs : ∀ a b, G.Adj a b → |(-q b) - (-q a)| ≤ e := by
    intro a b h
    simpa only [neg_sub_neg, abs_sub_comm] using hstep a b h
  obtain ⟨a, t, ha, ha', ht, hts, hte⟩ :=
    first_level (fun v => -q v) (-(L + e)) e hs r.reverse
      (by linarith only [hb, hLU, he]) (by linarith only [hx, he])
  refine ⟨a, b, t.reverse.bypass, t.reverse.bypass_isPath, ?_, hb, ?_, ?_, ?_⟩
  · linarith only [ha]
  · intro v hv
    have hv' := t.reverse.support_bypass_subset_support hv
    have hv'' : v ∈ t.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hv'
    have hv''' : v ∈ r.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hts hv''
    exact ⟨by have := ht v hv''; linarith only [this], hr v hv'''⟩
  · intro v hv
    have hv' : v ∈ t.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using
        t.reverse.support_bypass_subset_support hv
    apply hrs
    simpa only [Walk.support_reverse, List.mem_reverse] using hts hv'
  · intro ed he'
    have h1 := t.reverse.edges_bypass_subset_edges he'
    have h2 : ed ∈ t.edges := by simpa only [Walk.edges_reverse, List.mem_reverse] using h1
    apply hed
    simpa only [Walk.edges_reverse, List.mem_reverse] using hte h2

end AhlbergHoffman.Strict.Improvement.StripLongWordAux
