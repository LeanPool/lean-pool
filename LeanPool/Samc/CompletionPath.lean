/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

/-
Modified from designbynumbers/samc-lean for Lean Pool.
The original MIT copyright and permission notice follows.

MIT License

Copyright (c) 2026 Jason Cantarella and Seth Nelson

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/

module

public import LeanPool.Samc.CompletionCounting

/-! # Completion swaps along components of the current state -/

@[expose] public section

noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Case 2 in Lemma 2.5: an endpoint whose occupied edge is red. -/
def CaseTwo (T Γ : SimpleGraph V) (x : V) : Prop :=
  Endpoint Γ x ∧ ∃ w, Red T Γ s(x, w)

/-- The odd-indexed swaps in Lemma 2.5 move the degree-two vertex from z to x.
Every interior vertex is an endpoint; the shortest-pair choice below ensures this.
The proof consumes two path edges at a time, acting at the far endpoint of the
blue edge. It preserves red edges and restores all interior degrees. -/
lemma completion_path_swaps {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    {z x : V} (p : T.Walk z x) (hp : p.IsPath)
    (hz : ¬ Endpoint Γ z) (hx : CaseTwo T Γ x)
    (hinterior : ∀ v ∈ p.support, v ≠ z → v ≠ x → Endpoint Γ v) :
    ∃ Δ, BySwaps G k Γ Δ ∧ q T Δ = q T Γ ∧
      (∀ e, Red T Δ e ↔ Red T Γ e) ∧
      Δ.degree z = 1 ∧ Δ.degree x = 2 ∧
      ∀ v, v ≠ z → v ≠ x → Δ.degree v = Γ.degree v := by
  cases p with
  | nil => exact (hz hx.1).elim
  | @cons z v x hzv p =>
    have hp' := (Walk.cons_isPath_iff hzv p).mp hp
    have hv : Endpoint Γ v := by
      by_cases hvx : v = x
      · simpa [hvx] using hx.1
      · exact hinterior v (by simp) hzv.ne.symm hvx
    have hblack : Γ.Adj v z := by
      by_contra hn
      exact hz (endpoint_of_blue hT hΓ hmax hv ⟨hzv.symm, hn⟩)
    cases p with
    | nil =>
      obtain ⟨w, hw⟩ := hx.2
      have heq := hv.unique_neighbor hblack hw.1
      change z = w at heq
      have hxw : T.Adj x w := by rw [← heq]; exact hzv.symm
      exact (hw.2 hxw).elim
    | @cons v u x hvu p =>
      have hp'' := (Walk.cons_isPath_iff hvu p).mp hp'.1
      have hzu : z ≠ u := by
        intro h
        exact hp'.2 (by simp [h])
      have hu : Endpoint Γ u := by
        by_cases hux : u = x
        · simpa [hux] using hx.1
        · exact hinterior u (by simp) hzu.symm hux
      have hnew : ¬ Γ.Adj u v := by
        intro huv
        exact hzu (hv.unique_neighbor hblack huv.symm)
      have hz2 : Γ.degree z = 2 := (hΓ.2.1 z).resolve_left hz
      let Δ := exchange Γ u v z
      have hs := swapAt_exchange hΓ hu (hT.1 hvu.symm) hnew hblack hz2
      have hreach : BySwaps G k Γ Δ := .single ⟨u, v, z, hs⟩
      have hq : q T Δ = q T Γ := q_exchange_T_edges T Γ hvu.symm hzv.symm hnew hblack
      have hred : ∀ e, Red T Δ e ↔ Red T Γ e := red_exchange_T_edges T Γ hvu.symm hzv.symm
      have hd := exchange_degrees Γ hvu.ne.symm hnew hblack
      have hdu : Δ.degree u = 2 := by
        change (exchange Γ u v z).degree u = 2
        rw [hd.1, show Γ.degree u = 1 from hu]
      have hdz : Δ.degree z = 1 := by change (exchange Γ u v z).degree z = 1; omega
      have hother : ∀ a, a ≠ u → a ≠ z → Δ.degree a = Γ.degree a := by
        intro a hau haz
        by_cases hav : a = v
        · subst a; exact hd.2.1
        · exact hd.2.2.2 a hau hav haz
      by_cases hux : u = x
      · subst u
        exact ⟨Δ, hreach, hq, hred, hdz, hdu, fun a haz hax => hother a hax haz⟩
      · have hzx : z ≠ x := fun h => hz (h ▸ hx.1)
        have hxΔ : CaseTwo T Δ x := by
          refine ⟨?_, ?_⟩
          · change Δ.degree x = 1
            rw [hother x (Ne.symm hux) hzx.symm]
            exact hx.1
          · obtain ⟨w, hw⟩ := hx.2
            exact ⟨w, (hred _).mpr hw⟩
        have hmaxΔ : IsMaximalNeighborhood G T k (neighborhood G T k Δ) := by
          rw [← neighborhood_eq_of_reachable_of_q_eq hreach hq.symm]
          exact hmax
        have hinteriorΔ : ∀ a ∈ p.support, a ≠ u → a ≠ x → Endpoint Δ a := by
          intro a ha hau hax
          have haz : a ≠ z := by
            intro h; subst a; exact hp'.2 (by simp [ha])
          change Δ.degree a = 1
          rw [hother a hau haz]
          exact hinterior a (by simp [ha]) haz hax
        obtain ⟨Ξ, hr, hqΞ, hredΞ, hΞu, hΞx, hΞother⟩ :=
          completion_path_swaps hT hs.2.1 hmaxΔ p hp''.1
            (by change ¬ Δ.degree u = 1; omega) hxΔ hinteriorΔ
        refine ⟨Ξ, hreach.trans hr, hqΞ.trans hq,
          fun e => (hredΞ e).trans (hred e), ?_, hΞx, ?_⟩
        · rw [hΞother z hzu hzx]; exact hdz
        · intro a haz hax
          by_cases hau : a = u
          · subst a; exact hΞu.trans hu.symm
          · rw [hΞother a hau hax, hother a hau haz]
termination_by p.length

/-- The long-cycle assumption supplies a non-endpoint on every T-component. -/
lemma nonendpoint_on_component {G T Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) (hlong : LongCycles T k) (C : T.ConnectedComponent) :
    ∃ z ∈ C.supp, ¬ Endpoint Γ z := by
  by_contra! h
  have hsub : C.supp.toFinset ⊆ Finset.univ.filter (Endpoint Γ) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z (by simpa using hz)⟩
  have hc := Finset.card_le_card hsub
  have hl := hlong C
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card'] at hl
  rw [hΓ.2.2] at hc
  omega

/-- Global minimisation over all (non-endpoint, Case 2 endpoint) pairs on a
T-component. Every intervening vertex is a Case 1 endpoint, as in the paper. -/
lemma shortest_caseTwo_path {G T Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) (hlong : LongCycles T k)
    (hex : ∃ x, CaseTwo T Γ x) :
    ∃ (z x : V) (p : T.Walk z x), p.IsPath ∧ ¬ Endpoint Γ z ∧ CaseTwo T Γ x ∧
      (∀ v ∈ p.support, v ≠ z → v ≠ x → Endpoint Γ v ∧ ¬ CaseTwo T Γ v) := by
  have hexlen : ∃ n : ℕ, ∃ (z x : V) (p : T.Walk z x),
      p.IsPath ∧ ¬ Endpoint Γ z ∧ CaseTwo T Γ x ∧ p.length = n := by
    obtain ⟨x, hx⟩ := hex
    obtain ⟨z, hzC, hz⟩ := nonendpoint_on_component hΓ hlong (T.connectedComponentMk x)
    have hreach : T.Reachable z x :=
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hzC)
    obtain ⟨p⟩ := hreach
    exact ⟨p.bypass.length, z, x, p.bypass, p.bypass_isPath, hz, hx, rfl⟩
  obtain ⟨z, x, p, hp, hz, hx, hlen⟩ := Nat.find_spec hexlen
  have hmin : ∀ (a b : V) (r : T.Walk a b), r.IsPath →
      ¬ Endpoint Γ a → CaseTwo T Γ b → p.length ≤ r.length := by
    intro a b r hr ha hb
    rw [hlen]
    exact Nat.find_min' hexlen ⟨a, b, r, hr, ha, hb, rfl⟩
  refine ⟨z, x, p, hp, hz, hx, ?_⟩
  intro v hv hvz hvx
  constructor
  · by_contra hvnot
    have hle := hmin v x (p.dropUntil v hv) (hp.dropUntil hv) hvnot hx
    have hlt := p.length_dropUntil_lt_length hv hvz
    omega
  · intro hvTwo
    have hle := hmin z v (p.takeUntil v hv) (hp.takeUntil hv) hz hvTwo
    have hlt := p.length_takeUntil_lt_length hv hvx
    omega

/-- The final swap +uw-wx after the odd-indexed path swaps excludes Case 2.
Its acting endpoint is u, the end of the blue edge f=wu away from w. -/
lemma no_caseTwo {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hlong : LongCycles T k)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    ∀ x, ¬ CaseTwo T Γ x := by
  intro x hx
  obtain ⟨z, x, p, hp, hz, hx, hinterior⟩ := shortest_caseTwo_path hΓ hlong ⟨x, hx⟩
  obtain ⟨Δ, hreach, hq, hreds, _, hx2, hother⟩ :=
    completion_path_swaps hT hΓ hmax p hp hz hx
      (fun v hv hvz hvx => (hinterior v hv hvz hvx).1)
  obtain ⟨w, hxw⟩ := hx.2
  have hw : Endpoint Γ w := endpoint_of_red hT hΓ hmax hx.1 hxw
  have hxwΔ : Red T Δ s(x, w) := (hreds _).mpr hxw
  change Γ.Adj x w ∧ ¬ T.Adj x w at hxw
  change Δ.Adj x w ∧ ¬ T.Adj x w at hxwΔ
  have hwz : w ≠ z := by intro h; subst w; exact hz hw
  have hwΔ : Endpoint Δ w := by
    change Δ.degree w = 1
    rw [hother w hwz hxw.1.ne.symm]
    exact hw
  obtain ⟨u, hwu⟩ := (T.degree_pos_iff_exists_adj w).mp (by rw [hT.2 w]; omega)
  have hux : u ≠ x := by intro h; subst u; exact hxw.2 hwu.symm
  have hwuNew : ¬ Γ.Adj w u := by
    intro h
    exact hux (hw.unique_neighbor h hxw.1.symm)
  have hu : Endpoint Γ u := endpoint_of_blue hT hΓ hmax hw ⟨hwu, hwuNew⟩
  have huz : u ≠ z := by intro h; subst u; exact hz hu
  have huΔ : Endpoint Δ u := by
    change Δ.degree u = 1
    rw [hother u huz hux]
    exact hu
  have huwNew : ¬ Δ.Adj u w := by
    intro h
    exact hux (hwΔ.unique_neighbor h.symm hxwΔ.1.symm)
  have hs := swapAt_exchange (hreach.isState hΓ) huΔ (hT.1 hwu.symm)
    huwNew hxwΔ.1.symm hx2
  have hfinal : BySwaps G k Γ (exchange Δ u w x) :=
    hreach.trans (.single ⟨u, w, x, hs⟩)
  have hle := overlap_le_of_maximal hΓ hmax hfinal
  have hinc := q_exchange_blue_red T Δ ⟨hwu.symm, huwNew⟩
    ⟨hxwΔ.1.symm, fun h => hxwΔ.2 h.symm⟩
  omega

/-- After Case 2 is excluded, an endpoint's occupied edge is black.
There is deliberately no restriction on the black neighbor's degree. -/
lemma endpoint_edge_mem_T {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hlong : LongCycles T k)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    {x y : V} (hx : Endpoint Γ x) (hxy : Γ.Adj x y) : T.Adj x y := by
  by_contra hn
  exact no_caseTwo hT hΓ hlong hmax x ⟨hx, y, hxy, hn⟩

end Samc
