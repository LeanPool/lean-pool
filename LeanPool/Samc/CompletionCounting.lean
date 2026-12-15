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

public import LeanPool.Samc.SwapBasics

/-! # Neighbor and edge counts used in completion -/

@[expose] public section
noncomputable section

namespace Samc

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Replacing a red edge by a blue edge raises overlap by exactly one. -/
lemma q_exchange_blue_red (T Γ : SimpleGraph V) {x y z : V}
    (hblue : Blue T Γ s(x, y)) (hred : Red T Γ s(y, z)) :
    q T (exchange Γ x y z) = q T Γ + 1 := by
  have hxy : T.Adj x y := hblue.1
  have hi : (exchange Γ x y z).edgeFinset ∩ T.edgeFinset =
      insert s(x, y) (Γ.edgeFinset ∩ T.edgeFinset) := by
    ext e
    simp only [Finset.mem_inter, SimpleGraph.mem_edgeFinset, Finset.mem_insert]
    rw [exchange_edgeSet Γ hxy.ne]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hnew : e = s(x, y)
    · subst e
      simp [show s(x, y) ∈ T.edgeSet from hblue.1]
    by_cases hold : e = s(y, z)
    · subst e
      simp [show s(y, z) ∉ T.edgeSet from hred.2, hnew]
    · simp [hnew, hold]
  unfold q
  rw [hi, Finset.card_insert_of_notMem]
  simp [show s(x, y) ∉ Γ.edgeSet from hblue.2]

/-- The local improving-swap contradiction used twice in the crossing count.
If an endpoint sees a blue edge to y, every red neighbor of y is an endpoint. -/
lemma red_neighbor_endpoint_of_blue {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    {x y z : V} (hx : Endpoint Γ x)
    (hblue : Blue T Γ s(x, y)) (hred : Red T Γ s(y, z)) : Endpoint Γ z := by
  by_contra hz
  have hz2 : Γ.degree z = 2 := (hΓ.2.1 z).resolve_left hz
  have hs := swapAt_exchange hΓ hx (hT.1 hblue.1) hblue.2 hred.1 hz2
  have hle := overlap_le_of_maximal hΓ hmax
    (Relation.ReflTransGen.single (show Swap G k Γ (exchange Γ x y z) from ⟨x, y, z, hs⟩))
  have hq := q_exchange_blue_red T Γ hblue hred
  omega

/-- The incident blue and red counts differ by the difference of total degrees. -/
lemma color_degree_balance (T Γ : SimpleGraph V) (v : V) :
    (countedNeighbors (T \ Γ) v).card + Γ.degree v =
      (countedNeighbors (Γ \ T) v).card + T.degree v := by
  rw [← card_countedNeighbors Γ v, ← card_countedNeighbors T v,
    countedNeighbors_sdiff, countedNeighbors_sdiff,
    Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]

/-- Crossing edges of A, counted once, at their Γ-endpoint. -/
def crossingCount (A Γ : SimpleGraph V) : ℕ :=
  ∑ x : V, if Endpoint Γ x then
    ((countedNeighbors A x).filter (fun y => ¬ Endpoint Γ y)).card else 0

/-- The same crossing edges counted at their non-endpoints. This is the
 double count used when passing from the first to the second count in 2.5. -/
lemma crossingCount_at_nonendpoints (A Γ : SimpleGraph V) :
    crossingCount A Γ = ∑ y : V, if Endpoint Γ y then 0 else
      ((countedNeighbors A y).filter (Endpoint Γ)).card := by
  have hfilter (x : V) (p : V → Prop) [DecidablePred p] :
      ((countedNeighbors A x).filter p).card =
        ∑ y : V, if A.Adj x y ∧ p y then 1 else 0 := by
    simp [countedNeighbors, Finset.filter_filter]
  calc
    crossingCount A Γ = ∑ x : V, ∑ y : V,
        if Endpoint Γ x ∧ ¬ Endpoint Γ y ∧ A.Adj x y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Endpoint Γ x
      · simp [hx, hfilter, and_comm]
      · simp [hx]
    _ = ∑ y : V, if Endpoint Γ y then 0 else
        ((countedNeighbors A y).filter (Endpoint Γ)).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : Endpoint Γ y
      · simp [hy]
      · simp [hy, hfilter, A.adj_comm, and_comm]

/-- First count of 2.5: blue crossing edges at a non-endpoint y are no more
numerous than red crossing edges at y. -/
lemma blue_crossing_count_at_nonendpoint {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    (y : V) (hy : ¬ Endpoint Γ y) :
    ((countedNeighbors (T \ Γ) y).filter (Endpoint Γ)).card ≤
      ((countedNeighbors (Γ \ T) y).filter (Endpoint Γ)).card := by
  by_cases hzero : ((countedNeighbors (T \ Γ) y).filter (Endpoint Γ)).card = 0
  · rw [hzero]; exact Nat.zero_le _
  obtain ⟨x, hxmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
  obtain ⟨hxblue, hx⟩ := Finset.mem_filter.mp hxmem
  have hxy : Blue T Γ s(x, y) := by
    have ha := (mem_countedNeighbors _ _ _).mp hxblue
    exact ⟨ha.1.symm, fun h => ha.2 h.symm⟩
  have hred : (countedNeighbors (Γ \ T) y).filter (Endpoint Γ) =
      countedNeighbors (Γ \ T) y := by
    apply Finset.filter_eq_self.mpr
    intro z hz
    have ha := (mem_countedNeighbors _ _ _).mp hz
    exact red_neighbor_endpoint_of_blue hT hΓ hmax hx hxy ⟨ha.1, ha.2⟩
  rw [hred]
  have hbalance := color_degree_balance T Γ y
  have hy2 : Γ.degree y = 2 := (hΓ.2.1 y).resolve_left hy
  have hT2 := hT.2 y
  have hle := Finset.card_filter_le (countedNeighbors (T \ Γ) y) (Endpoint Γ)
  omega

/-- The first global inequality of the paper: b ≤ r. -/
lemma blue_crossing_count_le_red {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    crossingCount (T \ Γ) Γ ≤ crossingCount (Γ \ T) Γ := by
  rw [crossingCount_at_nonendpoints, crossingCount_at_nonendpoints]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : Endpoint Γ y
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    exact blue_crossing_count_at_nonendpoint hT hΓ hmax y hy

/-- Second count of 2.5: an endpoint seeing a red crossing edge has two blue
edges, both crossing. The forbidden improving move acts at the far endpoint
of a hypothetical non-crossing blue edge, not at x. -/
lemma twice_red_crossing_count_at_endpoint {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    (x : V) (hx : Endpoint Γ x) :
    2 * ((countedNeighbors (Γ \ T) x).filter (fun y => ¬ Endpoint Γ y)).card ≤
      ((countedNeighbors (T \ Γ) x).filter (fun y => ¬ Endpoint Γ y)).card := by
  by_cases hzero : ((countedNeighbors (Γ \ T) x).filter (fun y => ¬ Endpoint Γ y)).card = 0
  · rw [hzero]; simp
  obtain ⟨y, hymem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
  obtain ⟨hyred, hy⟩ := Finset.mem_filter.mp hymem
  have hxy := (mem_countedNeighbors _ _ _).mp hyred
  have hblue : (countedNeighbors (T \ Γ) x).filter (fun z => ¬ Endpoint Γ z) =
      countedNeighbors (T \ Γ) x := by
    apply Finset.filter_eq_self.mpr
    intro z hz hzend
    have hxz := (mem_countedNeighbors _ _ _).mp hz
    have hzx : Blue T Γ s(z, x) := ⟨hxz.1.symm, fun h => hxz.2 h.symm⟩
    exact hy (red_neighbor_endpoint_of_blue hT hΓ hmax hzend hzx ⟨hxy.1, hxy.2⟩)
  rw [hblue]
  have hredle : (countedNeighbors (Γ \ T) x).card ≤ Γ.degree x := by
    rw [← card_countedNeighbors Γ x]
    apply Finset.card_le_card
    intro z hz
    exact (mem_countedNeighbors _ _ _).mpr ((mem_countedNeighbors _ _ _).mp hz).1
  have hredpos := Finset.card_pos.mpr ⟨y, hyred⟩
  have hfilterle := Finset.card_filter_le (countedNeighbors (Γ \ T) x)
    (fun y => ¬ Endpoint Γ y)
  have hbalance := color_degree_balance T Γ x
  have hT2 := hT.2 x
  change Γ.degree x = 1 at hx
  omega

/-- The second global inequality of the paper: 2r ≤ b. -/
lemma twice_red_crossing_count_le_blue {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    2 * crossingCount (Γ \ T) Γ ≤ crossingCount (T \ Γ) Γ := by
  unfold crossingCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : Endpoint Γ x
  · simp only [hx, ↓reduceIte]
    exact twice_red_crossing_count_at_endpoint hT hΓ hmax x hx
  · simp [hx]

/-- The paper's two counts force b = r = 0. -/
lemma colored_crossing_counts_zero {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    crossingCount (T \ Γ) Γ = 0 ∧ crossingCount (Γ \ T) Γ = 0 := by
  have hbr := blue_crossing_count_le_red hT hΓ hmax
  have hrb := twice_red_crossing_count_le_blue hT hΓ hmax
  omega

lemma crossingCount_pos_of_adj {A Γ : SimpleGraph V} {x y : V}
    (hxy : A.Adj x y) (hx : Endpoint Γ x) (hy : ¬ Endpoint Γ y) :
    0 < crossingCount A Γ := by
  have hpos : 0 < ((countedNeighbors A x).filter (fun z => ¬ Endpoint Γ z)).card := by
    apply Finset.card_pos.mpr
    exact ⟨y, by simp [hxy, hy]⟩
  have hle := Finset.single_le_sum
    (f := fun v => if Endpoint Γ v then
      ((countedNeighbors A v).filter (fun z => ¬ Endpoint Γ z)).card else 0)
    (fun v (_ : v ∈ (Finset.univ : Finset V)) => Nat.zero_le _)
    (Finset.mem_univ x)
  simp only [hx, ↓reduceIte] at hle
  exact hpos.trans_le hle

/-- First paragraph of Lemma 2.5: no red or blue edge crosses from an
endpoint to a non-endpoint. This follows by the two counts, not a shortcut. -/
theorem no_colored_crossing {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    (e : Sym2 V) (hcolor : Blue T Γ e ∨ Red T Γ e) : ¬ Crossing G Γ e := by
  rintro ⟨x, y, rfl, _, hx, hy⟩
  obtain ⟨hb, hr⟩ := colored_crossing_counts_zero hT hΓ hmax
  rcases hcolor with hblue | hred
  · have hp := crossingCount_pos_of_adj (A := T \ Γ)
      (show (T \ Γ).Adj x y from ⟨hblue.1, hblue.2⟩) hx hy
    omega
  · have hp := crossingCount_pos_of_adj (A := Γ \ T)
      (show (Γ \ T).Adj x y from ⟨hred.1, hred.2⟩) hx hy
    omega

/-- Blue edges at endpoints have an endpoint at the other end. -/
lemma endpoint_of_blue {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    {x y : V} (hx : Endpoint Γ x) (hblue : Blue T Γ s(x, y)) : Endpoint Γ y := by
  by_contra hy
  exact no_colored_crossing hT hΓ hmax _ (Or.inl hblue) ⟨x, y, rfl, hT.1 hblue.1, hx, hy⟩

/-- Red edges at endpoints also have an endpoint at the other end. -/
lemma endpoint_of_red {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ))
    {x y : V} (hx : Endpoint Γ x) (hred : Red T Γ s(x, y)) : Endpoint Γ y := by
  by_contra hy
  exact no_colored_crossing hT hΓ hmax _ (Or.inr hred) ⟨x, y, rfl, hΓ.1 hred.1, hx, hy⟩

/-- Each odd-indexed swap along the T-path preserves overlap. -/
lemma q_exchange_T_edges (T Γ : SimpleGraph V) {x y z : V}
    (hxy : T.Adj x y) (hyz : T.Adj y z)
    (hnew : ¬ Γ.Adj x y) (hold : Γ.Adj y z) :
    q T (exchange Γ x y z) = q T Γ := by
  have hi : (exchange Γ x y z).edgeFinset ∩ T.edgeFinset =
      insert s(x, y) ((Γ.edgeFinset ∩ T.edgeFinset).erase s(y, z)) := by
    ext e
    simp only [Finset.mem_inter, SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase]
    rw [exchange_edgeSet Γ hxy.ne]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases he : e = s(x, y)
    · subst e
      simp [show s(x, y) ∈ T.edgeSet from hxy]
    · simp [he, and_comm, and_left_comm]
  have hmem : s(y, z) ∈ Γ.edgeFinset ∩ T.edgeFinset := by simp [hold, hyz]
  have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
  unfold q
  rw [hi, Finset.card_insert_of_notMem (by simp [hnew]), Finset.card_erase_of_mem hmem]
  omega

omit [Fintype V] in
/-- The path swaps change only T-edges, so every red edge is preserved. -/
lemma red_exchange_T_edges (T Γ : SimpleGraph V) {x y z : V}
    (hxy : T.Adj x y) (hyz : T.Adj y z) (e : Sym2 V) :
    Red T (exchange Γ x y z) e ↔ Red T Γ e := by
  unfold Red Occupied
  rw [exchange_edgeSet Γ hxy.ne]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases heNew : e = s(x, y)
  · subst e; simp [show s(x, y) ∈ T.edgeSet from hxy]
  by_cases heOld : e = s(y, z)
  · subst e; simp [show s(y, z) ∈ T.edgeSet from hyz]
  · simp [heNew, heOld]

end Samc
