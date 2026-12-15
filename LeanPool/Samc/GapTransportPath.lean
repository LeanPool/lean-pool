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

public import LeanPool.Samc.GapTransportBasics

/-! # Path and incidence lemmas for gap transport -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] in
/-- A vertex outside a walk cannot be incident to one of its edges. -/
lemma path_edge_not_incident {G : SimpleGraph V} {a b v : V} (P : G.Walk a b)
    (hv : v ∉ P.support) (w : V) : s(v, w) ∉ P.edgeSet := by
  exact fun h => hv (P.fst_mem_support_of_mem_edges h)

omit [Fintype V] in
/-- Restricting to a suffix of a simple path preserves the condition on its
interior occupied edges. Removing the old first edge affects no new interior. -/
lemma InteriorEdgesContained.tail {G Γ : SimpleGraph V} {a b z : V}
    (hab : G.Adj a b) (P : G.Walk b z) (hp : (P.cons hab).IsPath)
    (hinside : InteriorEdgesContained Γ (P.cons hab)) : InteriorEdgesContained Γ P := by
  have ha := (Walk.cons_isPath_iff hab P).mp hp |>.2
  intro v hv hvb hvz w hvw
  have hva : v ≠ a := by intro h; subst v; exact ha hv
  have he := hinside v (by simp [hv]) hva hvz w hvw
  rw [Walk.edgeSet_cons, Set.mem_insert_iff] at he
  rcases he with he | he
  · rcases Sym2.eq_iff.mp he with he | he
    · exact (hva he.1).elim
    · exact (hvb he.1).elim
  · exact he

/-- Swaps confined to a path preserve its interior-edge condition. -/
lemma BySwapsWithin.interior {G Γ Δ : SimpleGraph V} {k : ℕ} {a b : V}
    (P : G.Walk a b) (h : BySwapsWithin G k P.edgeSet Γ Δ)
    (hinside : InteriorEdgesContained Γ P) : InteriorEdgesContained Δ P := by
  intro v hv hva hvb w hvw
  by_contra he
  exact he (hinside v hv hva hvb w ((h.occupied_outside he).mp hvw))

omit [Fintype V] in
/-- At the first interior vertex, every occupied neighbor is one of the
two neighboring path vertices. This is the paper's interior-edge hypothesis
in the local form needed to find the first doubly occupied position. -/
lemma first_interior_neighbors {G Γ : SimpleGraph V} {a b c z : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (P : G.Walk c z)
    (hp : ((P.cons hbc).cons hab).IsPath)
    (hinside : InteriorEdgesContained Γ ((P.cons hbc).cons hab)) :
    ∀ w, Γ.Adj b w → w = a ∨ w = c := by
  have htail := (Walk.cons_isPath_iff hab _).mp hp |>.1
  have hb := (Walk.cons_isPath_iff hbc P).mp htail |>.2
  have hbz : b ≠ z := by intro h; subst z; exact hb P.end_mem_support
  intro w hbw
  have he := hinside b (by simp) hab.ne.symm hbz w hbw
  rw [Walk.edgeSet_cons, Set.mem_insert_iff] at he
  rcases he with he | he
  · rcases Sym2.eq_iff.mp he with he | he
    · exact (hab.ne he.1.symm).elim
    · exact Or.inl he.2
  · exact Or.inr (by simpa using htail.eq_snd_of_mem_edges he)

/-- A gap is followed by an occupied edge, and their common vertex is an
endpoint. In particular consecutive gaps cannot occur in the transport path. -/
lemma endpoint_after_path_gap {G Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) {a b c z : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (P : G.Walk c z)
    (hp : ((P.cons hbc).cons hab).IsPath)
    (hinside : InteriorEdgesContained Γ ((P.cons hbc).cons hab))
    (hgap : ¬ Γ.Adj a b) : Γ.Adj b c ∧ Endpoint Γ b := by
  have hn := first_interior_neighbors hab hbc P hp hinside
  have hpos : 0 < Γ.degree b := by rcases hΓ.2.1 b with h | h <;> omega
  obtain ⟨w, hw⟩ := (Γ.degree_pos_iff_exists_adj b).mp hpos
  have hbcΓ : Γ.Adj b c := by
    rcases hn w hw with h | h
    · subst w; exact (hgap hw.symm).elim
    · simpa [h] using hw
  refine ⟨hbcΓ, SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨c, hbcΓ, ?_⟩⟩
  intro w hw
  rcases hn w hw with h | h
  · subst w; exact (hgap hw.symm).elim
  · exact h

/-- The other end of an interior gap is also an endpoint: its only occupied
neighbor is the preceding path vertex. This supplies the acting endpoints
for the later gaps in an alternating run. -/
lemma endpoint_before_path_gap {G Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) {a b c z : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (P : G.Walk c z)
    (hp : ((P.cons hbc).cons hab).IsPath)
    (hinside : InteriorEdgesContained Γ ((P.cons hbc).cons hab))
    (hgap : ¬ Γ.Adj b c) : Γ.Adj a b ∧ Endpoint Γ b := by
  have hn := first_interior_neighbors hab hbc P hp hinside
  have hpos : 0 < Γ.degree b := by rcases hΓ.2.1 b with h | h <;> omega
  obtain ⟨w, hw⟩ := (Γ.degree_pos_iff_exists_adj b).mp hpos
  have hbaΓ : Γ.Adj b a := by
    rcases hn w hw with h | h
    · simpa [h] using hw
    · subst w; exact (hgap hw).elim
  refine ⟨hbaΓ.symm, SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨a, hbaΓ, ?_⟩⟩
  intro w hw
  rcases hn w hw with h | h
  · exact h
  · subst w; exact (hgap hw).elim

omit [Fintype V] in
/-- Reversing the path leaves the interior-edge condition unchanged. -/
lemma InteriorEdgesContained.reverse {G Γ : SimpleGraph V} {a b : V}
    {P : G.Walk a b} (h : InteriorEdgesContained Γ P) :
    InteriorEdgesContained Γ P.reverse := by
  intro v hv hvb hva w hvw
  simpa using h v (by simpa using hv) hva hvb w hvw

omit [Fintype V] in
/-- The suffix used in the first-double induction inherits containment. -/
lemma InteriorEdgesContained.append_right {G Γ : SimpleGraph V} {a u b : V}
    (Q : G.Walk a u) (R : G.Walk u b) (hp : (Q.append R).IsPath)
    (h : InteriorEdgesContained Γ (Q.append R)) : InteriorEdgesContained Γ R := by
  induction Q with
  | nil => simpa using h
  | cons hadj Q ih =>
    exact ih R ((Walk.cons_isPath_iff hadj _).mp hp).1 (h.tail hadj _ hp)

omit [Fintype V] in
/-- The alternating prefix also inherits the interior-edge condition. -/
lemma InteriorEdgesContained.append_left {G Γ : SimpleGraph V} {a u b : V}
    (Q : G.Walk a u) (R : G.Walk u b) (hp : (Q.append R).IsPath)
    (h : InteriorEdgesContained Γ (Q.append R)) : InteriorEdgesContained Γ Q := by
  have hr : InteriorEdgesContained Γ (R.reverse.append Q.reverse) := by
    simpa using h.reverse
  have hpr : (R.reverse.append Q.reverse).IsPath := by simpa using hp.reverse
  simpa using (hr.append_right _ _ hpr).reverse

/-- When the prefix transport leaves its last edge uv empty, u is an
endpoint. This verifies the starting-endpoint hypothesis for the induction. -/
lemma endpoint_at_last_path_gap {G Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) {a u v : V} (Q : G.Walk a u) (huv : G.Adj u v)
    (hQ : ¬ Q.Nil) (hp : (Q.concat huv).IsPath)
    (hinside : InteriorEdgesContained Γ (Q.concat huv)) (hgap : ¬ Γ.Adj u v) :
    Endpoint Γ u := by
  have hr : (Q.reverse.cons huv.symm).IsPath := by simpa using hp.reverse
  have hi : InteriorEdgesContained Γ (Q.reverse.cons huv.symm) := by
    simpa using hinside.reverse
  have hn : ¬ Q.reverse.Nil := by simpa using hQ
  cases heq : Q.reverse with
  | nil => exact (hn (heq ▸ Walk.Nil.nil)).elim
  | cons hw R =>
    rw [heq] at hr hi
    exact (endpoint_after_path_gap hΓ huv.symm hw R hr hi (fun h => hgap h.symm)).2

end Samc
