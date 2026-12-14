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

public import LeanPool.Samc.EdgeSwapsCycleGraph
public import LeanPool.Samc.GapTransportInduction
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Gap transport along paths of a two-factor -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Every simple path in F contains both F-edges at each interior vertex.
Thus the interior-edge hypothesis of 2.6 is automatic for states inside F,
as silently used by each of the cycle-path applications in Lemma 2.7. -/
lemma factor_path_interior {G F Γ : SimpleGraph V} (hF : IsTwoFactor G F)
    (hsub : Γ ≤ F) {a b : V} (P : F.Walk a b) (hp : P.IsPath) :
    InteriorEdgesContained Γ P := by
  intro v hv hva hvb w hvw
  obtain ⟨i, hi, hbound⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi0 : i ≠ 0 := by intro h; subst i; exact hva (by simpa using hi.symm)
  have hilt : i < P.length := by
    have hine : i ≠ P.length := by intro h; subst i; exact hvb (by simpa using hi.symm)
    omega
  have hcard : (P.toSubgraph.neighborSet v).ncard = 2 := by
    rw [← hi]
    exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt
  have heq : P.toSubgraph.neighborSet v = F.neighborSet v :=
    Set.eq_of_subset_of_ncard_le (P.toSubgraph.neighborSet_subset v) (by
      rw [hcard, F.ncard_neighborSet v, hF.2 v])
  have hw : w ∈ P.toSubgraph.neighborSet v := heq ▸ hsub hvw
  exact Walk.adj_toSubgraph_iff_mem_edges.mp hw

/-- Transport along a specified F-path, returning a new gap set in F.
This is the precise application of 2.6 used once the paths in the first
paragraph of Lemma 2.7 have been selected. -/
lemma transport_on_factor_path {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    {a b : V} (P : F.Walk a b) (hp : P.IsPath)
    (e₀ f : Sym2 V) (hfirst : P.edges.head? = some e₀)
    (hlast : P.edges.getLast? = some f) (hgap : ¬ Occupied Γ e₀)
    (hf : Occupied Γ f) (d : V) (hguard : Γ.Adj b d) (hguard_ne : s(b, d) ≠ f) :
    ∃ D', IsGapSet G F k D' ∧ f ∈ D' ∧
      BySwapsWithin G k P.edgeSet Γ (removeEdges F D') := by
  have ha : Endpoint Γ a := by
    cases P with
    | nil => simp at hfirst
    | @cons a v b hav R =>
      have heq : s(a, v) = e₀ := by simpa using hfirst
      have hn : ¬ Occupied Γ s(a, v) := heq ▸ hgap
      exact (endpoints_of_factor_gap hF hΓ hsub hav hn).1
  have hinside := factor_path_interior hF hsub P hp
  have hinsideG : InteriorEdgesContained Γ (P.mapLe hF.1) := by
    simpa [InteriorEdgesContained, Walk.edgeSet] using hinside
  obtain ⟨Δ, hΔ, hr, _, htarget⟩ := gap_transport_first_double_induction hΓ
    (P.mapLe hF.1) (by simpa using hp) e₀ f (by simpa using hfirst)
    (by simpa using hlast) hgap ha hf d hguard hguard_ne hinsideG
  have hrP : BySwapsWithin G k P.edgeSet Γ Δ := by simpa using hr
  have hΔsub : Δ ≤ F := hrP.le_factor P.edgeSet_subset_edgeSet hsub
  let D' := F.edgeFinset \ Δ.edgeFinset
  obtain ⟨hD', heq⟩ := gapSet_of_state_le_factor hF hΔ hΔsub
  refine ⟨D', hD', ?_, heq ▸ hrP⟩
  exact Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
    (SimpleGraph.edgeSet_mono hsub hf), fun h => htarget.2 (SimpleGraph.mem_edgeFinset.mp h)⟩

end Samc
