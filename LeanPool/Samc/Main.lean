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

public import LeanPool.Samc.MainBasics
public import LeanPool.Samc.Completion
public import LeanPool.Samc.FIsT
public import LeanPool.Samc.GapStates

/-! # Uniqueness of the maximal swap neighborhood -/

public section

namespace Samc

universe u

/-- Steps (i) and (ii) of the paper's proof: completion gives F minus D,
then Lemma 2.8 identifies F with T. -/
lemma maximalNeighborhood_eq_gapState {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (N : Set (SimpleGraph V)) (hN : IsMaximalNeighborhood G T k N) :
    ∃ D, IsGapSet G T k D ∧ N = neighborhood G T k (removeEdges T D) := by
  obtain ⟨Γ, hΓ, rfl⟩ := hN.1
  obtain ⟨F, D, hF, hD, hDT, heq⟩ := lem_completion G T k hsetup Γ hΓ hN
  have hFT := lem_F_is_T G T k hsetup F hF D hD hDT Γ heq hN
  subst F
  exact ⟨D, hD, congrArg (neighborhood G T k) heq⟩

/-- Theorem 2.4 (`thm:main`):
"Let G be a simple and connected bipartite graph containing a 2-factor T
with each cycle in T of size greater than 2k. Then, there is a unique maximal
neighborhood N(T \ D) on the graph O_k(G)."

D is existential, consists of k T-edges, and T \ D must be a state.
Uniqueness is of the maximal SET among ALL neighborhoods, not of D and
not merely among neighborhoods already known to have the gap-state form. -/
theorem thm_main {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k) :
    ∃ D : Finset (Sym2 V), IsGapSet G T k D ∧
      IsMaximalNeighborhood G T k (neighborhood G T k (removeEdges T D)) ∧
      ∀ N : Set (SimpleGraph V), IsMaximalNeighborhood G T k N →
        N = neighborhood G T k (removeEdges T D) := by
  obtain ⟨D₀, hD₀⟩ := hsetup.exists_gapSet
  obtain ⟨N, hN, _⟩ := exists_maximalNeighborhood_containing (T := T) hD₀.2.2
  obtain ⟨D, hD, heq⟩ := maximalNeighborhood_eq_gapState G T k hsetup N hN
  refine ⟨D, hD, heq ▸ hN, ?_⟩
  intro N' hN'
  obtain ⟨D', hD', heq'⟩ := maximalNeighborhood_eq_gapState G T k hsetup N' hN'
  rw [heq']
  exact neighborhood_eq_of_reachable_of_q_eq
    (lem_gap_states_connected G T k hsetup D' D hD' hD) (q_gapSet_eq hD' hD)

/-- Review-requested additional form of Theorem 2.4: every admissible gap
set D of T represents the same unique maximal neighborhood. Its proof must
use 2.5, 2.8 and 2.9, as in the paper. -/
theorem thm_main_for_gapSet {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D) :
    IsMaximalNeighborhood G T k (neighborhood G T k (removeEdges T D)) ∧
      ∀ N : Set (SimpleGraph V), IsMaximalNeighborhood G T k N →
        N = neighborhood G T k (removeEdges T D) := by
  obtain ⟨D₀, hD₀, hmax, hunique⟩ := thm_main G T k hsetup
  have heq := neighborhood_eq_of_reachable_of_q_eq
    (lem_gap_states_connected G T k hsetup D₀ D hD₀ hD) (q_gapSet_eq hD₀ hD)
  exact ⟨heq ▸ hmax, fun N hN => (hunique N hN).trans heq⟩

end Samc
