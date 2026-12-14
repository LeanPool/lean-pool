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

public import LeanPool.Samc.Main

/-! # Connectivity of the SAMC state space -/

public section

namespace Samc

universe u

/-- Theorem 1.1 (`thm:samc-connected`):
"If G is a simple, connected, bipartite graph with a spanning subgraph F
which is a union of rings of length > 2k, SAMC is ergodic on fully packed
configurations inside G with k chains and an arbitrary number of rings."

The witness called F here in the paper is named T, as in Section 2.
The conclusion is exactly the requested reflexive-transitive closure of swaps.
The proof uses Theorem 2.4 and finiteness/maximal neighborhoods, as in
the paper's corollary proof. -/
theorem thm_samc_connected {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (hconnected : G.Connected) (hbipartite : G.IsBipartite)
    (hfactor : IsTwoFactor G T) (hlong : LongCycles T k)
    (Γ Γ' : SimpleGraph V) (hΓ : IsState G k Γ) (hΓ' : IsState G k Γ') :
    Relation.ReflTransGen (Swap G k) Γ Γ' := by
  let hsetup : StandingHypotheses G T k := ⟨hk, hconnected, hbipartite, hfactor, hlong⟩
  -- Finiteness puts each state in a maximal neighborhood.
  obtain ⟨A, hA, hsubA⟩ := exists_maximalNeighborhood_containing (T := T) hΓ
  obtain ⟨B, hB, hsubB⟩ := exists_maximalNeighborhood_containing (T := T) hΓ'
  have hΓA : Γ ∈ A := hsubA ⟨hΓ, le_rfl, .refl⟩
  have hΓ'B : Γ' ∈ B := hsubB ⟨hΓ', le_rfl, .refl⟩
  -- Theorem 2.4 identifies these two maximal neighborhoods.
  obtain ⟨D, _, _, hunique⟩ := thm_main G T k hsetup
  have hAB : A = B := (hunique A hA).trans (hunique B hB).symm
  have hΓ'A : Γ' ∈ A := hAB.symm ▸ hΓ'B
  -- Membership connects both states to the center, with no intermediate q bound.
  obtain ⟨Δ, _, heq⟩ := hA.1
  rw [heq] at hΓA hΓ'A
  exact hΓA.2.2.reverse.trans hΓ'A.2.2

-- Trust audit: the numbered results still inherit any unfinished dependencies.

end Samc
