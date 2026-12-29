/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/SurfaceTriangulation/Orientability.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.SurfaceTriangulationBasic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import LeanPool.SteffenPolyhedron.PaperLib.FaceVectorBasic

/-!
# Order-Free Combinatorial Orientability, Surface Types, and the Euler Bound

Order-free combinatorial orientability for abstract simplicial complexes, its equivalence with
`IsOrientablePseudomanifold 2` on linearly ordered surface triangulations, combinatorial
surface-type predicates (sphere, disk, projective plane, Möbius band, torus), and the (Lean with
standard axioms) spanning-tree/dual-graph proof that every closed surface triangulation satisfies
$\chi(K) \le 2$.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Order-free combinatorial orientability -/

section CombinatorialOrientability

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- An abstract simplicial complex `K` is combinatorially orientable in dimension `2` if there
exists an alternating boolean orientation `o : ι → ι → ι → Bool` on ordered triples of its
$2$-simplices assigning opposite orientations across every shared edge. -/
def IsCombinatoriallyOrientable (K : AbstractSimplicialComplex ι) : Prop :=
  ∃ o : ι → ι → ι → Bool,
    (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) →
      o b a c = !o a b c ∧ o a c b = !o a b c) ∧
    (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
      (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) → (∃ τ ∈ K, (τ : Set ι) = {a, b, d}) →
      o a b c ≠ o a b d)

@[simp, grind =]
theorem isCombinatoriallyOrientable_iff :
    K.IsCombinatoriallyOrientable ↔
      ∃ o : ι → ι → ι → Bool,
        (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) →
          o b a c = !o a b c ∧ o a c b = !o a b c) ∧
        (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
          (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) → (∃ τ ∈ K, (τ : Set ι) = {a, b, d}) →
          o a b c ≠ o a b d) := by rfl

theorem isCombinatoriallyOrientable_iff_finset [DecidableEq ι] :
    K.IsCombinatoriallyOrientable ↔
      ∃ o : ι → ι → ι → Bool,
        (∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
          o b a c = !o a b c ∧ o a c b = !o a b c) ∧
        (∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
          ({a, b, c} : Finset ι) ∈ K → ({a, b, d} : Finset ι) ∈ K → o a b c ≠ o a b d) := by
  have htriple : ∀ a b c : ι, (∃ σ ∈ K, (σ : Set ι) = {a, b, c}) ↔ ({a, b, c} : Finset ι) ∈ K :=
    fun a b c ↦ ⟨fun ⟨σ, hσ, hset⟩ ↦ by
      rwa [← Finset.coe_inj.mp (by simpa using hset : (σ : Set ι) = ↑({a, b, c} : Finset ι))],
      fun h ↦ ⟨{a, b, c}, h, by simp⟩⟩
  simp_rw [isCombinatoriallyOrientable_iff, htriple]

end CombinatorialOrientability

/-! ### 2. Combinatorial surface-type predicates -/

section SurfaceTypes

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- A combinatorial sphere triangulation: closed, orientable, with $\chi(K) = 2$. -/
def IsSphereTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsClosedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 2

@[simp, grind =]
theorem isSphereTriangulation_iff : K.IsSphereTriangulation ↔
    K.IsClosedSurfaceTriangulation ∧ K.IsCombinatoriallyOrientable ∧ K.eulerChar = 2 := by rfl

end SurfaceTypes

/-! ### 3. Elementary Euler characteristic upper bound ($\chi(K) \le 2$) -/

section EulerBound

variable {ι : Type*}

end EulerBound
end AbstractSimplicialComplex
