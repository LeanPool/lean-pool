/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/CliqueComplex.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# One-Skeleta, Whitney Clique Complexes, and No-Square Flag Complexes

This module develops the graph–flag adjunction between `1`-skeleton simple graphs and Whitney
clique complexes over arbitrary vertex types `ι` without finiteness or decidability assumptions,
characterizes flag closures and two-dimensional flag complexes, and formalizes Gromov's chordal
four-cycle (no-square) condition and flag-no-square simplicial complexes.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

section OneSkeleton

variable {ι : Type*}

/-- The `1`-skeleton simple graph of a simplicial precomplex `K` on `ι`, in which `u` and `v` are
adjacent if and only if `u ≠ v` and `{u, v}` is the underlying vertex set of a face of `K`. -/
def oneSkeleton (K : PreAbstractSimplicialComplex ι) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ ∃ σ ∈ K, (σ : Set ι) = {u, v}
  symm := ⟨fun u v ⟨hne, σ, hσ, hset⟩ ↦ ⟨hne.symm, σ, hσ, hset.trans (Set.pair_comm u v)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `K.oneSkeleton`: `u` and `v` are adjacent iff `u ≠ v` and
`{u, v}` is the underlying set of a face of `K`. -/
lemma oneSkeleton_adj_iff {K : PreAbstractSimplicialComplex ι} {u v : ι} :
    K.oneSkeleton.Adj u v ↔ u ≠ v ∧ ∃ σ ∈ K, (σ : Set ι) = {u, v} := Iff.rfl

/-- Over `[DecidableEq ι]`, `u` and `v` are adjacent in `K.oneSkeleton` iff `u ≠ v` and
`({u, v} : Finset ι) ∈ K`. -/
@[simp, grind =] theorem oneSkeleton_adj [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {u v : ι} :
    K.oneSkeleton.Adj u v ↔ u ≠ v ∧ ({u, v} : Finset ι) ∈ K := by
  rw [oneSkeleton_adj_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨{u, v}, h, by simp⟩⟩
  rintro ⟨σ, hσ, hset⟩
  have hcoe : (σ : Set ι) = (({u, v} : Finset ι) : Set ι) := by simpa using hset
  rwa [← Finset.coe_inj.mp hcoe]

end OneSkeleton
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section OneSkeleton

variable {ι : Type*}

/-- The `1`-skeleton simple graph of an abstract simplicial complex `K` on `ι`. -/
def oneSkeleton (K : AbstractSimplicialComplex ι) : SimpleGraph ι :=
  K.toPreAbstractSimplicialComplex.oneSkeleton

/-- Over `[DecidableEq ι]`, `u` and `v` are adjacent in `K.oneSkeleton` iff `u ≠ v` and
`({u, v} : Finset ι) ∈ K`. -/
@[simp, grind =] theorem oneSkeleton_adj [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {u v : ι} :
    K.oneSkeleton.Adj u v ↔ u ≠ v ∧ ({u, v} : Finset ι) ∈ K :=
  K.toPreAbstractSimplicialComplex.oneSkeleton_adj

end OneSkeleton
end AbstractSimplicialComplex

namespace SimpleGraph

section CliqueComplex

variable {ι κ μ : Type*}

end CliqueComplex
end SimpleGraph

namespace AbstractSimplicialComplex

section FlagClosureAndGaloisInsertion

variable {ι : Type*}

end FlagClosureAndGaloisInsertion
end AbstractSimplicialComplex

namespace SimpleGraph

section FunctorialityAndInduced

variable {ι κ μ : Type*} [DecidableEq κ] [DecidableEq μ]

variable {G : SimpleGraph ι} {H : SimpleGraph κ} {P : SimpleGraph μ}

namespace Hom

end Hom

end FunctorialityAndInduced

section ChordalFourCycles

variable {ι κ : Type*}

end ChordalFourCycles
end SimpleGraph

namespace AbstractSimplicialComplex

section TwoDimAndFlagNoSquare

variable {ι : Type*}

end TwoDimAndFlagNoSquare

section Witnesses

end Witnesses
end AbstractSimplicialComplex

namespace SimpleGraph

section CycleFourWitnesses

end CycleFourWitnesses
end SimpleGraph

namespace AbstractSimplicialComplex

section SeparationWitnesses

end SeparationWitnesses
end AbstractSimplicialComplex
