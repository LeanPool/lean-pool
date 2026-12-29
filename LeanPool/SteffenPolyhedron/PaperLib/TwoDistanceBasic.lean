/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Euclidean/TwoDistance/Basic.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Similarity

import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph

/-!
# Two-Distance Sets, Johnson Configurations, and Classical Absolute Bounds

Foundational predicates, symmetry invariants, canonical Johnson configurations, classical
polynomial-method absolute upper bounds (Bannai–Stanton / Blokhuis, Delsarte–Goethals–Seidel,
Musin), and extremal size functions for Euclidean two-distance sets.
-/

@[expose] public section

open scoped InnerProductSpace

/-! ## Section 1: Distance, Congruence, Similarity, and Sphericity Predicates -/

namespace Set

section CongruenceSimilarity

variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- Two subsets `X ⊆ E` and `Y ⊆ F` are **congruent** if a bijection `X ≃ Y` preserves distances. -/
def AreCongruent (X : Set E) (Y : Set F) : Prop :=
  ∃ e : X ≃ Y, Congruent (fun x : X ↦ (x : E)) (fun x : X ↦ (e x : F))

theorem areCongruent_def (X : Set E) (Y : Set F) :
    X.AreCongruent Y ↔
      ∃ e : X ≃ Y, Congruent (fun x : X ↦ (x : E)) (fun x : X ↦ (e x : F)) := Iff.rfl

theorem AreCongruent.symm {X : Set E} {Y : Set F} (h : X.AreCongruent Y) : Y.AreCongruent X :=
  let ⟨e, he⟩ := h; ⟨e.symm, fun y₁ y₂ ↦ by simpa using (he (e.symm y₁) (e.symm y₂)).symm⟩

theorem AreCongruent.of_isometry {X : Set E} {f : E → F}
    (hf : Isometry f) (hinj : Function.Injective f) : X.AreCongruent (f '' X) :=
  ⟨Equiv.Set.image f X hinj, fun x₁ x₂ ↦ (hf x₁.1 x₂.1).symm⟩

end CongruenceSimilarity

section NormedPredicates

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

end NormedPredicates

section InnerProductSpherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end InnerProductSpherical

end Set

/-! ## Section 2: Johnson Configurations `J(n, 2)` and Their Full-Dimensional Embeddings -/

namespace EuclideanSpace

end EuclideanSpace

/-! ## Section 3: Classical Absolute Bounds (Bannai–Stanton, DGS, and Musin) -/

namespace Set

section AbsoluteBounds

/-! ### 3.1 Bannai–Stanton / Blokhuis Euclidean Bound -/

/-! ### 3.2 Delsarte–Goethals–Seidel and Musin Spherical Bounds -/

end AbsoluteBounds

end Set

/-! ## Section 4: Extremal Functions and Nontrivial Witnesses -/

namespace EuclideanSpace

/-! ### Nontrivial Positive and Negative Witnesses -/

end EuclideanSpace
