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

public import Mathlib.Topology.MetricSpace.Similarity

/-!
# Congruence of subsets

Two subsets of pseudometric spaces are congruent if a bijection preserves distances.
-/

@[expose] public section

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
  ⟨Equiv.Set.image f X hinj, fun x₁ x₂ ↦ (hf x₁.val x₂.val).symm⟩

end CongruenceSimilarity

end Set

/-! ## Section 2: Johnson Configurations `J(n, 2)` and Their Full-Dimensional Embeddings -/

/-! ## Section 3: Classical Absolute Bounds (Bannai–Stanton, DGS, and Musin) -/

namespace Set

section AbsoluteBounds

/-! ### 3.1 Bannai–Stanton / Blokhuis Euclidean Bound -/

/-! ### 3.2 Delsarte–Goethals–Seidel and Musin Spherical Bounds -/

end AbsoluteBounds

end Set

/-! ## Section 4: Extremal Functions and Nontrivial Witnesses -/
