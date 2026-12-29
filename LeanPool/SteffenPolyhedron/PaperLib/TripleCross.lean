/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Euclidean/TripleCross.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Signed volumes and oriented triangular surfaces

The determinant formulas compute the signed volume of a tetrahedron and the signed
volume of a triangular pyramid with apex at the origin. A closed oriented triangular
surface has matching counts of each directed boundary edge and its reversal.
-/

@[expose] public section

namespace EuclideanGeometry
open Matrix
open scoped Matrix


/-- Signed volume $\frac{1}{6}\det(P_1 - P_0, P_2 - P_0, P_3 - P_0)$ of a tetrahedron. -/
noncomputable def signedTetVolume (P : Fin 4 → Fin 3 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * Matrix.det ![P 1 - P 0, P 2 - P 0, P 3 - P 0]

/-- Definitional unfolding of `EuclideanGeometry.signedTetVolume`. -/
theorem signedTetVolume_def (P : Fin 4 → Fin 3 → ℝ) :
    signedTetVolume P = (1 / 6 : ℝ) * Matrix.det ![P 1 - P 0, P 2 - P 0, P 3 - P 0] := rfl

/-- Signed volume $\frac{1}{6}\det(V_0, V_1, V_2)$ of the origin pyramid over triangle $V$. -/
noncomputable def signedTriOriginVol (V : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (1 / 6 : ℝ) * Matrix.det ![V 0, V 1, V 2]

/-- Definitional unfolding of `EuclideanGeometry.signedTriOriginVol`. -/
theorem signedTriOriginVol_def (V : Fin 3 → Fin 3 → ℝ) :
    signedTriOriginVol V = (1 / 6 : ℝ) * Matrix.det ![V 0, V 1, V 2] := rfl

/-- Combinatorial closed-surface (2-cycle) condition: every directed edge $(a, b)$ appears the same
number of times as its reversal $(b, a)$ across the boundary edges of `faces`. -/
def IsClosedTriSurface {ι : Type*} [DecidableEq ι] (faces : List (Fin 3 → ι)) : Prop :=
  ∀ a b : ι, (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (a, b) =
    (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (b, a)

@[simp, grind =] theorem isClosedTriSurface_iff {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} :
    IsClosedTriSurface faces ↔ ∀ a b : ι,
      (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (a, b) =
        (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (b, a) := Iff.rfl

end EuclideanGeometry
