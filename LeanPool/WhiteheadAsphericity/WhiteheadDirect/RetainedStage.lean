/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RetainedCW
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OrientedEdge

/-!
# The stage of a quotient with retained cells

Transport the quotient charts to the universal subtype used for stages.
Since the carrier is universal, all parameter values of a characteristic
map are unchanged by this transport. In particular it respects the two
orientations of every surviving edge.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.RetainedCW
universe u

variable {X Y : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] {q : C(X, Y)} {K : ℕ → Type u}
  {keep : ∀ n, K n → OldCell X n} (h : RetainedCW q K keep)

/-- The CW stage determined by the retained characteristic maps. -/
def stage : Stage.{u} where
  ambient := Y
  carrier := univ
  cw := h.cw
  dim := h.dimCW

theorem stageFinite : CWComplex.Finite h.stage.carrier := h.finiteCW

/-- Identify the target space with the carrier of its retained-cell CW stage. -/
def homeo : Y ≃ₜ h.stage.carrier := (Homeomorph.Set.univ Y).symm

/-- Project the source to the retained stage through the carrier homeomorphism. -/
def project : C(X,h.stage.carrier) :=
  ⟨h.homeo ∘ q,h.homeo.continuous.comp q.continuous⟩

theorem ontoProject : Function.Surjective h.project :=
  h.homeo.surjective.comp h.onto

/-- On any stage the internal chart agrees with the ambient chart at all
parameters where the latter takes values in the carrier. -/
theorem internal_value (A : Stage.{u}) (n : ℕ) (i : RelCWComplex.cell A.carrier n)
    (z : Fin n → ℝ) (hz : RelCWComplex.map n i z ∈ A.carrier) :
    letI := A.internal
    (RelCWComplex.map (C := (univ : Set A.carrier)) n i z).val = RelCWComplex.map n i z := by
  classical
  let := A.internal
  change (if hv : RelCWComplex.map n i z ∈ A.carrier then
      (⟨RelCWComplex.map n i z,hv⟩ : A.carrier)
    else ⟨_,RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩).val
      = RelCWComplex.map n i z
  rw [dite_eq_left hz]

theorem map_stage (n : ℕ) (i : K n) (z : Fin n → ℝ) :
    letI := h.stage.internal
    RelCWComplex.map (C := (univ : Set h.stage.carrier)) n i z =
      h.homeo (q (RelCWComplex.map n (keep n i) z)) := by
  let := h.stage.internal
  apply Subtype.ext
  exact internal_value h.stage n i z (mem_univ _)

theorem image_stage (n : ℕ) (i : K n) (S : Set (Fin n → ℝ)) :
    letI := h.stage.internal
    RelCWComplex.map (C := (univ : Set h.stage.carrier)) n i '' S =
      (h.homeo ∘ q) '' (RelCWComplex.map n (keep n i) '' S) := by
  let := h.stage.internal
  rw [Set.image_image]
  exact congrArg (fun f => f '' S) (funext (h.map_stage n i))

theorem frontier_stage (n : ℕ) (i : K n) :
    letI := h.stage.internal
    RelCWComplex.cellFrontier (C := (univ : Set h.stage.carrier)) n i =
      (h.homeo ∘ q) '' RelCWComplex.cellFrontier n (keep n i) :=
  h.image_stage n i (sphere 0 1)

theorem open_stage (n : ℕ) (i : K n) :
    letI := h.stage.internal
    RelCWComplex.openCell (C := (univ : Set h.stage.carrier)) n i =
      (h.homeo ∘ q) '' RelCWComplex.openCell n (keep n i) :=
  h.image_stage n i (ball 0 1)

theorem closed_stage (n : ℕ) (i : K n) :
    letI := h.stage.internal
    RelCWComplex.closedCell (C := (univ : Set h.stage.carrier)) n i =
      (h.homeo ∘ q) '' RelCWComplex.closedCell n (keep n i) :=
  h.image_stage n i (closedBall 0 1)

theorem oriented [T2Space X] (i : K 1) (b : Bool) (t : I) :
    letI := h.stage.internal
    EdgeMap.oriented (X := h.stage.carrier) i b t =
      h.homeo (q (EdgeMap.oriented (keep 1 i) b t)) := by
  let := h.stage.internal
  cases b with
  | false => exact h.map_stage 1 i (TwoSphere.pack (fun _ : Fin 1 => unitInterval.symm t)).val
  | true => exact h.map_stage 1 i (TwoSphere.pack (fun _ : Fin 1 => t)).val

end WhiteheadDirect.RetainedCW
