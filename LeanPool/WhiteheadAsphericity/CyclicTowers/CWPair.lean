/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWHEP

/-!
# Ordinary finite CW pairs

The subcomplex homotopy extension theorem supplies the extension input
for restoration over an ordinary CW pair.
-/

@[expose] public section

open Set Topology Metric
open scoped unitInterval

namespace CyclicTowers.CWStage

variable {W : Type*} [TopologicalSpace W]

theorem finite_compact (C : Set W) [CWComplex C] [CWComplex.Finite C] : IsCompact C := by
  let : Finite (Σ n, RelCWComplex.cell C n) := CWComplex.finite_cells_of_finite
  have he : (⋃ n, ⋃ i : RelCWComplex.cell C n, RelCWComplex.closedCell n i) = C :=
    CWComplex.union
  have hc := isCompact_iUnion (f := fun z : Σ n, RelCWComplex.cell C n =>
      RelCWComplex.closedCell z.1 z.2) (fun _ => RelCWComplex.isCompact_closedCell)
  rw [iUnion_sigma] at hc
  exact he ▸ hc

variable [T2Space W]

/-- Homotopy extension for a subcomplex of a Hausdorff CW complex. -/
theorem subcomplex_extension [CWComplex (univ : Set W)]
    (D : CWComplex.Subcomplex (univ : Set W)) {Y : Type*} [TopologicalSpace Y]
    (f : C(W, Y)) (h : C(I × D, Y)) (zero : ∀ d, h (0, d) = f d.val) :
    ∃ H : C(I × W,Y), (∀ w, H (0,w) = f w) ∧ ∀ t (d : D), H (t,d.val) = h (t,d) := by
  let := D.relCWComplex
  exact homotopy_extension (D := (D : Set W)) f h zero

end CyclicTowers.CWStage

namespace CyclicTowers.Pullback.Restoration

variable {Y Z B W : Type*}
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace W]
  [T2Space W] [T2Space Y] [T2Space Z]
  {q : C(Y, B)} {s : C(Z, B)} {b : B} {r : C(W, Y)} {p : C(W, Z)}
  [CWComplex (univ : Set W)] [CWComplex.Finite (univ : Set W)]

theorem contractible_subcomplex (R : Restoration q s b r p)
    (D : CWComplex.Subcomplex (univ : Set W))
    (exceptional : (D : Set W) = {w | s (p w) = b})
    (ca : ContractibleSpace (Fiber q b)) [ContractibleSpace Z] : ContractibleSpace W := by
  let : CompactSpace W := ⟨CWStage.finite_compact univ⟩
  apply R.contractible _ ca
  have hep : ∀ h : C(I × (↑(D : Set W)), W), (∀ d, h (0,d) = d.val) →
      ∃ H : C(I × W,W), (∀ w, H (0,w) = w) ∧ ∀ t (d : ↑(D : Set W)), H (t,d.val) = h (t,d) :=
    fun h h0 => CWStage.subcomplex_extension D (ContinuousMap.id W) h h0
  rw [exceptional] at hep
  exact hep

end CyclicTowers.Pullback.Restoration
