/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.DiskPort
public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWStage
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Pullback
public import TauCeti.Topology.Homotopy.Extension.CWComplex
/-! Homotopy extension along the stages of a relative CW complex. -/

@[expose] public section

open Set Topology Metric
open scoped unitInterval

/-!
# Homotopy extension for finite relative CW structures

Tau Ceti supplies homotopy extension over relative CW structures. It gives
the homotopy-extension input for `Restoration`, which records the fiber
hypotheses of the Lean pullback construction.
-/

namespace CyclicTowers.CWStage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem disk_step {n : ℕ} (f : C(Disk n, Y)) (h : C(Boundary n, C(I, Y)))
    (zero : ∀ b, h b 0 = f (DiskHEP.boundaryInclusion n b)) :
    ∃ k : C(Disk n,C(I,Y)), (∀ v, k v 0 = f v) ∧
      (∀ b, k (DiskHEP.boundaryInclusion n b) = h b) := by
  let side := h.uncurry.comp ContinuousMap.prodSwap
  let K := DiskHEP.extend f side zero
  refine ⟨(K.comp ContinuousMap.prodSwap).curry,DiskHEP.extend_zero f side zero,?_⟩
  intro b
  apply ContinuousMap.ext
  intro t
  exact DiskHEP.extend_side f side zero t b

/-- Homotopy extension for the base of a relative CW structure on the whole source. -/
theorem homotopy_extension [T2Space X] {D : Set X} [RelCWComplex (univ : Set X) D]
    (f : C(X, Y)) (h : C(I × D, Y)) (zero : ∀ d, h (0, d) = f d.val) :
    ∃ H : C(I × X, Y), (∀ x, H (0, x) = f x) ∧ ∀ t (d : D), H (t, d.val) = h (t, d) := by
  have extension := (TauCeti.hasHomotopyExtensionProperty_base (C := (univ : Set X)) (D := D)).image
    (Homeomorph.Set.univ X)
  have base : TauCeti.HasHomotopyExtensionProperty D := by
    simpa only [Homeomorph.Set.univ_apply, image_preimage_eq_range_inter, Subtype.range_coe,
      univ_inter] using extension
  exact base.exists_extension_of_isClosed base.isClosed f h zero

end CyclicTowers.CWStage

namespace CyclicTowers.Pullback.Restoration

variable {Y Z B W : Type*}
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace W]
  [CompactSpace W] [T2Space W] [T2Space Y] [T2Space Z]
  {q : C(Y, B)} {s : C(Z, B)} {b : B} {r : C(W, Y)} {p : C(W, Z)}
  [RelCWComplex (univ : Set W) {w | s (p w) = b}]

/-- The relative CW version of `Restoration.homotopy_equiv`. -/
theorem homotopy_equiv_cw (R : Restoration q s b r p) (ca : ContractibleSpace (Fiber q b)) :
    ∃ e : ContinuousMap.HomotopyEquiv W Z, e.toFun = p := by
  apply R.homotopy_equiv _ ca
  exact fun h h0 => CWStage.homotopy_extension (D := {w | s (p w) = b})
    (ContinuousMap.id W) h h0

theorem contractible_cw (R : Restoration q s b r p)
    (ca : ContractibleSpace (Fiber q b)) [ContractibleSpace Z] : ContractibleSpace W := by
  obtain ⟨e,_⟩ := R.homotopy_equiv_cw ca
  exact e.contractibleSpace

end CyclicTowers.Pullback.Restoration
