/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PauseChart
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortDisks
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RechartCW

/-!
# The two reparametrized CW complexes of a deletion

The topological spaces are unchanged up to the canonical homeomorphism
with the universal subtype. All cells retain their indices. The new
characteristic maps of the two-cells use the shortened subdivisions.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

section Replacement
variable (A : Stage.{u}) (d : RelCWComplex.cell A.carrier 2 → C(Disk 2, A.carrier))

theorem replace_charts (pause : ∀ i, ∃ g : C(I, I), Monotone g ∧ g 0 = 0 ∧ g 1 = 1 ∧
    ∀ z, d i (Pause.phi g z) = chart A i z) : RechartCW (X := A.carrier) d where
  inj i z w hz he := by
    obtain ⟨g, hm, h0, h1, desc⟩ := pause i
    exact pause_unique A i (d i) g hm h0 h1 desc hz he
  interior i := by
    obtain ⟨g, hm, h0, h1, desc⟩ := pause i
    exact pause_open A i (d i) g hm h0 h1 desc
  frontier i := by
    obtain ⟨g, hm, h0, h1, desc⟩ := pause i
    exact pause_frontier A i (d i) g hm h0 h1 desc

variable (hf : CWComplex.Finite A.carrier) (hd : RechartCW (X := A.carrier) d)

/-- The CW stage obtained by replacing the characteristic charts of its two-cells. -/
def changed : Stage.{u} :=
  letI : CWComplex.Finite (univ : Set A.carrier) := finite_internal A hf
  { ambient := A.carrier
    carrier := univ
    cw := hd.cw
    dim := hd.dimCW A.dim }

theorem changed_finite : CWComplex.Finite (changed A d hf hd).carrier :=
  letI : CWComplex.Finite (univ : Set A.carrier) := finite_internal A hf
  hd.finiteCW

/-- Identify the original carrier with the carrier of its recharted CW stage. -/
def changedEquiv : A.carrier ≃ₜ (changed A d hf hd).carrier :=
  (Homeomorph.Set.univ A.carrier).symm

theorem changed_chart (i : RelCWComplex.cell A.carrier 2) (z : Disk 2) :
    chart (changed A d hf hd) i z = changedEquiv A d hf hd (d i z) := by
  let : CWComplex.Finite (univ : Set A.carrier) := finite_internal A hf
  apply Subtype.ext
  exact (RetainedCW.internal_value (changed A d hf hd) 2 i z.val (mem_univ _)).trans
    (hd.map_two i z)

end Replacement

variable {m : Model.{u}} (P : Polygon m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (h : Supported m.X F L)

/-- Shortened characteristic maps for all retained relators. -/
structure Shortened where
  /-- The shortened characteristic data for an individual retained relator. -/
  disk : ∀ j (hj : j ∉ F), P.ShortDisk F L h j hj

theorem shorten (short : ∀ j, j ∉ F → Deletion.shorten m.X L (P.tgt.presented.words j) ≠ []) :
    Nonempty (P.Shortened F L h) :=
  ⟨⟨fun j hj => Classical.choice (P.shorten_disk F L h j hj (short j hj))⟩⟩

namespace Shortened
variable {P F L h} (S : P.Shortened F L h)

/-- The shortened chart of a source two-cell. -/
def upper (i : RelCWComplex.cell (P.sourceStage F L h).carrier 2) :
    C(Disk 2, (P.sourceStage F L h).carrier) :=
  let j := (P.newDisks F L h).symm i
  (S.disk j.val.1 j.property).lift j.val.2

/-- The shortened chart of a target two-cell. -/
def lower (i : RelCWComplex.cell (P.targetStage F L h).carrier 2) :
    C(Disk 2, (P.targetStage F L h).carrier) :=
  let j := (P.newFaces F L h).symm i
  (S.disk j.val j.property).base

theorem upper_eq (j : Σ j : Fin m.faces, Fin (m.X.k j)) (hj : j.1 ∉ F) :
    S.upper (P.newDisks F L h ⟨j, hj⟩) = (S.disk j.1 hj).lift j.2 := by
  exact congrArg (fun s : {j : (Σ j : Fin m.faces, Fin (m.X.k j)) // j.1 ∉ F} =>
    (S.disk s.val.1 s.property).lift s.val.2)
    ((P.newDisks F L h).symm_apply_apply ⟨j, hj⟩)

theorem lower_eq (j : Fin m.faces) (hj : j ∉ F) :
    S.lower (P.newFaces F L h ⟨j, hj⟩) = (S.disk j hj).base := by
  exact congrArg (fun s : {j : Fin m.faces // j ∉ F} => (S.disk s.val s.property).base)
    ((P.newFaces F L h).symm_apply_apply ⟨j, hj⟩)

theorem sourceCW : RechartCW (X := (P.sourceStage F L h).carrier) S.upper := by
  apply replace_charts
  intro i
  obtain ⟨⟨j, hj⟩, rfl⟩ := (P.newDisks F L h).surjective i
  let D := S.disk j.1 hj
  rw [S.upper_eq]
  exact ⟨D.time, D.mono, D.zero, D.one, D.above j.2⟩

theorem targetCW : RechartCW (X := (P.targetStage F L h).carrier) S.lower := by
  apply replace_charts
  intro i
  obtain ⟨⟨j, hj⟩, rfl⟩ := (P.newFaces F L h).surjective i
  let D := S.disk j hj
  rw [S.lower_eq]
  exact ⟨D.time, D.mono, D.zero, D.one, D.below⟩

/-- The collapsed source with its new characteristic charts. -/
def src := changed _ S.upper (P.source_finite F L h) S.sourceCW
/-- The collapsed target with its new characteristic charts. -/
def tgt := changed _ S.lower (P.target_finite F L h) S.targetCW
/-- Identify the original collapsed source with the recharted source. -/
def sourceHomeo := changedEquiv _ S.upper (P.source_finite F L h) S.sourceCW
/-- Identify the original collapsed target with the recharted target. -/
def targetHomeo := changedEquiv _ S.lower (P.target_finite F L h) S.targetCW

theorem sf : CWComplex.Finite S.src.carrier :=
  changed_finite _ S.upper (P.source_finite F L h) S.sourceCW
theorem tf : CWComplex.Finite S.tgt.carrier :=
  changed_finite _ S.lower (P.target_finite F L h) S.targetCW

/-- Transport the quotient map along the homeomorphisms to the new CW charts. -/
def map : C(S.src.carrier, S.tgt.carrier) :=
  ⟨S.targetHomeo ∘ P.quotientMap F L h ∘ S.sourceHomeo.symm,
    S.targetHomeo.continuous.comp ((P.quotientMap F L h).continuous.comp
      S.sourceHomeo.symm.continuous)⟩

theorem onto : Function.Surjective S.map :=
  S.targetHomeo.surjective.comp ((P.quotient_surjective F L h).comp S.sourceHomeo.symm.surjective)

theorem connected : ConnectedSpace S.src.carrier :=
  letI := P.quotient_connected F L h
  S.sourceHomeo.surjective.connectedSpace S.sourceHomeo.continuous

theorem commutes (x : (P.sourceStage F L h).carrier) :
    S.map (S.sourceHomeo x) = S.targetHomeo (P.quotientMap F L h x) := rfl

theorem src_chart (j : Σ j : Fin m.faces, Fin (m.X.k j)) (hj : j.1 ∉ F) (z : Disk 2) :
    chart S.src (P.newDisks F L h ⟨j, hj⟩) z = S.sourceHomeo ((S.disk j.1 hj).lift j.2 z) := by
  refine (changed_chart _ S.upper (P.source_finite F L h) S.sourceCW _ z).trans ?_
  rw [S.upper_eq]
  rfl

theorem tgt_chart (j : Fin m.faces) (hj : j ∉ F) (z : Disk 2) :
    chart S.tgt (P.newFaces F L h ⟨j, hj⟩) z = S.targetHomeo ((S.disk j hj).base z) := by
  refine (changed_chart _ S.lower (P.target_finite F L h) S.targetCW _ z).trans ?_
  rw [S.lower_eq]
  rfl

theorem maps (j : Σ j : Fin m.faces, Fin (m.X.k j)) (hj : j.1 ∉ F) (z : Disk 2) :
    S.map (chart S.src (P.newDisks F L h ⟨j, hj⟩) z) =
      chart S.tgt (P.newFaces F L h ⟨j.1, hj⟩) z := by
  rw [S.src_chart, S.tgt_chart, S.commutes, (S.disk j.1 hj).maps]

end Shortened
end WhiteheadDirect.Model.Polygon
