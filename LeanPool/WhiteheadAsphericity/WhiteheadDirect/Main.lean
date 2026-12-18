/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PolygonalComplete
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Rational
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqSpaces
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordRose

/-!
Theorems stated for ordinary Hausdorff CW complexes in dimension at most two.
The generic formulations separate the geometry and the group theorem.
The geometry is proved in PolygonalComplete. The application to the
identity-matrix theorem is in WhiteheadDirect.Whitehead.
-/
@[expose] public section

open Topology CyclicTowers.Topology
open scoped Topology.Homotopy
namespace WhiteheadDirect
universe u

private theorem word_product {L : Type} (w : List (L × Bool)) :
    (w.map Plan.letter).prod = FreeGroup.mk w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have ha : Plan.letter a = FreeGroup.mk [a] := by rcases a with ⟨l, _|_⟩ <;> rfl
    rw [List.map_cons, List.prod_cons, ih, ha, FreeGroup.mul_mk]
    rfl

/-- The presentation tests are available unconditionally, with their
own finite connected CW structure. -/
theorem presentation_spaces : Rose.Spaces.{u} := by
  classical
  intro L hL r hr
  let w (j : L) := (r j).toWord
  have ne (j : L) : w j ≠ [] := by
    intro he
    apply relator_ne_one_of_injective hr.1 j
    exact (FreeGroup.mk_toWord (x := r j)).symm.trans (congrArg FreeGroup.mk he)
  obtain ⟨B⟩ := wordRose.{u} w ne
  have eq : WordRose.relator w = r := by
    funext j
    exact (word_product (w j)).trans FreeGroup.mk_toWord
  let m : Rose.Marking B.disks r :=
    ⟨B.pt, B.b, B.loop, eq ▸ WordRose.reads B.b w ne B.loop B.interval, B.bottom, B.sides⟩
  obtain ⟨c, fin, two, conn⟩ := m.stage
  exact ⟨B.stage.carrier, inferInstance, inferInstance, c, B.disks, ⟨m⟩, fin, two, conn⟩

theorem NullMaps.locally_indicable {B : Stage.{u}} (h : NullMaps B) (x : B.carrier) :
    LocallyIndicable (FundamentalGroup B.carrier x) :=
  h.locallyIndicable_of_spaces presentation_spaces x

/-- Both conclusions for an aspherical ambient complex follow from the
finite-source map theorem. -/
theorem DirectTheorem.conclusions (h : DirectTheorem.{u}) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  h.whitehead_of_spaces hd hX S presentation_spaces

/-- Only the identity-matrix specialization is used in the proof. -/
theorem conclusions_of_coefficients (coef : Coefficients) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  (direct_of_coefficients_only coef).conclusions hd hX S

theorem main_of_howie (howie : Howie) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker :=
  conclusions_of_coefficients howie.coefficients hd hX S

end WhiteheadDirect
