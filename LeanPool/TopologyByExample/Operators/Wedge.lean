/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.WedgeAt
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint

/-!
# Closed-point wedge sum

Given topological spaces `X` and `Y` that each admit a closed point (`HasClosedPoint`),
`ClosedPointWedge X Y` forms their wedge sum by identifying a canonical closed basepoint of `X`
with a canonical closed basepoint of `Y`. Whenever a summand admits a closed dispersion point
(in particular, for every `T₁` space with a dispersion point and every ultraconnected space with
both a closed point and a dispersion point), the canonical basepoint is chosen to be such a
closed dispersion point, so wedging two dispersion-point spaces preserves the dispersion point.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

universe u v

namespace TopologyByExample

namespace ClosedPointWedge

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
/-- Canonical closed basepoint of a space with a closed point, preferring a closed dispersion
point whenever one exists. -/
def canonicalBasepoint (h : HasClosedPoint X) : X :=
  if hd : ∃ p : X, IsClosed ({p} : Set X) ∧ IsTotallyDisconnected ({p}ᶜ : Set X) then
    Classical.choose hd
  else
    Classical.choose h.exists_isClosed

/-- The canonical basepoint is always a closed point. -/
theorem isClosed_canonicalBasepoint (h : HasClosedPoint X) :
    IsClosed ({canonicalBasepoint h} : Set X) := by
  unfold canonicalBasepoint
  split_ifs with hd
  · exact (Classical.choose_spec hd).1
  · exact Classical.choose_spec h.exists_isClosed

/-- If `X` admits a closed dispersion point, then its canonical basepoint has totally
disconnected complement. -/
theorem isTotallyDisconnected_compl_canonicalBasepoint (h : HasClosedPoint X)
    (hd : ∃ p : X, IsClosed ({p} : Set X) ∧ IsTotallyDisconnected ({p}ᶜ : Set X)) :
    IsTotallyDisconnected ({canonicalBasepoint h}ᶜ : Set X) := by
  unfold canonicalBasepoint
  rw [dite_eq_left hd]
  exact (Classical.choose_spec hd).2

/-- Every `T₁` space with a dispersion point has a closed dispersion point. -/
theorem exists_closed_dispersion_of_t1 [T1Space X] [h : HasDispersionPoint X] :
    ∃ p : X, IsClosed ({p} : Set X) ∧ IsTotallyDisconnected ({p}ᶜ : Set X) :=
  let ⟨p, hp⟩ := h.exists_point
  ⟨p, isClosed_singleton, hp⟩

/-- Every ultraconnected space with a closed point and a dispersion point has a closed dispersion
point. -/
theorem exists_closed_dispersion_of_ultraconnected [UltraconnectedSpace X]
    [hc : HasClosedPoint X] [hd : HasDispersionPoint X] :
    ∃ p : X, IsClosed ({p} : Set X) ∧ IsTotallyDisconnected ({p}ᶜ : Set X) := by
  obtain ⟨q, hq⟩ := hc.exists_isClosed
  obtain ⟨p, hp⟩ := hd.exists_point
  by_cases hpq : p = q
  · subst hpq; exact ⟨p, hq, hp⟩
  · by_cases hsub : ({q}ᶜ : Set X).Subsingleton
    · exact ⟨q, hq, fun s hs _ ↦ hsub.anti hs⟩
    · exfalso
      obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
      have hr : ∃ r : X, r ≠ q ∧ r ≠ p := by
        by_cases hap : a = p
        · exact ⟨b, hb, fun hbp ↦ hab (hap.trans hbp.symm)⟩
        · exact ⟨a, ha, hap⟩
      obtain ⟨r, hrq, hrp⟩ := hr
      have hq_cl : q ∈ closure ({r} : Set X) := by
        obtain ⟨u, hur, huq⟩ := UltraconnectedSpace.closure_inter_closure_nonempty r q
        rw [hq.closure_eq, mem_singleton_iff] at huq
        exact huq ▸ hur
      have hconn : IsPreconnected ({q, r} : Set X) := by
        intro U V hU hV hsub_uv ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
        have hqr : q ∈ U ∧ r ∈ V ∨ q ∈ V ∧ r ∈ U ∨ (q ∈ U ∧ q ∈ V) ∨ (r ∈ U ∧ r ∈ V) := by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨hxU, hyV⟩))
          · exact Or.inl ⟨hxU, hyV⟩
          · exact Or.inr (Or.inl ⟨hyV, hxU⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨hxU, hyV⟩))
        rcases hqr with ⟨hqU, hrV⟩ | ⟨hqV, hrU⟩ | ⟨hqU, hqV⟩ | ⟨hrU, hrV⟩
        · obtain ⟨w, hwU, hwr⟩ := mem_closure_iff.mp hq_cl U hU hqU
          rw [mem_singleton_iff] at hwr; subst hwr
          exact ⟨w, Or.inr rfl, hwU, hrV⟩
        · obtain ⟨w, hwV, hwr⟩ := mem_closure_iff.mp hq_cl V hV hqV
          rw [mem_singleton_iff] at hwr; subst hwr
          exact ⟨w, Or.inr rfl, hrU, hwV⟩
        · exact ⟨q, Or.inl rfl, hqU, hqV⟩
        · exact ⟨r, Or.inr rfl, hrU, hrV⟩
      have hsub_p : ({q, r} : Set X) ⊆ ({p}ᶜ : Set X) := by
        rintro x (rfl | rfl)
        · exact Ne.symm hpq
        · exact hrp
      exact hrq (hp _ hsub_p hconn (Or.inr rfl) (Or.inl rfl))

end ClosedPointWedge

/-- The closed-point wedge sum of `X` and `Y`. When both `X` and `Y` admit closed points, this is
the one-point union identifying their canonical closed basepoints; otherwise it is a degenerate
singleton space. -/
inductive ClosedPointWedge (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] : Type (max u v)
  | ofWedge (h : HasClosedPoint X ∧ HasClosedPoint Y)
      (z : WedgeAt X Y (ClosedPointWedge.canonicalBasepoint h.1)
        (ClosedPointWedge.canonicalBasepoint h.2)) : ClosedPointWedge X Y
  | fallback (h : ¬(HasClosedPoint X ∧ HasClosedPoint Y)) : ClosedPointWedge X Y

namespace ClosedPointWedge

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Topology on `ClosedPointWedge X Y`, transferring the wedge topology when both summands have
closed points and discrete topology on the fallback singleton otherwise. -/
instance : TopologicalSpace (ClosedPointWedge X Y) where
  IsOpen s := ∀ h : HasClosedPoint X ∧ HasClosedPoint Y, IsOpen (ofWedge h ⁻¹' s)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ hs ht h := (hs h).inter (ht h)
  isOpen_sUnion S hS h := by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun s hs ↦ hS s hs h

/-- `ClosedPointWedge X Y` is always nonempty. -/
instance : Nonempty (ClosedPointWedge X Y) := by
  by_cases h : HasClosedPoint X ∧ HasClosedPoint Y
  · exact ⟨ofWedge h .glue⟩
  · exact ⟨fallback h⟩

/-- When both summands have closed points, `ClosedPointWedge X Y` is homeomorphic to
`WedgeAt X Y (canonicalBasepoint hX) (canonicalBasepoint hY)`. -/
def equivWedgeAt [hX : HasClosedPoint X] [hY : HasClosedPoint Y] :
    ClosedPointWedge X Y ≃ₜ
      WedgeAt X Y (canonicalBasepoint hX) (canonicalBasepoint hY) where
  toFun
    | ofWedge _ z => z
    | fallback h => (h ⟨hX, hY⟩).elim
  invFun := ofWedge ⟨hX, hY⟩
  left_inv
    | ofWedge _ _ => rfl
    | fallback h => (h ⟨hX, hY⟩).elim
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun _ hs _ ↦ hs
  continuous_invFun := continuous_def.mpr fun _ hs ↦ hs ⟨hX, hY⟩

/-- `ClosedPointWedge X Y` always has a closed point. -/
theorem hasClosedPoint : HasClosedPoint (ClosedPointWedge X Y) := by
  by_cases h : HasClosedPoint X ∧ HasClosedPoint Y
  · have : HasClosedPoint X := h.1
    have : HasClosedPoint Y := h.2
    refine (Homeomorph.hasClosedPoint_iff (equivWedgeAt (X := X) (Y := Y))).mpr ?_
    exact ⟨.glue, WedgeAt.isClosed_singleton_glue (isClosed_canonicalBasepoint h.1)
      (isClosed_canonicalBasepoint h.2)⟩
  · exact ⟨fallback h, ⟨fun h' ↦ (h h').elim⟩⟩

/-- The closed-point wedge is nontrivial whenever the left summand is nontrivial. -/
theorem nontrivial_of_left [HasClosedPoint X] [HasClosedPoint Y] [Nontrivial X] :
    Nontrivial (ClosedPointWedge X Y) := by
  have : Nontrivial (WedgeAt X Y (canonicalBasepoint (inferInstance : HasClosedPoint X))
      (canonicalBasepoint (inferInstance : HasClosedPoint Y))) := WedgeAt.nontrivial_of_left
  exact (equivWedgeAt (X := X) (Y := Y)).symm.injective.nontrivial

/-- The closed-point wedge is nontrivial whenever the right summand is nontrivial. -/
theorem nontrivial_of_right [HasClosedPoint X] [HasClosedPoint Y] [Nontrivial Y] :
    Nontrivial (ClosedPointWedge X Y) := by
  have : Nontrivial (WedgeAt X Y (canonicalBasepoint (inferInstance : HasClosedPoint X))
      (canonicalBasepoint (inferInstance : HasClosedPoint Y))) := WedgeAt.nontrivial_of_right
  exact (equivWedgeAt (X := X) (Y := Y)).symm.injective.nontrivial

/-! ### Separation transfers -/

section Transfers

variable [hX : HasClosedPoint X] [hY : HasClosedPoint Y]

/-- A closed-point wedge is `T₀` if and only if both summands are. -/
theorem t0Space_iff : T0Space (ClosedPointWedge X Y) ↔ T0Space X ∧ T0Space Y :=
  (Homeomorph.t0Space_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.t0Space_iff (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is `T₁` if and only if both summands are. -/
theorem t1Space_iff : T1Space (ClosedPointWedge X Y) ↔ T1Space X ∧ T1Space Y :=
  (Homeomorph.t1Space_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.t1Space_iff (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is Hausdorff if and only if both summands are. -/
theorem t2Space_iff : T2Space (ClosedPointWedge X Y) ↔ T2Space X ∧ T2Space Y :=
  (Homeomorph.t2Space_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.t2Space_iff (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is Urysohn (`T₂.₅`) if and only if both summands are. -/
theorem t25Space_iff : T25Space (ClosedPointWedge X Y) ↔ T25Space X ∧ T25Space Y :=
  (Homeomorph.t25Space_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.t25Space_iff (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is functionally Hausdorff if and only if both summands are. -/
theorem functionallyHausdorffSpace_iff :
    FunctionallyHausdorffSpace (ClosedPointWedge X Y) ↔
      FunctionallyHausdorffSpace X ∧ FunctionallyHausdorffSpace Y :=
  (Homeomorph.functionallyHausdorffSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.functionallyHausdorffSpace_iff

/-- A closed-point wedge is regular if and only if both summands are. -/
theorem regularSpace_iff :
    RegularSpace (ClosedPointWedge X Y) ↔ RegularSpace X ∧ RegularSpace Y :=
  (Homeomorph.regularSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.regularSpace_iff (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is completely regular if and only if both summands are. -/
theorem completelyRegularSpace_iff :
    CompletelyRegularSpace (ClosedPointWedge X Y) ↔
      CompletelyRegularSpace X ∧ CompletelyRegularSpace Y :=
  (Homeomorph.completelyRegularSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.completelyRegularSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is normal if and only if both summands are. -/
theorem normalSpace_iff :
    NormalSpace (ClosedPointWedge X Y) ↔ NormalSpace X ∧ NormalSpace Y :=
  (Homeomorph.normalSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.normalSpace_iff (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is completely normal if and only if both summands are. -/
theorem completelyNormalSpace_iff :
    CompletelyNormalSpace (ClosedPointWedge X Y) ↔
      CompletelyNormalSpace X ∧ CompletelyNormalSpace Y :=
  (Homeomorph.completelyNormalSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.completelyNormalSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is perfectly normal if and only if both summands are. -/
theorem perfectlyNormalSpace_iff :
    PerfectlyNormalSpace (ClosedPointWedge X Y) ↔
      PerfectlyNormalSpace X ∧ PerfectlyNormalSpace Y :=
  (Homeomorph.perfectlyNormalSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.perfectlyNormalSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-! ### Connectedness, disconnectedness, scatteredness, metrizability, countable metacompactness -/

/-- A closed-point wedge is connected if and only if both summands are. -/
theorem preconnectedSpace_iff :
    PreconnectedSpace (ClosedPointWedge X Y) ↔ PreconnectedSpace X ∧ PreconnectedSpace Y :=
  (Homeomorph.preconnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.preconnectedSpace_iff

/-- A closed-point wedge is path-connected if and only if both summands are. -/
theorem pathPreconnectedSpace_iff :
    PathPreconnectedSpace (ClosedPointWedge X Y) ↔
      PathPreconnectedSpace X ∧ PathPreconnectedSpace Y :=
  (Homeomorph.pathPreconnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.pathPreconnectedSpace_iff

/-- A closed-point wedge is arc-connected if and only if both summands are. -/
theorem arcConnectedSpace_iff :
    ArcConnectedSpace (ClosedPointWedge X Y) ↔ ArcConnectedSpace X ∧ ArcConnectedSpace Y :=
  (Homeomorph.arcConnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.arcConnectedSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is locally connected if and only if both summands are. -/
theorem locallyConnectedSpace_iff :
    LocallyConnectedSpace (ClosedPointWedge X Y) ↔
      LocallyConnectedSpace X ∧ LocallyConnectedSpace Y :=
  (Homeomorph.locallyConnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.locallyConnectedSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is locally path-connected if and only if both summands are. -/
theorem locallyPathConnectedSpace_iff :
    LocallyPathConnectedSpace (ClosedPointWedge X Y) ↔
      LocallyPathConnectedSpace X ∧ LocallyPathConnectedSpace Y :=
  (Homeomorph.locallyPathConnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.locallyPathConnectedSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is locally arc-connected if and only if both summands are. -/
theorem locallyArcConnectedSpace_iff :
    LocallyArcConnectedSpace (ClosedPointWedge X Y) ↔
      LocallyArcConnectedSpace X ∧ LocallyArcConnectedSpace Y :=
  (Homeomorph.locallyArcConnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.locallyArcConnectedSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge of two nontrivial spaces is never hyperconnected. -/
theorem not_preirreducibleSpace [Nontrivial X] [Nontrivial Y] :
    ¬PreirreducibleSpace (ClosedPointWedge X Y) := fun h ↦
  WedgeAt.not_preirreducibleSpace (isClosed_canonicalBasepoint hX)
    (isClosed_canonicalBasepoint hY)
    ((Homeomorph.preirreducibleSpace_iff (equivWedgeAt (X := X) (Y := Y))).mp h)

/-- A closed-point wedge is ultraconnected if and only if both summands are. -/
theorem ultraconnectedSpace_iff :
    UltraconnectedSpace (ClosedPointWedge X Y) ↔ UltraconnectedSpace X ∧ UltraconnectedSpace Y :=
  (Homeomorph.ultraconnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.ultraconnectedSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is strongly connected if and only if both summands are. -/
theorem stronglyConnectedSpace_iff :
    StronglyConnectedSpace (ClosedPointWedge X Y) ↔
      StronglyConnectedSpace X ∧ StronglyConnectedSpace Y :=
  (Homeomorph.stronglyConnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.stronglyConnectedSpace_iff

/-- A closed-point wedge is totally path-disconnected if and only if both summands are. -/
theorem totallyPathDisconnectedSpace_iff :
    TotallyPathDisconnectedSpace (ClosedPointWedge X Y) ↔
      TotallyPathDisconnectedSpace X ∧ TotallyPathDisconnectedSpace Y :=
  (Homeomorph.totallyPathDisconnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.totallyPathDisconnectedSpace_iff

/-- A closed-point wedge is totally disconnected if and only if both summands are. -/
theorem totallyDisconnectedSpace_iff :
    TotallyDisconnectedSpace (ClosedPointWedge X Y) ↔
      TotallyDisconnectedSpace X ∧ TotallyDisconnectedSpace Y :=
  (Homeomorph.totallyDisconnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.totallyDisconnectedSpace_iff

/-- A closed-point wedge is totally separated if and only if both summands are. -/
theorem totallySeparatedSpace_iff :
    TotallySeparatedSpace (ClosedPointWedge X Y) ↔
      TotallySeparatedSpace X ∧ TotallySeparatedSpace Y :=
  (Homeomorph.totallySeparatedSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.totallySeparatedSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is zero-dimensional if and only if both summands are. -/
theorem zeroDimensionalSpace_iff :
    ZeroDimensionalSpace (ClosedPointWedge X Y) ↔
      ZeroDimensionalSpace X ∧ ZeroDimensionalSpace Y :=
  (Homeomorph.zeroDimensionalSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.zeroDimensionalSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is scattered if and only if both summands are. -/
theorem scatteredSpace_iff :
    ScatteredSpace (ClosedPointWedge X Y) ↔ ScatteredSpace X ∧ ScatteredSpace Y :=
  (Homeomorph.scatteredSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.scatteredSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is discrete if and only if both summands are. -/
theorem discreteTopology_iff :
    DiscreteTopology (ClosedPointWedge X Y) ↔ DiscreteTopology X ∧ DiscreteTopology Y :=
  (Homeomorph.discreteTopology_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.discreteTopology_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is metrizable if and only if both summands are. -/
theorem metrizableSpace_iff :
    TopologicalSpace.MetrizableSpace (ClosedPointWedge X Y) ↔
      TopologicalSpace.MetrizableSpace X ∧ TopologicalSpace.MetrizableSpace Y :=
  (Homeomorph.metrizableSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.metrizableSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is completely metrizable if and only if both summands are. -/
theorem isCompletelyMetrizableSpace_iff :
    TopologicalSpace.IsCompletelyMetrizableSpace (ClosedPointWedge X Y) ↔
      TopologicalSpace.IsCompletelyMetrizableSpace X ∧
        TopologicalSpace.IsCompletelyMetrizableSpace Y :=
  (Homeomorph.isCompletelyMetrizableSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.isCompletelyMetrizableSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge is countably metacompact if and only if both summands are. -/
theorem countablyMetacompactSpace_iff :
    CountablyMetacompactSpace (ClosedPointWedge X Y) ↔
      CountablyMetacompactSpace X ∧ CountablyMetacompactSpace Y :=
  (Homeomorph.countablyMetacompactSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.countablyMetacompactSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- If the left summand is connected without a dispersion point and the right summand is
connected and nontrivial, then the closed-point wedge is not biconnected. -/
theorem not_biconnectedSpace_of_not_hasDispersionPoint_left
    [PreconnectedSpace X] [PreconnectedSpace Y] [Nontrivial Y]
    (hnd : ¬HasDispersionPoint X) : ¬BiconnectedSpace (ClosedPointWedge X Y) := fun hb ↦
  WedgeAt.not_biconnectedSpace_of_not_dispersion_left
    (fun hd ↦ hnd ⟨canonicalBasepoint hX, hd⟩)
    ((Homeomorph.biconnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).mp hb)

/-- If the right summand is connected without a dispersion point and the left summand is
connected and nontrivial, then the closed-point wedge is not biconnected. -/
theorem not_biconnectedSpace_of_not_hasDispersionPoint_right
    [PreconnectedSpace X] [Nontrivial X] [PreconnectedSpace Y]
    (hnd : ¬HasDispersionPoint Y) : ¬BiconnectedSpace (ClosedPointWedge X Y) := fun hb ↦
  WedgeAt.not_biconnectedSpace_of_not_dispersion_right
    (fun hd ↦ hnd ⟨canonicalBasepoint hY, hd⟩)
    ((Homeomorph.biconnectedSpace_iff (equivWedgeAt (X := X) (Y := Y))).mp hb)

/-- General dispersion-point transfer when both summands have closed dispersion points. -/
theorem hasDispersionPoint_of_exists_closed_dispersion
    [PreconnectedSpace X] [PreconnectedSpace Y]
    (hdx : ∃ p : X, IsClosed ({p} : Set X) ∧ IsTotallyDisconnected ({p}ᶜ : Set X))
    (hdy : ∃ q : Y, IsClosed ({q} : Set Y) ∧ IsTotallyDisconnected ({q}ᶜ : Set Y)) :
    HasDispersionPoint (ClosedPointWedge X Y) :=
  (Homeomorph.hasDispersionPoint_iff (equivWedgeAt (X := X) (Y := Y))).mpr
    (WedgeAt.hasDispersionPoint_of_dispersion
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY)
      (isTotallyDisconnected_compl_canonicalBasepoint hX hdx)
      (isTotallyDisconnected_compl_canonicalBasepoint hY hdy))

/-- Wedging two `T₁` spaces with dispersion points preserves having a dispersion point. -/
theorem hasDispersionPoint_of_t1_t1 [T1Space X] [T1Space Y]
    [HasDispersionPoint X] [HasDispersionPoint Y] :
    HasDispersionPoint (ClosedPointWedge X Y) :=
  hasDispersionPoint_of_exists_closed_dispersion
    exists_closed_dispersion_of_t1 exists_closed_dispersion_of_t1

/-- Wedging two ultraconnected spaces with closed points and dispersion points preserves having a
dispersion point. -/
theorem hasDispersionPoint_of_ultraconnected_ultraconnected
    [UltraconnectedSpace X] [UltraconnectedSpace Y]
    [HasDispersionPoint X] [HasDispersionPoint Y] :
    HasDispersionPoint (ClosedPointWedge X Y) :=
  hasDispersionPoint_of_exists_closed_dispersion
    exists_closed_dispersion_of_ultraconnected exists_closed_dispersion_of_ultraconnected

/-- Wedging a `T₁` dispersion-point space with an ultraconnected dispersion-point space with a
closed point preserves having a dispersion point. -/
theorem hasDispersionPoint_of_t1_ultraconnected [T1Space X] [UltraconnectedSpace Y]
    [HasDispersionPoint X] [HasDispersionPoint Y] :
    HasDispersionPoint (ClosedPointWedge X Y) :=
  hasDispersionPoint_of_exists_closed_dispersion
    exists_closed_dispersion_of_t1 exists_closed_dispersion_of_ultraconnected

/-- Wedging an ultraconnected dispersion-point space with a closed point and a `T₁`
dispersion-point space preserves having a dispersion point. -/
theorem hasDispersionPoint_of_ultraconnected_t1 [UltraconnectedSpace X] [T1Space Y]
    [HasDispersionPoint X] [HasDispersionPoint Y] :
    HasDispersionPoint (ClosedPointWedge X Y) :=
  hasDispersionPoint_of_exists_closed_dispersion
    exists_closed_dispersion_of_ultraconnected exists_closed_dispersion_of_t1

end Transfers

end ClosedPointWedge

end TopologyByExample
