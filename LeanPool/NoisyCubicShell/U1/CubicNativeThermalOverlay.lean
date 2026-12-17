/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativePlanarThermal
public import LeanPool.NoisyCubicShell.U1.ThermalClusterCovariance

/-! # Cubic Native Thermal Overlay -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- All typed violations in a collection of native small species. Unlike the
physical fill, these violations in an admissible single color have disjoint supports. -/
def torusGasSupport (N : ℕ) (ell : ℕ) (S : Finset (TorusSmallSpec N ell)) :
    Finset (TypedTorusCheck N) :=
  S.biUnion Subtype.val

theorem torusGasSupport_eq_biUnion_image (N : ℕ) (ell : ℕ)
    (S : Finset (TorusSmallSpec N ell)) :
    torusGasSupport N ell S = (S.image Subtype.val).biUnion id :=
  by
  ext a
  constructor
  · intro h
    obtain ⟨U, hU, ha⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨U.val, mem_image_of_mem _ hU, ha⟩
  · intro h
    obtain ⟨U, hU, ha⟩ := mem_biUnion.mp h
    obtain ⟨V, hV, rfl⟩ := mem_image.mp hU
    exact mem_biUnion.mpr ⟨V, hV, ha⟩

/-- A compatible collection is uniquely determined by its full typed support:
recompute the connected components of that support in the actual equation graph. -/
theorem torusGasSupport_injOn (N : ℕ) [NeZero N] (ell : ℕ) :
    Set.InjOn (torusGasSupport N ell)
      {S |
        pairAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
          S} :=
  by
  intro S hS T hT hEq
  apply Finset.image_injective Subtype.val_injective
  have hs := torusSmallGas_components_eq N ell ⟨S, hS⟩
  have ht := torusSmallGas_components_eq N ell ⟨T, hT⟩
  change
    torusAllComponents N (torusTypedBitmap N ((S.image Subtype.val).biUnion id)) =
      S.image Subtype.val at hs
  change
    torusAllComponents N (torusTypedBitmap N ((T.image Subtype.val).biUnion id)) =
      T.image Subtype.val at ht
  rw [torusGasSupport_eq_biUnion_image, torusGasSupport_eq_biUnion_image] at hEq
  rw [← hs, ← ht, hEq]

theorem torusGasSupport_card (N : ℕ) [NeZero N] (ell : ℕ) (S : TorusSmallGas N ell) :
    (torusGasSupport N ell S.val).card = ∑ U ∈ S.val, U.val.card :=
  by
  have hs := goodSyndrome_smallGas_mass N ell S
  change
    torusSyndromeMass N (torusTypedBitmap N ((S.val.image Subtype.val).biUnion id)) = _ at hs
  rw [← torusGasSupport_eq_biUnion_image] at hs
  rw [torusSyndromeMass_active_card, torusActiveSet_bitmap] at hs
  exact hs

theorem torusRuleEdge_symm (N : ℕ) : ∀ ⦃a b⦄, torusRuleEdge N a b → torusRuleEdge N b a :=
  by
  rintro _ _ ⟨p, ha, hb⟩
  exact ⟨p, hb, ha⟩

theorem torusSpeciesConflict_symm (N : ℕ) (ell : ℕ) :
    ∀ ⦃U V : TorusSmallSpec N ell⦄,
      torusContourConflict N U.val V.val → torusContourConflict N V.val U.val :=
  by
  rintro _ _ ⟨a, ha, b, hb, he⟩
  exact ⟨b, hb, a, ha, torusRuleEdge_symm N he⟩

/-- The graph relation for uniformly short typed displacements within a chosen support. -/
def shortEdgeIn (N : ℕ) (T : Finset (TypedTorusCheck N)) (a b : TypedTorusCheck N) : Prop :=
  a ∈ T ∧ b ∈ T ∧ shortTorusCheckEdge N a b

theorem torusSpecies_support_le (N : ℕ) (ell : ℕ)
    {S : Finset (TorusSmallSpec N ell)} {X : TorusSmallSpec N ell} (hX : X ∈ S) :
    X.val ⊆ torusGasSupport N ell S := fun _ hp => mem_biUnion.mpr ⟨X, hX, hp⟩

/-- The path between two typed violations of a single occupied species remains
inside any overlay containing that species. -/
theorem torusSpecies_short_connected_in (N : ℕ) (ell : ℕ)
    {S : Finset (TorusSmallSpec N ell)} {X : TorusSmallSpec N ell} (hX : X ∈ S)
    {a b : TypedTorusCheck N} (ha : a ∈ X.val) (hb : b ∈ X.val) :
    Relation.ReflTransGen (shortEdgeIn N (torusGasSupport N ell S)) a b :=
  by
  have he (x y : TypedTorusCheck N) :
    x ∈ X.val ∧ y ∈ X.val ∧ torusRuleEdge N x y →
      shortEdgeIn N (torusGasSupport N ell S) x y :=
    by
    rintro ⟨hx, hy, p, hp, hq⟩
    exact
      ⟨torusSpecies_support_le N ell hX hx, torusSpecies_support_le N ell hX hy,
        torusIncidentChecks_short_edge N p x y hp hq⟩
  exact Relation.ReflTransGen.mono he a b (X.property.2.1.2 a ha b hb)

/-- A conflict walk of occupied small species induces typed short connectivity in
their union. Species masses are not needed for this deterministic step. -/
theorem torusSpecies_walk_connects_support (N : ℕ) (ell : ℕ)
    (S : Finset (TorusSmallSpec N ell)) {A B : TorusSmallSpec N ell} (hA : A ∈ S)
    (hPath :
      Relation.ReflTransGen (fun X Y => X ∈ S ∧ Y ∈ S ∧ torusContourConflict N X.val Y.val) A
        B)
    (a : TypedTorusCheck N) (ha : a ∈ A.val) :
    ∀ b ∈ B.val, Relation.ReflTransGen (shortEdgeIn N (torusGasSupport N ell S)) a b := by
  induction hPath with
  | refl => exact fun b hb => torusSpecies_short_connected_in N ell hA ha hb
  | @tail X Y hPath hEdge ih =>
    intro b hb
    obtain ⟨hX, hY, x, hx, y, hy, p, hpx, hpy⟩ := hEdge
    have hStep : shortEdgeIn N (torusGasSupport N ell S) x y :=
      ⟨torusSpecies_support_le N ell hX hx, torusSpecies_support_le N ell hY hy,
        torusIncidentChecks_short_edge N p x y hpx hpy⟩
    exact ((ih x hx).tail hStep).trans (torusSpecies_short_connected_in N ell hY hy hb)

/-- The set of occupied species connected to a specified occupied species. -/
def torusReachSpecies (N : ℕ) (ell : ℕ) (S : Finset (TorusSmallSpec N ell))
    (A : TorusSmallSpec N ell) : Finset (TorusSmallSpec N ell) :=
  S.filter
    (fun B =>
      Relation.ReflTransGen (fun X Y => X ∈ S ∧ Y ∈ S ∧ torusContourConflict N X.val Y.val) A
        B)

theorem torusReachSpecies_walk_inside (N : ℕ) (ell : ℕ)
    (S : Finset (TorusSmallSpec N ell)) (A B : TorusSmallSpec N ell) (hA : A ∈ S)
    (hPath :
      Relation.ReflTransGen (fun X Y => X ∈ S ∧ Y ∈ S ∧ torusContourConflict N X.val Y.val) A
        B) :
    B ∈ torusReachSpecies N ell S A ∧
      Relation.ReflTransGen
        (fun X Y =>
          X ∈ torusReachSpecies N ell S A ∧
            Y ∈ torusReachSpecies N ell S A ∧ torusContourConflict N X.val Y.val)
        A B :=
  by
  induction hPath with
  | refl => exact ⟨mem_filter.mpr ⟨hA, .refl⟩, .refl⟩
  | @tail X Y hXY hEdge
    ih =>
    have hY : Y ∈ torusReachSpecies N ell S A := mem_filter.mpr ⟨hEdge.2.1, hXY.tail hEdge⟩
    exact ⟨hY, ih.2.tail ⟨ih.1, hY, hEdge.2.2⟩⟩

/-- Union of supports in an occupied species component is genuinely short connected. -/
theorem torusReachSpecies_support_connected (N : ℕ) (ell : ℕ)
    (S : Finset (TorusSmallSpec N ell)) (A : TorusSmallSpec N ell) (hA : A ∈ S)
    (a : TypedTorusCheck N) (ha : a ∈ A.val) :
    a ∈ torusGasSupport N ell (torusReachSpecies N ell S A) ∧
      ∀ b ∈ torusGasSupport N ell (torusReachSpecies N ell S A),
        Relation.ReflTransGen
          (shortEdgeIn N (torusGasSupport N ell (torusReachSpecies N ell S A))) a b :=
  by
  have hr : A ∈ torusReachSpecies N ell S A := mem_filter.mpr ⟨hA, .refl⟩
  refine ⟨torusSpecies_support_le N ell hr ha, ?_⟩
  intro b hb
  obtain ⟨B, hB, hb⟩ := mem_biUnion.mp hb
  exact
    torusSpecies_walk_connects_support N ell _ hr
      (torusReachSpecies_walk_inside N ell S A B hA (mem_filter.mp hB).2).2 a ha b hb

end
end U1.Chi
