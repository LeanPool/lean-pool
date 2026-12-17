/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPeriodicWrapLimit

/-! # Cubic Small Gas Geometry -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Typed sites are geometrically adjacent if one compatibility equation contains both. -/
def torusRuleEdge (N : ℕ) (a b : TypedTorusCheck N) : Prop :=
  ∃ p : TorusSite N, a ∈ torusIncidentChecks N p ∧ b ∈ torusIncidentChecks N p

theorem torusRuleEdge_refl (N : ℕ) (a : TypedTorusCheck N) : torusRuleEdge N a a :=
  by
  obtain ⟨c, p⟩ := a
  exact
    ⟨p, by cases c <;> simp [torusIncidentChecks], by cases c <;> simp [torusIncidentChecks]⟩

/-- Connectedness independent of any ambient spin word; each species is its own
finite set of active vertices. -/
def torusConnectedSupport (N : ℕ) (U : Finset (TypedTorusCheck N)) : Prop :=
  U.Nonempty ∧
    ∀ a ∈ U,
      ∀ b ∈ U, Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ torusRuleEdge N x y) a b

theorem torusComponent_actual_connected (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (a : TypedTorusCheck N) (ha : a ∈ torusActiveSet N s) :
    torusConnectedSupport N (torusSyndromeComponent N s a) := by
  classical
  refine ⟨⟨a, torusComponent_root_of_active N s a ha⟩, ?_⟩
  intro b hb c hc
  have hSame := torusComponent_same_of_reach N s (mem_filter.mp hb).2
  rw [hSame] at hc ⊢
  have hP := (mem_filter.mp hc).2
  induction hP with
  | refl => exact .refl
  | @tail x y hpre hedge
    ih =>
    have hX : x ∈ torusSyndromeComponent N s b :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hedge.1⟩, hpre⟩
    exact (ih hX).tail ⟨hX, hc, hedge.2.2⟩

/-- Two species conflict if any typed vertices share a coefficient equation.
Overlapping typed vertices therefore conflict as well. -/
def torusContourConflict (N : ℕ) (A B : Finset (TypedTorusCheck N)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, torusRuleEdge N a b

theorem torusContourConflict_disjoint (N : ℕ) {A B : Finset (TypedTorusCheck N)}
    (h : ¬torusContourConflict N A B) : Disjoint A B :=
  disjoint_left.mpr fun x hx hy => h ⟨x, hx, x, hy, torusRuleEdge_refl N x⟩

/-- Distinct components of one actual syndrome do not touch in the ambient equation graph. -/
theorem torusAllComponents_nonconflicting (N : ℕ) [NeZero N] (s : TorusCheckPair N) :
    pairAllowed (torusContourConflict N) (torusAllComponents N s) := by
  classical
  intro A hA B hB hne hconf
  obtain ⟨a, ha, b, hb, hEdge⟩ := hconf
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
  have hed : torusSyndromeTouch N s a b :=
    ⟨(mem_filter.mp (mem_filter.mp ha).1).2, (mem_filter.mp (mem_filter.mp hb).1).2, hEdge⟩
  have hp :=
    ((mem_filter.mp ha).2.tail hed).trans
      (reverse_reflTransGen (torusSyndromeTouch_symm N s) (mem_filter.mp hb).2)
  exact hne (torusComponent_same_of_reach N s hp)

/-- Every admissible small species is a nonempty connected realizable bitmap of
mass below ell. Its activity is exactly u to its mass. -/
abbrev TorusSmallSpec (N : ℕ) (ell : ℕ) :=
  { U : Finset (TypedTorusCheck N) //
    U.card < ell ∧
      torusConnectedSupport N U ∧ torusTypedBitmap N U ∈ LinearMap.range (torusSyndrome N) }

noncomputable instance (N : ℕ) [NeZero N] (ell : ℕ) : Fintype (TorusSmallSpec N ell) :=
  Fintype.ofFinite _

/-- Good syndrome configurations use only the genuine small species. -/
def torusNoLarge (N : ℕ) [NeZero N] (ell : ℕ) (s : TorusCheckPair N) : Prop :=
  ∀ U ∈ torusAllComponents N s, U.card < ell

/-- A good feasible syndrome's components are actual small species. -/
theorem torusComponent_is_smallSpecies (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (s : TorusCheckPair N) (hs : s ∈ LinearMap.range (torusSyndrome N))
    (hgood : torusNoLarge N ell s) (U : Finset (TypedTorusCheck N))
    (hU : U ∈ torusAllComponents N s) :
    U.card < ell ∧
      torusConnectedSupport N U ∧ torusTypedBitmap N U ∈ LinearMap.range (torusSyndrome N) :=
  by
  classical
  have hsize := hgood U hU
  obtain ⟨a, ha, hEq⟩ := mem_image.mp hU
  rw [← hEq] at hsize ⊢
  refine ⟨hsize, torusComponent_actual_connected N s a ha, ?_⟩
  obtain ⟨q, hq⟩ := LinearMap.mem_range.mp hs
  rw [← hq] at ha hsize ⊢
  exact small_periodic_component_realizable N q a (mem_filter.mp ha).2 (by omega)

end
end U1.Chi
