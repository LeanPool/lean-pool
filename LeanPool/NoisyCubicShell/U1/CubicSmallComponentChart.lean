/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTorusEquationGraph
public import Mathlib.Data.Finsupp.Indicator

/-! # Cubic Small Component Chart -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual finite support of both typed torus syndromes. -/
def torusActiveSet (N : ℕ) [NeZero N] (s : TorusCheckPair N) : Finset (TypedTorusCheck N) :=
  univ.filter (fun a => torusTypedBit N s a ≠ 0)

/-- Active typed torus vertices are adjacent when they share a coefficient equation. -/
def torusSyndromeTouch (N : ℕ) (s : TorusCheckPair N) (a b : TypedTorusCheck N) : Prop :=
  torusTypedBit N s a ≠ 0 ∧
    torusTypedBit N s b ≠ 0 ∧
      ∃ p : TorusSite N, a ∈ torusIncidentChecks N p ∧ b ∈ torusIncidentChecks N p

/-- One connected component of the actual periodic syndrome graph. -/
def torusSyndromeComponent (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (root : TypedTorusCheck N) : Finset (TypedTorusCheck N) :=
  (torusActiveSet N s).filter (fun x => Relation.ReflTransGen (torusSyndromeTouch N s) root x)

theorem component_closed (N : ℕ) [NeZero N] (s : TorusCheckPair N) (root : TypedTorusCheck N)
    {a b : TypedTorusCheck N} (ha : a ∈ torusSyndromeComponent N s root)
    (he : torusSyndromeTouch N s a b) : b ∈ torusSyndromeComponent N s root :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he.2.1⟩, (mem_filter.mp ha).2.tail he⟩

/-- The small active component has canonical signed displacements from its root. -/
theorem small_torus_component_displacements (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N s root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N s root).card + 1 < N) :
    ∀ v ∈ torusSyndromeComponent N s root,
      ∃! d : Site,
        cubicShort (torusSyndromeComponent N s root).card d ∧
          v.2 = root.2 + torusProject N d :=
  by
  let U := torusSyndromeComponent N s root
  have hroot : root ∈ U :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hr⟩, Relation.ReflTransGen.refl⟩
  apply smallConnectedTorus_lifts N U root hroot (by dsimp [U]; omega)
  intro b hb
  have hU := (mem_filter.mp hb).2
  induction hU with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v hpath hedge ih =>
    obtain ⟨hu, hv, p, hup, hvp⟩ := hedge
    have huu : u ∈ U := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu⟩, hpath⟩
    exact (ih huu).tail ⟨huu, hb, torusIncidentChecks_short_edge N p u v hup hvp⟩

/-- The lifted typed support dispatches each actual selected active site to its
unique signed chart position while preserving the type. -/
def smallComponentChart (N : ℕ) [NeZero N] (s : TorusCheckPair N) (root : TypedTorusCheck N)
    (hr : torusTypedBit N s root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N s root).card + 1 < N)
    (v : ↥(torusSyndromeComponent N s root)) : TypedCheckSite :=
  (v.val.1,
    torusRepresentative N root.2 +
      (small_torus_component_displacements N s root hr hN v.val v.property).choose)

theorem smallComponentChart_project (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N s root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N s root).card + 1 < N)
    (v : ↥(torusSyndromeComponent N s root)) :
    projectTypedCheck N (smallComponentChart N s root hr hN v) = v.val :=
  by
  have h :=
    (small_torus_component_displacements N s root hr hN v.val v.property).choose_spec.1.2
  apply Prod.ext
  · rfl
  change torusProject N (torusRepresentative N root.2 + _) = v.val.2
  rw [map_add, torusRepresentative_rightInv]
  exact h.symm

/-- For an equation touching a lifted species, every active torus incident member
has precisely the same lattice representative as that equation assigns it. -/
theorem smallComponentChart_incident_exact (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N s root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N s root).card + 1 < N) (p : Site)
    (a : ↥(torusSyndromeComponent N s root))
    (ha : smallComponentChart N s root hr hN a ∈ incidentChecks p) (b : TypedCheckSite)
    (hb : b ∈ incidentChecks p) (hbact : torusTypedBit N s (projectTypedCheck N b) ≠ 0) :
    ∃ v : ↥(torusSyndromeComponent N s root), smallComponentChart N s root hr hN v = b :=
  by
  let Ncmp := (torusSyndromeComponent N s root).card
  let u := (small_torus_component_displacements N s root hr hN a.val a.property).choose
  have hu :=
    (small_torus_component_displacements N s root hr hN a.val a.property).choose_spec.1
  have ha' : a.val ∈ torusIncidentChecks N (torusProject N p) :=
    by
    rw [← torusIncidentChecks_project, ← smallComponentChart_project N s root hr hN a]
    exact List.mem_map.mpr ⟨_, ha, rfl⟩
  have hb' : projectTypedCheck N b ∈ torusIncidentChecks N (torusProject N p) :=
    by
    rw [← torusIncidentChecks_project]
    exact List.mem_map.mpr ⟨_, hb, rfl⟩
  have hact : torusTypedBit N s a.val ≠ 0 := (mem_filter.mp (mem_filter.mp a.property).1).2
  have hnew :=
    component_closed N s root a.property
      (show torusSyndromeTouch N s a.val (projectTypedCheck N b) from
        ⟨hact, hbact, ⟨_, ha', hb'⟩⟩)
  let v : ↥(torusSyndromeComponent N s root) := ⟨projectTypedCheck N b, hnew⟩
  let d := b.2 - (smallComponentChart N s root hr hN a).2
  let v' := (small_torus_component_displacements N s root hr hN v.val v.property).choose
  have hv :=
    (small_torus_component_displacements N s root hr hN v.val v.property).choose_spec.1
  have hd : cubicShort 1 d := by
    intro i
    have ha'' := incidentChecks_coordinate_bounds p _ ha i
    have hb'' := incidentChecks_coordinate_bounds p _ hb i
    change
      -(1 : ℤ) ≤ axisCoordinate i (b.2 - (smallComponentChart N s root hr hN a).2) ∧
        axisCoordinate i (b.2 - (smallComponentChart N s root hr hN a).2) ≤ (1 : ℤ)
    rw [sub_eq_add_neg, cubicAxis_add, cubicAxis_neg]
    exact ⟨by omega, by omega⟩
  have hproj : v.val.2 = a.val.2 + torusProject N d :=
    by
    have hh := congrArg Prod.snd (smallComponentChart_project N s root hr hN a)
    change torusProject N (smallComponentChart N s root hr hN a).2 = a.val.2 at hh
    change
      torusProject N b.2 =
        a.val.2 + torusProject N (b.2 - (smallComponentChart N s root hr hN a).2)
    rw [map_sub, hh]
    abel
  have he :=
    smallConnectedTorus_closing_edge N Ncmp hN root a.val v.val u v' d hu.1 hv.1 hd hu.2 hv.2
      hproj
  refine ⟨v, Prod.ext rfl ?_⟩
  change torusRepresentative N root.2 + v' = b.2
  rw [← he]
  change torusRepresentative N root.2 + (u + (b.2 - (torusRepresentative N root.2 + u))) = b.2
  abel

end
end U1.Chi
