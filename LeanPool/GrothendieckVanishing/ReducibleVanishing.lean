/-
Copyright (c) 2026 Vasily Ilin, Brian Nugent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, Brian Nugent
-/
module

public import LeanPool.GrothendieckVanishing.CohomologyAPI
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
import LeanPool.GrothendieckVanishing.ClosedImmersionCohomology
import LeanPool.GrothendieckVanishing.TopologicalKrullDim
import Mathlib.Data.Rat.Floor

/-!
# Reduction to irreducible spaces

Vanishing on each irreducible component implies vanishing on the whole Noetherian space.
The reduction uses the stalks of the kernel of restriction to each closed component.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Order Limits Opposite

theorem reducible_vanishing
    (X : TopCat.{u}) [NoetherianSpace X]
    (n : ℕ) (hn : n > topologicalKrullDim X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (_ : ¬ IrreducibleSpace X)
    (ih_irred : ∀ (Y : TopCat.{u}) [NoetherianSpace Y]
      [IrreducibleSpace Y] (G : TopCat.Sheaf AddCommGrpCat.{u} Y),
      topologicalKrullDim Y ≤ topologicalKrullDim X →
      n > topologicalKrullDim Y →
      Subsingleton (Sheaf.H G n)) :
    Subsingleton (Sheaf.H F n) := by
  classical
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := X)
  suffices ∀ (s : Finset (Set X)),
      (∀ Z ∈ s, Z ∈ irreducibleComponents X) →
      ∀ (Gsh : TopCat.Sheaf AddCommGrpCat.{u} X),
      (∀ x : X, x ∉ ⋃₀ (s : Set (Set X)) →
        ∀ (a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj Gsh.obj),
        a = 0) →
      Subsingleton (Sheaf.H Gsh n) by
    exact this hfin.toFinset (by simp) F (fun x hx ↦ absurd (by
      simpa [Set.Finite.toFinset] using Set.mem_sUnion.mp
        (sUnion_irreducibleComponents (X := (↑X : Type u)) ▸ Set.mem_univ x)) hx)
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro _ Gsh hG_stalks
    exact sheafH_subsingleton_of_isZero
      (sheaf_isZero_of_zero_stalks X Gsh.property (fun x a ↦ hG_stalks x (by simp) a)) n
  | @insert Z s' hZ_notin ih =>
    intro hs_irred Gsh hG_stalks
    have hZ_comp := hs_irred Z (Finset.mem_insert_self Z s')
    have hZ_closed := isClosed_of_mem_irreducibleComponents Z hZ_comp
    let GZ := ((TopCat.Sheaf.pullback AddCommGrpCat.{u} (TopCat.closedIncl hZ_closed)).obj Gsh)
    let S := closedImmersionSES (Z := Z) (hZ := hZ_closed) Gsh
    have hSE := closedImmersionSES_shortExact (Z := Z) (hZ := hZ_closed) Gsh
    have hker : Subsingleton (Sheaf.H S.X₁ n) :=
      ih (fun Z' hZ' ↦ hs_irred Z' (Finset.mem_insert_of_mem hZ')) S.X₁ fun x hx a ↦ by
        by_cases hxZ : x ∈ Z
        · have hiso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map S.g.hom) :=
            TopCat.closedIncl_unit_stalk_isIso (C := AddCommGrpCat.{u})
              (hs := hZ_closed) Gsh ⟨x, hxZ⟩
          exact stalk_zero_of_ses_g_iso S hSE x hiso a
        · have hx' : x ∉ ⋃₀ (↑(insert Z s') : Set (Set X)) := by
            rw [Finset.coe_insert, Set.sUnion_insert]
            exact fun h ↦ Or.elim h hxZ hx
          exact stalk_zero_of_shortExact_kernel S hSE x (hG_stalks x hx') a
    have : IrreducibleSpace (TopCat.of Z) := isIrreducible_iff_irreducibleSpace.mp hZ_comp.1
    exact subsingleton_sheafH_of_closedImmersion_middle
      (Z := Z) (hZ := hZ_closed) Gsh n hker
      (ih_irred (TopCat.of Z) GZ
        (topologicalKrullDim_subspace_le (X := (↑X : Type u)) Z)
        (topologicalKrullDim_subspace_lt_of_lt (X := (↑X : Type u)) Z hn))

theorem grothendieck_vanishing_of_irreducible
    (X : TopCat.{u}) [TopologicalSpace.NoetherianSpace X]
    (n : ℕ) (hn : n > topologicalKrullDim X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (ih_irred : ∀ (Y : TopCat.{u}) [TopologicalSpace.NoetherianSpace Y]
      [IrreducibleSpace Y] (m : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} Y),
      topologicalKrullDim Y ≤ topologicalKrullDim X →
      m > topologicalKrullDim Y →
      Subsingleton (Sheaf.H G m)) :
    Subsingleton (Sheaf.H F n) := by
  by_cases hEmpty : IsEmpty X
  · let := hEmpty
    simpa using sheafH_subsingleton_of_isEmpty F n
  · rw [not_isEmpty_iff] at hEmpty
    by_cases hIrred : IrreducibleSpace X
    · exact ih_irred X n F le_rfl hn
    · exact reducible_vanishing X n hn F hIrred
        (fun Y [_] [_] G hle hY ↦ ih_irred Y n G hle hY)
