/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualTargetWitness
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# C143: exact rooted-isomorphism interpretation of the actual target count

The only local import is the exact accepted C143ActualTargetWitness source,
SHA-256 c994f51f601b02dd000b6b16d144c679c1a57538cb8651f2ecf16c040c14a39d.
Its targetPhi and targetPhi_eq_matchCount are reused without redefinition.
Matching assignments are put in explicit bijection with none-fixed graph
isomorphisms from the labelled target to the actual host. All adjacency pairs,
including roots, reversed interior pairs and loops, are covered. An explicit
automorphism torsor then derives the target's rooted-automorphism count.

V is any finite type, including empty/singleton interiors, and F is any simple
graph of the same order. The counting equivalence has no coupling premises.
The targetPhi conclusions require real J != 0 and permit every real U,
including zero; connectedness is unnecessary for this algebraic conclusion.
There is no assumed desired isomorphism/count/adjacency law in the final cases
theorem. Its witness and no-witness branches are proved below. No physical
response/data-equality, finite-jet, global identification or resource theorem
is claimed. The accepted Recipe/Access endpoints keep their original premises.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualTargetCounting

open AbPhLean.C143ActualTargetWitness

universe u v
attribute [local instance] Classical.propDecidable

/-- Graph isomorphisms from F to G that fix the distinguished vertex none. -/
def RootedIso {A : Type u} {B : Type v}
    (F : SimpleGraph (Option A)) (G : SimpleGraph (Option B)) :=
  {phi : F ≃g G // phi none = none}

/-- Automorphisms of the rooted graph that fix the distinguished root. -/
abbrev RootedAut {A : Type u} (F : SimpleGraph (Option A)) := RootedIso F F

/-- Removing and restoring none recovers any none-fixed equivalence. -/
theorem optionCongr_removeNone_root {A : Type u} {B : Type v}
    (q : Option A ≃ Option B) (hq : q none = none) :
    Equiv.optionCongr (Equiv.removeNone q) = q := by
  apply Equiv.ext
  intro x
  cases x with
  | none => exact hq.symm
  | some a =>
    change some (Equiv.removeNone q a) = q (some a)
    apply Equiv.removeNone_some q
    cases h : q (some a) with
    | none => cases q.injective (h.trans hq.symm)
    | some b => exact ⟨b, rfl⟩

variable {V : Type u} [Fintype V]
variable (G : SimpleGraph (Option V))
variable (F : SimpleGraph (Option (Fin (Fintype.card V))))

/-- The ordered bits determine the full adjacency relation in both directions. -/
theorem matches_iff_all_adjacency (e : V ≃ Fin (Fintype.card V)) :
    Matches G F e ↔ ∀ x y : Option (Fin (Fintype.card V)),
      G.Adj ((Equiv.optionCongr e.symm) x) ((Equiv.optionCongr e.symm) y) ↔ F.Adj x y := by
  constructor
  · intro hm
    have hroot (i : Fin (Fintype.card V)) :
        G.Adj none (some (e.symm i)) ↔ F.Adj none (some i) :=
      hm (.inl i)
    have hinter (i j : Fin (Fintype.card V)) (hij : i.val < j.val) :
        G.Adj (some (e.symm i)) (some (e.symm j)) ↔ F.Adj (some i) (some j) := by
      have hbit := hm (.inr ⟨j, ⟨i.val, hij⟩⟩)
      have hlow : lower j ⟨i.val, hij⟩ = i := Fin.ext rfl
      change G.Adj (some (e.symm (lower j ⟨i.val, hij⟩))) (some (e.symm j)) ↔
        F.Adj (some (lower j ⟨i.val, hij⟩)) (some j) at hbit
      simpa only [hlow] using hbit
    intro x y
    cases x with
    | none =>
      cases y with
      | none =>
        change G.Adj none none ↔ F.Adj none none
        simp
      | some i => exact hroot i
    | some i =>
      cases y with
      | none =>
        change G.Adj (some (e.symm i)) none ↔ F.Adj (some i) none
        exact (G.adj_comm _ _).trans ((hroot i).trans (F.adj_comm _ _))
      | some j =>
        change G.Adj (some (e.symm i)) (some (e.symm j)) ↔ F.Adj (some i) (some j)
        rcases lt_trichotomy i.val j.val with hij | heq | hji
        · exact hinter i j hij
        · have hij : i = j := Fin.ext heq
          subst j
          simp
        · exact (G.adj_comm _ _).trans ((hinter j i hji).trans (F.adj_comm _ _))
  · intro hall b
    exact hall (bitEnds b).1 (bitEnds b).2

/-- A rooted graph isomorphism derives a matching assignment via its inverse. -/
theorem rootedIso_removeNone_matches (phi : RootedIso F G) :
    Matches G F (Equiv.removeNone phi.val.toEquiv.symm) := by
  apply (matches_iff_all_adjacency G F _).mpr
  have hnone : phi.val.toEquiv.symm none = none :=
    (Equiv.option_symm_apply_none_iff phi.val.toEquiv).mpr phi.property
  have hforward :
      Equiv.optionCongr (Equiv.removeNone phi.val.toEquiv.symm).symm = phi.val.toEquiv := by
    rw [Equiv.optionCongr_symm, optionCongr_removeNone_root _ hnone, Equiv.symm_symm]
  intro x y
  rw [hforward]
  exact phi.val.map_rel_iff

/-- Extend a matching interior assignment to an isomorphism that fixes the root. -/
def matchingToRootedIso
    (e : {e : V ≃ Fin (Fintype.card V) // Matches G F e}) : RootedIso F G :=
  ⟨{ toEquiv := Equiv.optionCongr e.val.symm
     map_rel_iff' := fun {x y} =>
       ((matches_iff_all_adjacency G F e.val).mp e.property) x y }, rfl⟩

/-- Restrict a rooted isomorphism to its matching interior assignment. -/
def rootedIsoToMatching (phi : RootedIso F G) :
    {e : V ≃ Fin (Fintype.card V) // Matches G F e} :=
  ⟨Equiv.removeNone phi.val.toEquiv.symm, rootedIso_removeNone_matches G F phi⟩

theorem matching_roundtrip (e : {e : V ≃ Fin (Fintype.card V) // Matches G F e}) :
    rootedIsoToMatching G F (matchingToRootedIso G F e) = e := by
  apply Subtype.ext
  change Equiv.removeNone (Equiv.optionCongr e.val.symm).symm = e.val
  rw [← Equiv.optionCongr_symm, Equiv.removeNone_optionCongr, Equiv.symm_symm]

theorem rootedIso_roundtrip (phi : RootedIso F G) :
    matchingToRootedIso G F (rootedIsoToMatching G F phi) = phi := by
  apply Subtype.ext
  apply RelIso.toEquiv_injective
  change Equiv.optionCongr (Equiv.removeNone phi.val.toEquiv.symm).symm = phi.val.toEquiv
  have hnone : phi.val.toEquiv.symm none = none :=
    (Equiv.option_symm_apply_none_iff phi.val.toEquiv).mpr phi.property
  rw [Equiv.optionCongr_symm, optionCongr_removeNone_root _ hnone, Equiv.symm_symm]

/-- Equivalence between matching assignments and rooted target isomorphisms. -/
def matchingIsoEquiv :
    {e : V ≃ Fin (Fintype.card V) // Matches G F e} ≃ RootedIso F G where
  toFun := matchingToRootedIso G F
  invFun := rootedIsoToMatching G F
  left_inv := matching_roundtrip G F
  right_inv := rootedIso_roundtrip G F

/-- Cardinality is transported through the derived equivalence, never supplied. -/
theorem matchCount_eq_rootedIso : matchCount G F = Nat.card (RootedIso F G) := by
  calc
    matchCount G F = Fintype.card {e : V ≃ Fin (Fintype.card V) // Matches G F e} := by
      simpa only [matchCount, matchingAssignments] using
        (Fintype.card_subtype (Matches G F)).symm
    _ = Nat.card {e : V ≃ Fin (Fintype.card V) // Matches G F e} :=
      Nat.card_eq_fintype_card.symm
    _ = Nat.card (RootedIso F G) := Nat.card_congr (matchingIsoEquiv G F)

/-- Explicit target-automorphism torsor, with both maps and both inverses. -/
def rootedAutIsoEquiv (phi0 : RootedIso F G) : RootedAut F ≃ RootedIso F G where
  toFun alpha :=
    ⟨alpha.val.trans phi0.val,
      (congrArg phi0.val alpha.property).trans phi0.property⟩
  invFun psi :=
    ⟨psi.val.trans phi0.val.symm,
      (congrArg phi0.val.symm psi.property).trans
        ((Equiv.option_symm_apply_none_iff phi0.val.toEquiv).mpr phi0.property)⟩
  left_inv alpha := by
    apply Subtype.ext
    apply RelIso.ext
    intro x
    exact RelIso.symm_apply_apply phi0.val (alpha.val x)
  right_inv psi := by
    apply Subtype.ext
    apply RelIso.ext
    intro x
    exact RelIso.apply_symm_apply phi0.val (psi.val x)

theorem rootedIso_card_eq_aut (phi0 : RootedIso F G) :
    Nat.card (RootedIso F G) = Nat.card (RootedAut F) :=
  (Nat.card_congr (rootedAutIsoEquiv G F phi0)).symm

theorem matchCount_zero_of_not_iso (h : ¬ Nonempty (RootedIso F G)) : matchCount G F = 0 := by
  rw [matchCount_eq_rootedIso G F]
  let : IsEmpty (RootedIso F G) := ⟨fun phi => h ⟨phi⟩⟩
  exact Nat.card_of_isEmpty

variable (J U : ℝ)

theorem targetPhi_eq_rootedIso (hJ : J ≠ 0) :
    targetPhi G F J U = (Nat.card (RootedIso F G) : ℂ) / ((Fintype.card V).factorial : ℂ) := by
  rw [targetPhi_eq_matchCount G F J U hJ, matchCount_eq_rootedIso G F]

theorem targetPhi_eq_aut_of_iso (hJ : J ≠ 0) (phi0 : RootedIso F G) :
    targetPhi G F J U = (Nat.card (RootedAut F) : ℂ) / ((Fintype.card V).factorial : ℂ) := by
  rw [targetPhi_eq_rootedIso G F J U hJ, rootedIso_card_eq_aut G F phi0]

theorem targetPhi_eq_zero_of_not_iso (hJ : J ≠ 0) (h : ¬ Nonempty (RootedIso F G)) :
    targetPhi G F J U = 0 := by
  rw [targetPhi_eq_matchCount G F J U hJ, matchCount_zero_of_not_iso G F h]
  simp

/-- The actual source-normalized algebraic invariant, with no supplied iso/count. -/
theorem targetPhi_eq_source_cases (hJ : J ≠ 0) :
    targetPhi G F J U = if Nonempty (RootedIso F G) then
      (Nat.card (RootedAut F) : ℂ) / ((Fintype.card V).factorial : ℂ) else 0 := by
  by_cases h : Nonempty (RootedIso F G)
  · rw [ite_eq_left h]
    exact targetPhi_eq_aut_of_iso G F J U hJ (Classical.choice h)
  · rw [ite_eq_right h]
    exact targetPhi_eq_zero_of_not_iso G F J U hJ h

end AbPhLean.C143ActualTargetCounting
