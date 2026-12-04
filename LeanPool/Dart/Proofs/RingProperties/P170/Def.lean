/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000170 -/

@[expose] public section

universe u

namespace DartLean

/-- `PROP_000170`, "linearly compact": DART states it as "`R` is right linearly compact if
`R_R` is linearly compact as a module; that is, every finitely-solvable system of congruences
using right ideals is solvable."

A system of congruences is a family of cosets `c i + I i` indexed by `ι`, where the `I i` are
ideals of `R`; a *solution* is an `x` lying in every `c i + I i`, i.e. `x - c i ∈ I i` for all
`i`; the system is *finitely solvable* when every finite subfamily has a solution.

Per this project's left-handed convention we use Mathlib's `Ideal R` (`= Submodule R R`,
the *left*-ideal lattice) rather than flipping to `Rᵐᵒᵖ`; DART records `symmetric = false` for
this property, so it is a plain `RingProperty` and the two sides genuinely differ for some rings.

The index type is restricted to `Type u`, the universe of `R` itself. This is no loss of
generality: solvability of a system depends only on the *set* of congruences it comprises, and
that set injects into `Ideal R × R : Type u`, so any system is equisolvable with one indexed by a
type in `Type u`. -/
@[dart_property]
def P170 : RingProperty.{u} where
  toPred R := ∀ (ι : Type u) (I : ι → Ideal R) (c : ι → R),
    (∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ I i) → ∃ x, ∀ i, x - c i ∈ I i
  well_defined {R S} _ _ φ h := by
    intro ι J d hfin
    have key : ∀ (x : R) (i : ι),
        (x - φ.symm (d i) ∈ (J i).comap (φ : R →+* S)) ↔ (φ x - d i ∈ J i) := by
      intro x i
      rw [Ideal.mem_comap]
      simp
    have hfin' : ∀ s : Finset ι, ∃ x : R,
        ∀ i ∈ s, x - (fun i ↦ φ.symm (d i)) i ∈ (fun i ↦ (J i).comap (φ : R →+* S)) i := by
      intro s
      obtain ⟨y, hy⟩ := hfin s
      refine ⟨φ.symm y, fun i hi ↦ ?_⟩
      exact (key _ i).mpr (by simpa using hy i hi)
    obtain ⟨x, hx⟩ := h ι (fun i ↦ (J i).comap (φ : R →+* S)) (fun i ↦ φ.symm (d i)) hfin'
    exact ⟨φ x, fun i ↦ (key x i).mp (hx i)⟩

section

universe v v' w

/-- Heterogeneous transfer of `P170`'s predicate (linear compactness of `R_R`) along a ring
isomorphism `φ : R ≃+* S`, where `R` and `S` may live in *different* universes.

This is the "hard case" from the ULift instructions: the index type `ι` of a congruence system
is quantified over the ring's own universe, so `toPred R` and `toPred S` are genuinely different
statements when `R` and `S` have different universes. The key fact making the transfer possible
is that only the *data* `(I i, c i) ∈ Ideal R × R` of a congruence system matters, and that data
always lives in `R`'s own (small) universe regardless of how big the index type `ι` is: given a
system on `S`, pull each congruence back to `R` along `φ.symm` and reindex by the (small) set of
distinct congruences that occur, solve the reindexed small system using `h`, and push the
solution forward along `φ`. -/
theorem P170.of_ringEquiv {R : Type v} {S : Type v'} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ (ι : Type v) (I : ι → Ideal R) (c : ι → R),
      (∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ I i) → ∃ x, ∀ i, x - c i ∈ I i) :
    ∀ (ι : Type v') (J : ι → Ideal S) (d : ι → S),
      (∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - d i ∈ J i) → ∃ x, ∀ i, x - d i ∈ J i := by
  classical
  intro ι J d hfin
  -- The "data" map: each index gives a pulled-back congruence on `R`.
  let f : ι → Ideal R × R := fun i => (Ideal.comap (φ : R →+* S) (J i), φ.symm (d i))
  -- Reindex by the (small, `Type v`) set of distinct congruences that actually occur.
  have hfin' : ∀ s' : Finset (Set.range f),
      ∃ x : R, ∀ p : Set.range f, p ∈ s' → x - p.val.2 ∈ p.val.1 := by
    intro s'
    choose g hg using fun p : Set.range f => p.property
    obtain ⟨x, hx⟩ := hfin (s'.image g)
    refine ⟨φ.symm x, fun p hp => ?_⟩
    have hgp : g p ∈ s'.image g := Finset.mem_image_of_mem g hp
    have hxp : x - d (g p) ∈ J (g p) := hx (g p) hgp
    have hfg : f (g p) = p.val := hg p
    have hmem : φ.symm x - φ.symm (d (g p)) ∈ Ideal.comap (φ : R →+* S) (J (g p)) := by
      rw [Ideal.mem_comap]
      simpa using hxp
    rw [show p.val.1 = Ideal.comap (φ : R →+* S) (J (g p)) from (congrArg Prod.fst hfg).symm,
      show p.val.2 = φ.symm (d (g p)) from (congrArg Prod.snd hfg).symm]
    exact hmem
  obtain ⟨x₀, hx₀⟩ := h (Set.range f) (fun p => p.val.1) (fun p => p.val.2) hfin'
  refine ⟨φ x₀, fun i => ?_⟩
  have hmemi : x₀ - (⟨f i, ⟨i, rfl⟩⟩ : Set.range f).val.2 ∈ (⟨f i, ⟨i, rfl⟩⟩ : Set.range f).val.1 :=
    hx₀ ⟨f i, ⟨i, rfl⟩⟩
  have hmem : x₀ - φ.symm (d i) ∈ Ideal.comap (φ : R →+* S) (J i) := hmemi
  rw [Ideal.mem_comap] at hmem
  simpa using hmem

/-- `P170` is invariant under `ULift`. -/
theorem P170.ulift_iff : RingPropertyULifts.{v, w} P170 P170 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P170.of_ringEquiv ULift.ringEquiv h, fun h => P170.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
