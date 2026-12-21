/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.GeometricFreeze
public import LeanPool.OrdinaryChowla.Direct.Roster
public import LeanPool.OrdinaryChowla.Direct.Source
public import LeanPool.OrdinaryChowla.OrbitNet.Native

/-! # A fixed source of polynomial nilsequences

One uses all polynomial orbits on the listed spaces but only finitely
many observables, chosen once for the inverse theorem. Reading a word
on a subprogression does not change its observable.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff Roster.fin

variable {s d : ℕ} {q : ℝ}

namespace Geometry

variable {D : Geometry s d}

theorem word_affine (a : D.Observable q) (g : D.Orbit)
    (u : ℤ) (p : ℕ) :
    ∃ g' : D.Orbit, ∀ n, word a g' n = word a g (u + p * n) := by
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C (u : ℚ) + MvPolynomial.C (p : ℚ) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 (p : ℚ)) (weightedSupportLE_X _ i)
  let F := D.model.filtration.realification
  refine ⟨F.polynomialOrbitSubstitute f hf g, fun n => ?_⟩
  exact congrArg (fun y : F.Group => a.val.observable (QuotientGroup.mk y))
    (F.polynomialOrbitSubstitute_eval f hf g (fun _ => n)
      (fun _ => u + p * n) (fun _ => by simp [f]))

theorem word_codes (a : D.Observable q) : LogCodes (word a) :=
  OrbitNet.orbit_labels D.model a.val.observable a.val.lipschitz

/-- Word family parametrized by observables of complexity `q` and polynomial orbits. -/
def family (D : Geometry s d) (q : ℝ) : ModelFamily where
  Observable := D.Observable q
  Param := D.Orbit
  word := word
  bounded := word_bound
  affine a g u p _ := word_affine a g u p
  freeze := D.freeze q

end Geometry

namespace Roster

variable (B : Roster s q)

/-- Word families arising from the geometries on the roster. -/
def families (i : B.I) : ModelFamily := (B.space i).family q

/-- Finite choice of observables for each geometry on the roster. -/
abbrev Selection := ModelFamily.Selection B.families

/-- Test source formed from the selected observables and all their orbits. -/
def source (S : B.Selection) : Wave.Source := ModelFamily.source B.families S

theorem source_mem_iff (S : B.Selection) (u : ℤ → ℂ) :
    u ∈ (B.source S).tests ↔ u = 0 ∨
      ∃ i : B.I, ∃ a ∈ S i, ∃ g : (B.space i).Orbit, Geometry.word a g = u := by
  constructor
  · rintro ⟨_ | ⟨⟨i, a⟩, g⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, a.val, a.property, g, rfl⟩
  · rintro (rfl | ⟨i, a, ha, g, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨⟨i, ⟨a, ha⟩⟩, g⟩, rfl⟩

theorem source_codes (S : B.Selection) :
    LogCodes (Family.value (ModelFamily.picked B.families S)) :=
  ModelFamily.source_codes S (fun _ a => Geometry.word_codes a)

end Roster

/-- Concrete presentation of a source by a fixed finite list and a
finite set of frozen observables on each model. -/
def NativeSource (s : ℕ) (q : ℝ) (A : Wave.Source) : Prop :=
  ∃ B : Roster s q, ∃ S : B.Selection, A = B.source S

theorem NativeSource.mem {A : Wave.Source} (hA : NativeSource s q A)
    {u : ℤ → ℂ} (hu : u ∈ A.tests) : u = 0 ∨ NativeWord s q u := by
  obtain ⟨B, S, rfl⟩ := hA
  rcases (B.source_mem_iff S u).mp hu with h | ⟨i, a, _, g, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Geometry.native_word a g)

end Chowla.Direct
