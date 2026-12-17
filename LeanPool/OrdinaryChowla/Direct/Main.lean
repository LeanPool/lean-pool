/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Classes
public import LeanPool.OrdinaryChowla.Direct.Degree
public import LeanPool.OrdinaryChowla.Direct.Geometry
public import LeanPool.OrdinaryChowla.Direct.NativeDetector
public import LeanPool.OrdinaryChowla.Direct.Operations
public import LeanPool.OrdinaryChowla.Direct.Roster
public import LeanPool.OrdinaryChowla.Progressions.Estimates.LinearMapIntegralCover
public import LeanPool.OrdinaryChowla.Progressions.Lattices.NativeIntegerIntervalInverse
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.CommonVariableDimensionNiltests
public import LeanPool.OrdinaryChowla.Sieve.Selection

/-! # A simultaneous native witness and detector

The source below may be chosen once for the required inverse threshold.
Its witnesses, dictionaries and direct estimates then work at every
positive interval length.
-/

@[expose] public section

/-! ## Passing every native word to a grid lattice -/

section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

theorem exists_grid (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p →
      let q := p + (p + c) ^ c
      ∀ u, NativeWord s p u → ∃ d, ∃ D : Grid s d q, ∃ a : D.base.Observable q,
        (fun n : ℤ => a.val.eval (fun _ => n)) = u := by
  obtain ⟨c, hc, hcover⟩ :=
    RationalFilteredNilmanifold.exists_native_integral_model_cover.{0} s
  refine ⟨c, hc, ?_⟩
  rintro p hp q _ ⟨d, D, T, hT, hb, rfl⟩
  obtain ⟨B, Λ, hB, hin, hout, _, hΛ, he, hD⟩ := hcover D.model hp hT.1
  let E : Geometry s d := { L := D.L, model := D.model.withLattice Λ B hB hin hout }
  have hE : E.model.GeometryComplexityLE q :=
    hD.mono E.model (le_add_of_nonneg_left hp)
  let G : Grid s d q := ⟨E, hE, he⟩
  let T' := T.onSublattice Λ B hB hin hout hΛ
  have hT' : T'.ComplexityLE q := T.onSublattice_complexity Λ B hB hin hout hΛ
    (hT.mono (le_add_of_nonneg_right (by positivity))) hE
  exact ⟨d, G, ⟨T', hT', hb⟩, rfl⟩

end Chowla.Direct

end

/-! ## Representing every test on one common finite list of models

Every original word is realized exactly. The only approximation in the
eventual inverse statement comes later, from freezing the observables.
-/

section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The integral grid lets equality of the finite codes induce an
isomorphism, preserving the observable values exactly. -/
theorem Grid.Same.transport {s d : ℕ} {q r : ℝ} {D E : Grid s d q} (h : Grid.Same D E)
    (hq : 0 ≤ q) (hr : q + (q + 2) ^ 2 ≤ r) (a : D.base.Observable q) :
    ∃ b : E.base.Observable r, ∀ n : ℤ, b.val.eval (fun _ => n) = a.val.eval (fun _ => n) := by
  have hD : bchSubgroupCoordinates D.base.model.basis D.base.model.lattice =
      scaledIntegerGrid E.base.model.grid := by rw [D.lattice, h.1]
  let e := RationalFilteredNilmanifold.nativeModelEquivOfCoordinates D.base.model
    E.base.model h.2 E.base.model.grid hD E.lattice
  exact ⟨⟨e.transport a.val,
    (e.transport_complexity a.val hq a.property.1 E.budget).mono hr, a.property.2⟩,
    fun n => e.transport_eval a.val (fun _ => n)⟩

/-- The same finite family works for all lengths, input words and
shifts. The complexity exponent depends only on the filtration degree. -/
theorem exists_roster (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C) ^ C),
      ∀ u, NativeWord s p u → B.Realizes u := by
  obtain ⟨c, _, hgrid⟩ := exists_grid s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro p hp
  let q := p + (p + c) ^ c
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : q + (q + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [q, Q, X, Polynomial.eval₂_pow] using hbudget p hp
  have hqr : q ≤ (p + C) ^ C := (le_add_of_nonneg_right (sq_nonneg _)).trans hr
  obtain ⟨B, hB⟩ := exists_grid_roster s hq hqr
  refine ⟨B, fun u hu => ?_⟩
  obtain ⟨d, D, a, rfl⟩ := hgrid p hp u hu
  obtain ⟨E, he, hE⟩ := hB d D
  obtain ⟨b, hb⟩ := he.transport hq hr a
  rw [← show (fun n : ℤ => b.val.eval (fun _ => n)) =
    (fun n : ℤ => a.val.eval (fun _ => n)) from funext hb]
  exact hE b

end Chowla.Direct

end

/-! ## The native inverse theorem as a witness on a zero-based interval -/

section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff
  Geometry.lie Geometry.algebra Geometry.topology Geometry.topologicalAdd
  Geometry.continuousSMul Geometry.hausdorff

/-- The complexity budget for every detected test is the same as the
exponent in its correlation lower bound. -/
theorem exists_native_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C) ^ C)))
        (NativeWord s ((p + C) ^ C)) := by
  obtain ⟨C, hC, hinv⟩ := exists_native_integer_interval_inverse s hs
  refine ⟨C, hC, ?_⟩
  intro p hp M hM f hf hG
  let : NeZero M := ⟨hM.ne'⟩
  have h := hinv 0 M hp f
  rw [zero_add] at h
  obtain ⟨V, hV⟩ := h hf hG.le
  let D : Geometry s V.dim := { L := V.L, model := V.model }
  exact ⟨fun x => V.test.eval (fun _ => x),
    ⟨V.dim, D, V.test, V.complexity, hV, rfl⟩, V.correlation⟩

end Chowla.Direct

end

open OAI.Erdos3 Real

namespace Chowla.Direct

theorem exists_source (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s + 1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A :=
  source_of_native s hs δ hδ (exists_native_inverse s hs) (exists_roster s) (exists_cyclic_native s)

end Chowla.Direct
