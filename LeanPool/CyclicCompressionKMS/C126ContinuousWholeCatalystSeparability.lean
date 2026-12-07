/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ContinuousCyclicCorrelation
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
Focused whole-catalyst separability join. Root alone adopts.
The bounded compact-hull section has passed an isolated necessary pilot;
this full source requires its own ordinary compiler and axiom acceptance.

One bounded join: the already accepted continuous cyclic output is in the
REAL finite convex hull of density products across emitted T / WHOLE Cat.
The finite-dimensional compact-hull argument below uses the compact standard
simplex of nonnegative real weights summing to one.
No entropy, new channel existence, universal law discretisation, or claim
about internal separability of rho occurs here. Root alone adopts.
-/

@[expose] public section

noncomputable section

namespace C126ContinuousWholeCatalystSeparability

open MeasureTheory C126TypedCyclicDraft C126ContinuousExpectationBridge
open C126ContinuousLawPhysicalStates C126TypedCyclicPhysicalRealization
open C126ContinuousCyclicCorrelation
open scoped BigOperators

section CompactHull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero-weight padding. The extra entries use an existing point of K;
there is no finite-set assumption on K. -/
theorem pad_finite_combination {K : Set E} (z0 : K) {n k : ℕ}
    (hnk : n ≤ k) (w : Fin n → ℝ) (z : Fin n → K)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {x : E}
    (hx : ∑ i, w i • (z i : E) = x) :
    ∃ (W : Fin k → ℝ) (Z : Fin k → K),
      (∀ i, 0 ≤ W i) ∧ ∑ i, W i = 1 ∧ ∑ i, W i • (Z i : E) = x := by
  classical
  induction k, hnk using Nat.le_induction with
  | base => exact ⟨w, z, hw, hs, hx⟩
  | succ k hnk ih =>
    obtain ⟨W, Z, hW, hS, hX⟩ := ih
    refine ⟨Fin.cons 0 W, Fin.cons z0 Z, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa only [Fin.cons_succ] using hW j
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add] using hS
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_smul,
        zero_add] using hX

variable [FiniteDimensional ℝ E]

/-- Carathéodory + ambient dimension + zero padding, at one fixed cardinality.
This is the new compactness interface; all premises are ordinary hull or
finite-dimensional data, never a desired separability/closedness premise. -/
theorem bounded_combination {K : Set E} (hK : K.Nonempty)
    {x : E} (hx : x ∈ convexHull ℝ K) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ)
      (z : Fin (Module.finrank ℝ E + 1) → K),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • (z i : E) = x := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hAI, htx⟩ := hx
  have hcard : Fintype.card t ≤ Module.finrank ℝ E + 1 :=
    hAI.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ
        (Set.range ((↑) : t → E)))) 1)
  obtain ⟨v, hv, hs, hsum⟩ := Finset.mem_convexHull'.mp htx
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  let w : Fin (Fintype.card t) → ℝ := fun i => v (e i)
  let z : Fin (Fintype.card t) → K := fun i => ⟨(e i : E), ht (e i).property⟩
  have hw : ∀ i, 0 ≤ w i := fun i => hv (e i) (e i).property
  have hws : ∑ i, w i = 1 := by
    calc
      ∑ i, w i = ∑ j : t, v j := e.sum_comp (fun j : t => v j)
      _ = ∑ j ∈ t, v j := Finset.sum_coe_sort t v
      _ = 1 := hs
  have hwx : ∑ i, w i • (z i : E) = x := by
    calc
      ∑ i, w i • (z i : E) = ∑ j : t, v j • (j : E) :=
        e.sum_comp (fun j : t => v j • (j : E))
      _ = ∑ j ∈ t, v j • j := Finset.sum_coe_sort t (fun j : E => v j • j)
      _ = x := hsum
  obtain ⟨z0, hz0⟩ := hK
  exact pad_finite_combination ⟨z0, hz0⟩ hcard w z hw hws hwx

/-- Convex hull of the actual compact range is compact in the finite real
dimensional ambient space. The proof uses a SINGLE finite simplex and K^N,
not compactness of an arbitrary union of finite convex hulls. -/
theorem compact_convexHull (K : Set E) (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  by_cases hne : K.Nonempty
  · let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let N := Module.finrank ℝ E + 1
    let Data := Convexity.StdSimplex ℝ (Fin N) × (Fin N → K)
    let bary : Data → E := fun p => ∑ i, p.1.weights i • (p.2 i : E)
    have hcont : Continuous bary := by
      unfold bary
      exact continuous_finsetSum _ fun i _ =>
        ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).smul
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
    have hrange : Set.range bary = convexHull ℝ K := by
      apply Set.Subset.antisymm
      · rintro _ ⟨p, rfl⟩
        exact mem_convexHull_of_exists_fintype (fun i => p.1.weights i) (fun i => (p.2 i : E))
          p.1.weights_nonneg p.1.total_of_fintype (fun i => (p.2 i).property) rfl
      · intro x hx
        obtain ⟨w, z, hw, hs, hx⟩ := bounded_combination hne hx
        let s : Convexity.StdSimplex ℝ (Fin N) :=
          { weights := Finsupp.equivFunOnFinite.symm w
            nonneg := fun i => by simpa using hw i
            total := by simpa [Finsupp.sum_fintype] using hs }
        exact ⟨(s, z), hx⟩
    rw [← hrange]
    exact isCompact_range hcont
  · have hEmpty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hEmpty, convexHull_empty]
    exact isCompact_empty

end CompactHull

/-- Density products at the scientifically relevant external bipartition.
The right factor is one density on ALL of B, with arbitrary internal structure. -/
def productDensity (A B : Type) [Fintype A] [Fintype B] : Set (Mat (A × B)) :=
  {X | ∃ (a : Mat A) (b : Mat B), Density (Matrix.of a) ∧
    Density (Matrix.of b) ∧ X = tensor a b}

/-- REAL finite convex decomposition, without closure in the definition. -/
def Separable {A B : Type} [Fintype A] [Fintype B] (X : Mat (A × B)) : Prop :=
  X ∈ convexHull ℝ (productDensity A B)

section CompactLaw

variable {Q : Type} [MeasurableSpace Q] [TopologicalSpace Q] [CompactSpace Q]
  [OpensMeasurableSpace Q] (mu : Measure Q) [IsProbabilityMeasure mu]

/-- The SAME accepted continuous-law output, with no sigma/error premise,
is a finite mixture of density products across T / WHOLE Cat S T m. -/
theorem lawOmega_separable {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (m : ℕ) : Separable (lawOmega mu rho theta m) := by
  classical
  let f : Q → Mat (T × Cat S T m) :=
    fun q => tensor (theta q) (wholeAtom rho (theta q) m)
  have hf : Continuous f := continuous_pi fun a =>
    continuous_pi (continuous_whole_joint_entry rho theta hc m a)
  have hi : Integrable f mu := matrix_integrable_of_continuous_entries mu f
    (continuous_whole_joint_entry rho theta hc m)
  have hK : IsCompact (Set.range f) := isCompact_range hf
  have hClosed : IsClosed (convexHull ℝ (Set.range f)) :=
    (compact_convexHull (Set.range f) hK).isClosed
  have hMem : (∫ q, f q ∂mu) ∈ convexHull ℝ (Set.range f) :=
    (convex_convexHull ℝ (Set.range f)).integral_mem hClosed
      (Filter.Eventually.of_forall (fun q =>
        subset_convexHull ℝ (Set.range f) (Set.mem_range_self q))) hi
  have hProducts : Set.range f ⊆ productDensity T (Cat S T m) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨theta q, wholeAtom rho (theta q) m, htheta q,
      wholeAtom_density rho (theta q) hrho (htheta q) m, rfl⟩
  change lawOmega mu rho theta m ∈ convexHull ℝ (productDensity T (Cat S T m))
  rw [lawOmega_eq_integral_whole, entrywiseIntegral_eq_integral mu f hi]
  exact convexHull_mono hProducts hMem

/-- Literal accepted ACTUAL map output, identified using the same true
n-copy common-law equation. No separability or desired-output premise. -/
theorem actual_cyclic_separable {S T : Type} [Fintype S] [Fintype T]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (m : ℕ)
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hLaw : F (power rho (m + 1)) =
      entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    Separable (actualCyclicMap m F (tensor rho (lawTau mu rho theta m))) := by
  have hOut := (compact_continuous_law_realized_actual_endpoints
    mu rho theta hc hrho.2 (fun q => (htheta q).2) m F hLaw).1
  rw [hOut]
  exact lawOmega_separable mu rho theta hc hrho htheta m

attribute [local instance] Classical.propDecidable

/-- Physical companion: the SAME all-input Kraus representation identifies
the physical map. Completeness also gives the accepted genuine Kraus protocol.
No channel existence is inferred from the linear-map type. -/
theorem actual_cyclic_physical_separable {S T R : Type}
    [Fintype S] [Fintype T] [Fintype R]
    (rho : Mat S) (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b))
    (hrho : Density (Matrix.of rho)) (htheta : ∀ q, Density (Matrix.of (theta q)))
    (m : ℕ) (V : R → Rect (Basis T (m + 1)) (Basis S (m + 1)))
    (F : Mat (Basis S (m + 1)) →ₗ[ℂ] Mat (Basis T (m + 1)))
    (hRep : Represents V F) (hComplete : Complete V)
    (hLaw : F (power rho (m + 1)) =
      entrywiseIntegral mu (fun q => power (theta q) (m + 1))) :
    Complete (physicalKraus m V) ∧
      Separable (Matrix.of.symm (physicalCyclicMap m V
        (Matrix.of (tensor rho (lawTau mu rho theta m))))) := by
  refine ⟨physicalKraus_complete m V hComplete, ?_⟩
  rw [physicalCyclicMap_eq_actualCyclicMap m V F hRep]
  simpa only [Equiv.symm_apply_apply] using
    actual_cyclic_separable mu rho theta hc hrho htheta m F hLaw

end CompactLaw
end C126ContinuousWholeCatalystSeparability
