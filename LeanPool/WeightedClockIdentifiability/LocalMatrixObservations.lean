/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.MatrixObservations

/-! Restricting measured edges does not remove remote physical states. Actual
global determinant responses at selected singleton/pair controls depend on
the corresponding principal transfer entries. No remote nonflatness is needed.
-/

@[expose] public section

namespace CXS6106n.LocalMatrixObservations
open Matrix MatrixObservations ObservationSeparation SparseDeterminants
noncomputable section
variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

theorem selected_singleton (A B : Matrix E E ℝ) (e : I → E) (i : I) (d : ℝ) :
    response A B (singletonIncrement (e i) d) =
      response (A.submatrix e e) (B.submatrix e e) (singletonIncrement i d) := by
  simp [response, singleton_det, submatrix_apply]

theorem selected_pair (A B : Matrix E E ℝ) (e : I → E) (he : Function.Injective e)
    (i j : I) (hij : i ≠ j) (d : ℝ) :
    response A B (pairIncrement (e i) (e j) d) =
      response (A.submatrix e e) (B.submatrix e e) (pairIncrement i j d) := by
  simp [response, pair_det _ _ _ (fun h => hij (he h)), pair_det _ _ _ hij,
    submatrix_apply]

/-- Nonvanishing response denominators at the selected singleton and pair settings. -/
def SelectedDenominators (allowed : I → I → Prop) (A : Matrix E E ℝ) (e : I → E) : Prop :=
  (∀ i, ∀ d ∈ ({1,2} : Finset ℝ), (1 + diagonal (singletonIncrement (e i) d) * A).det ≠ 0) ∧
  (∀ i j, allowed i j → ∀ d ∈ ({1,2} : Finset ℝ),
    (1 + diagonal (pairIncrement (e i) (e j) d) * A).det ≠ 0)

theorem selected_denominators (allowed : I → I → Prop)
    (hdistinct : ∀ i j, allowed i j → i ≠ j) (A : Matrix E E ℝ)
    (e : I → E) (he : Function.Injective e)
    (hd : SelectedDenominators allowed A e) :
    Denominators allowed (A.submatrix e e) := by
  constructor
  · intro i d hmem
    simpa [singleton_det, submatrix_apply] using hd.1 i d hmem
  · intro i j hij d hmem
    have hne := hdistinct i j hij
    simpa [pair_det _ _ _ (fun h => hne (he h)), pair_det _ _ _ hne,
      submatrix_apply] using hd.2 i j hij d hmem

/-- Local invariant identification against arbitrary real global competitors.
Only selected settings and local reference nonflatness enter the premises. -/
theorem selected_observations_determine_invariants
    (allowed : I → I → Prop) (hdistinct : ∀ i j, allowed i j → i ≠ j)
    (e : I → E) (he : Function.Injective e) (A B A' B' : Matrix E E ℝ)
    (hd : SelectedDenominators allowed A e) (hd' : SelectedDenominators allowed A' e)
    (hs1 : ∀ i,
      response A' B' (singletonIncrement (e i) 1) = response A B (singletonIncrement (e i) 1))
    (hs2 : ∀ i,
      response A' B' (singletonIncrement (e i) 2) = response A B (singletonIncrement (e i) 2))
    (hp1 : ∀ i j, allowed i j →
      response A' B' (pairIncrement (e i) (e j) 1) = response A B (pairIncrement (e i) (e j) 1))
    (hp2 : ∀ i j, allowed i j →
      response A' B' (pairIncrement (e i) (e j) 2) = response A B (pairIncrement (e i) (e j) 2))
    (hflat : NonflatTable allowed (table (A.submatrix e e) (B.submatrix e e))) :
    (∀ i, A' (e i) (e i) = A (e i) (e i) ∧ B' (e i) (e i) = B (e i) (e i)) ∧
    (∀ i j, allowed i j →
      principalMinor₂ (A'.submatrix e e) i j = principalMinor₂ (A.submatrix e e) i j ∧
      principalMinor₂ (B'.submatrix e e) i j = principalMinor₂ (B.submatrix e e) i j ∧
      A' (e i) (e j) * A' (e j) (e i) = A (e i) (e j) * A (e j) (e i) ∧
      B' (e i) (e j) * B' (e j) (e i) = B (e i) (e j) * B (e j) (e i)) := by
  apply observations_determine_invariants allowed hdistinct
    (A.submatrix e e) (B.submatrix e e) (A'.submatrix e e) (B'.submatrix e e)
    (selected_denominators allowed hdistinct A e he hd)
    (selected_denominators allowed hdistinct A' e he hd')
  · intro i; simpa only [selected_singleton] using hs1 i
  · intro i; simpa only [selected_singleton] using hs2 i
  · intro i j hij
    simpa only [selected_pair _ _ e he i j (hdistinct i j hij)] using hp1 i j hij
  · intro i j hij
    simpa only [selected_pair _ _ e he i j (hdistinct i j hij)] using hp2 i j hij
  · exact hflat

end
end CXS6106n.LocalMatrixObservations
