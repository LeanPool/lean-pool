/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.ReciprocalPivots
public import LeanPool.C179Clock.C179Recovered.C179.RowFilter
public import Mathlib.Tactic.FieldSimp

/-! # Private Rotation

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open Matrix
variable {K : Type*} [Field K]
/-- Rotations by a nontrivial phase that change just one pivot at a time. -/
structure PivotRotations (U : Cell → K) (z : K) : Prop where
  nz : z ≠ 0
  nt : z ≠ 1
  rot : ∀ i, ∃ σ : K ≃+* K, σ z = z ∧ σ (U (piv i)) = z * U (piv i) ∧
    ∀ k, k ≠ piv i → σ (U k) = U k
theorem rotation_weight {z : K} (h0 : z ≠ 0) (h1 : z ≠ 1) : z+z⁻¹-2 ≠ 0 := by
  intro he
  have h : (z-1)^2=0 := by
    field_simp [h0] at he
    linear_combination he
  exact h1 (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h))
theorem rest_fixed (U : Cell → K) (i : Rows) (σ : K ≃+* K)
    (fix : ∀ k, k ≠ piv i → σ (U k) = U k) (r c : Rows) :
    σ (rest U r c) = rest U r c := by
  have f (k : Cell) (h : ∀ j, k ≠ piv j) := fix k (h i)
  have a := f 1 (by decide); have b := f 2 (by decide); have d := f 3 (by decide)
  have e := f 4 (by decide); have g := f 6 (by decide); have h := f 8 (by decide)
  have j := f 9 (by decide); have l := f 11 (by decide)
  fin_cases r <;> fin_cases c <;> simp [rest,a,b,d,e,g,h,j,l]
theorem spike_fixed (r c : Rows) (x : K) (σ : K ≃+* K) (hx : σ x = x) :
    σ (spike r x c) = spike r x c := by
  fin_cases r <;> fin_cases c <;> simp [spike,hx]
theorem spike_weight (i c : Rows) (x z : K) (σ : K ≃+* K)
    (hz : z ≠ 0) (hz' : σ z = z) (rot : σ x = z * x) :
    σ (spike i x c)+σ.symm (spike i x c)-2*spike i x c =
      (z+z⁻¹-2)*spike i x c := by
  have inv : σ.symm x = z⁻¹*x := σ.injective (by simp [hz',rot,hz])
  fin_cases i <;> fin_cases c <;> simp [spike,rot,inv] <;> ring
/-- Four overlapping DRE9 quartets, not a rectangle of independent cells.
Works for every nontrivial phase, including a coincident inverse phase. -/
theorem private_quartet_nonsingular (U : Cell → K) (z : K) (R : PivotRotations U z)
    (sep1 : U 0 * (U 5)⁻¹ ≠ U 5 * (U 0)⁻¹)
    (sep2 : U 7 * (U 10)⁻¹ ≠ U 10 * (U 7)⁻¹) : (quartet U).det ≠ 0 := by
  let P : Matrix Rows Rows K := fun r => spike r (U (piv r))
  have eq : quartet U = rest U + P := by ext r c; exact quartet_decompose U r c
  rw [eq];apply nonsingular_from_filters
  · exact spike_det (fun r => U (piv r)) sep1 sep2
  · intro i
    obtain ⟨σ,hz,rot,fix⟩ := R.rot i
    refine ⟨σ,_,rotation_weight R.nz R.nt,rest_fixed U i σ fix,?_,?_⟩
    · intro r c hr
      exact spike_fixed r c _ σ (fix _ (fun he => hr ((show Function.Injective piv by decide) he)))
    · intro c;exact spike_weight i c _ z σ R.nz hz rot
end C179
