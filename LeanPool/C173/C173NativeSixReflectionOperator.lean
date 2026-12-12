/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeFiniteCoordinateCurry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Equation (B6): six literal weights match all mixed boundary operators -/
@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The six real-valued weights of the frozen Hilbert reflection (B6). -/
def nativeGraphReflectionWeight : Fin 6 → ℝ := ![21, -70, 105, -84, 35, -6]

/-- Quartic-parameter multiplier for the six artificial reflections. -/
def nativeGraphReflectionScale (j : Fin 6) : ℝ := -(j.val + 1 : ℝ)

/-- The exact reflection weights preserve each quartic jet from zero
through five, over the real scalars of the observed Hilbert space. -/
theorem nativeGraphReflection_moments {r : ℕ} (hr : r ≤ 5) :
    (∑ j : Fin 6, nativeGraphReflectionWeight j * (nativeGraphReflectionScale j) ^ r) = 1 := by
  have h (k : Fin 6) :
      (∑ j : Fin 6, nativeGraphReflectionWeight j * (nativeGraphReflectionScale j) ^ k.val)
        = 1 := by
    fin_cases k <;>
      norm_num [Fin.sum_univ_succ, nativeGraphReflectionWeight, nativeGraphReflectionScale]
  exact h ⟨r, Nat.lt_succ_of_le hr⟩

/-- Diagonal trap/spring/quartic map, scaling only the last coordinate. -/
def nativeGraphQuarticScale (c : ℝ) : NativeGraphParams →L[ℝ] NativeGraphParams :=
  (nativeGraphCoord 0).prod ((nativeGraphCoord 1).prod (c • nativeGraphCoord 2))

/-- The reflection does not change the trap or spring parameters. -/
theorem nativeGraphQuarticScale_apply (c : ℝ) (x : NativeGraphParams) :
    nativeGraphQuarticScale c x = (x.1, x.2.1, c * x.2.2) := by
  rcases x with ⟨a, k, u⟩
  simp [nativeGraphQuarticScale, nativeGraphCoord, smul_eq_mul]

private theorem nativeGraphQuarticScale_basis (c : ℝ) (i : Fin 3) :
    nativeGraphQuarticScale c (nativeGraphBasis i) = (if i = 2 then c else 1) •
      nativeGraphBasis i := by
  fin_cases i <;> simp [nativeGraphQuarticScale_apply, nativeGraphBasis]

/-- An ordered continuous multilinear operator is determined by its
values on the three literal physical basis vectors in every slot. -/
theorem nativeGraphContinuousMultilinear_ext_basis {n : ℕ}
    {A B : NativeGraphParams [×n]→L[ℝ] F}
    (h : ∀ a : Fin n → Fin 3, A (fun j ↦ nativeGraphBasis (a j)) =
      B (fun j ↦ nativeGraphBasis (a j))) : A = B := by
  induction n with
  | zero =>
    apply DFunLike.ext
    intro v
    let a : Fin 0 → Fin 3 := fun j ↦ Fin.elim0 j
    have hv : v = fun j ↦ nativeGraphBasis (a j) := by
      funext j
      exact Fin.elim0 j
    exact hv ▸ h a
  | succ n ih =>
    apply (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) ↦ NativeGraphParams) F).injective
    apply nativeGraphCLM_ext_basis
    intro i
    apply ih
    intro a
    change A (Fin.cons (α := fun _ : Fin (n + 1) ↦ NativeGraphParams)
      (nativeGraphBasis i) (fun j ↦ nativeGraphBasis (a j))) = B _
    have hcons : (fun j ↦ nativeGraphBasis (Fin.cons (α := fun _ : Fin (n + 1) ↦ Fin 3) i a j)) =
        Fin.cons (α := fun _ : Fin (n + 1) ↦ NativeGraphParams)
          (nativeGraphBasis i) (fun j ↦ nativeGraphBasis (a j)) := by
      funext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ]
    rw [← hcons]
    exact h (Fin.cons i a)

/-- All mixed operator jets of order at most five match at a quartic
zero boundary. Each physical basis assignment picks up exactly one
factor of the reflection scale for each quartic entry. -/
theorem nativeGraphReflection_operator {n : ℕ} (hn : n ≤ 5)
    (A : NativeGraphParams [×n]→L[ℝ] F) :
    (∑ j : Fin 6, nativeGraphReflectionWeight j • A.compContinuousLinearMap
      (fun _ ↦ nativeGraphQuarticScale (nativeGraphReflectionScale j))) = A := by
  classical
  apply nativeGraphContinuousMultilinear_ext_basis
  intro a
  let v (i : Fin n) := nativeGraphBasis (a i)
  let J := (univ : Finset (Fin n)).filter (fun i ↦ a i = 2)
  let r := J.card
  have hr : r ≤ 5 := (le_trans (card_filter_le _ _) (by simp : (univ : Finset (Fin n)).card
    ≤ n)).trans hn
  have hProd (c : ℝ) : (∏ i : Fin n, if a i = 2 then c else 1) = c ^ r := by
    rw [← Finset.prod_filter (s := univ) (fun i ↦ a i = 2) (fun _ ↦ c)]
    exact Finset.prod_const c
  change (∑ j : Fin 6, nativeGraphReflectionWeight j • A.compContinuousLinearMap
    (fun _ ↦ nativeGraphQuarticScale (nativeGraphReflectionScale j))) v = A v
  simp only [sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [v, nativeGraphQuarticScale_basis, ContinuousMultilinearMap.map_smul_univ,
    hProd, smul_smul, ← sum_smul, nativeGraphReflection_moments hr, one_smul]

end C173.Call47
