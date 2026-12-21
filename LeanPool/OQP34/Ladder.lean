/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Coxeter

/-!
# The ladder `γ = 3 - 1/m`

* `OQP34.FinFamilyExists.gfwd`: the step `g = S ∘ T ∘ S ∘ T ∘ (rescale by 1/(4 - y))` takes a
  γ-triple with sum `y < 4` on a nonzero finite-dimensional space to one with sum
  `(9 - 2y)/(4 - y)`.
* `OQP34.finFamilyExists_ladder`: for every `m ≥ 1` there is a γ-triple with `γ = 3 - 1/m` on a
  nonzero finite-dimensional space (Lemma 8 of the written proof, existence only).

The seed is `A₀ = A₁ = 1`, `A₂ = 0` on `ℂ`, with `γ = 2`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap

namespace OQP34

/-- The step `g`: rescale by `1/(4 - y)`, then `T`, `S`, `T`, `S`. -/
theorem FinFamilyExists.gfwd {y : ℝ} (h : FinFamilyExists (fun _ => 1) (fun _ => 2) y)
    (hy : y < 4) : FinFamilyExists (fun _ => 1) (fun _ => 2) ((9 - 2 * y) / (4 - y)) := by
  have hne : 4 - y ≠ 0 := by linarith
  have hc : 0 < (4 - y)⁻¹ := inv_pos.mpr (by linarith)
  set c := (4 - y)⁻¹ with hcdef
  have hc4 : c * (4 - y) = 1 := inv_mul_cancel₀ hne
  have h1 : FinFamilyExists (fun _ => c) (fun _ => 2 * c) (c * y) :=
    (h.rescale hc).congr (fun _ => by ring) (fun _ => by ring) rfl
  have h2 : FinFamilyExists (fun _ => c) (fun _ => 2 * c) (c * (6 - y)) :=
    h1.reflect.congr (fun _ => by ring) (fun _ => rfl) (by rw [Fin.sum_univ_three]; ring)
  have h3 : FinFamilyExists (fun _ => 1) (fun _ => c * (5 - y)) (c * (6 - y)) :=
    (h2.coxeter (fun _ => by linarith)).congr (fun _ => by linear_combination hc4)
      (fun _ => by ring) rfl
  have h4 : FinFamilyExists (fun _ => c) (fun _ => c * (5 - y)) (c * (9 - 2 * y)) :=
    h3.reflect.congr (fun _ => by linear_combination hc4) (fun _ => rfl)
      (by rw [Fin.sum_univ_three]; ring)
  refine (h4.coxeter (fun _ => by linarith)).congr (fun _ => by linear_combination hc4)
    (fun _ => by linear_combination 2 * hc4) ?_
  rw [hcdef, inv_mul_eq_div]

/-! ### The seed -/

/-- Outcome of the seed in each setting: `A₀ = A₁ = 1`, `A₂ = 0`. -/
def seedOutcome : Setting → Outcome := ![1, 1, 0]

/-- The seed PVM on `ℂ`. -/
def seedPVM : Setting → Outcome → ℂ →L[ℂ] ℂ :=
  fun x i => if i = seedOutcome x then 1 else 0

theorem isCompletePVMSystem_seedPVM : IsCompletePVMSystem ℂ seedPVM := by
  refine ⟨fun x i => ?_, fun x i j hij => ?_, fun x => ?_⟩
  · unfold seedPVM
    split_ifs
    · exact IsStarProjection.one _
    · exact IsStarProjection.zero _
  · unfold seedPVM
    split_ifs with h1 h2 <;> simp_all
  · unfold seedPVM
    rw [Finset.sum_ite_eq' Finset.univ (seedOutcome x)]
    simp

theorem finFamilyExists_seed : FinFamilyExists (fun _ => 1) (fun _ => 2) 2 := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, seedPVM,
    isCompletePVMSystem_seedPVM, fun _ => one_pos, fun _ => one_lt_two, ?_⟩
  simp [famOp, seedPVM, seedOutcome, Fin.sum_univ_three]
  norm_num [two_smul]

/-- Lemma 8 (existence): for every `m ≥ 1` there is a γ-triple with `γ = 3 - 1/m` on a nonzero
finite-dimensional space. -/
theorem finFamilyExists_ladder (m : ℕ) (hm : 1 ≤ m) :
    FinFamilyExists (fun _ => 1) (fun _ => 2) (3 - 1 / (m : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => exact finFamilyExists_seed.congr (fun _ => rfl) (fun _ => rfl) (by norm_num)
  | succ m hm ih =>
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℝ) < 1 / m := by positivity
    refine (ih.gfwd (by linarith)).congr (fun _ => rfl) (fun _ => rfl) ?_
    have h0 : (m : ℝ) ≠ 0 := by positivity
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have e1 : 9 - 2 * (3 - 1 / (m : ℝ)) = (3 * m + 2) / m := by field_simp; ring
    have e2 : 4 - (3 - 1 / (m : ℝ)) = (m + 1) / m := by field_simp; ring
    push_cast
    rw [e1, e2, div_div_div_cancel_right₀ h0, eq_sub_iff_add_eq, ← add_div,
      div_eq_iff h1]
    ring

end OQP34
