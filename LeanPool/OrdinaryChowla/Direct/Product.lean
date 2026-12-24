/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Joint

/-! # Products and constants as native words on the product nilmanifold -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal

namespace Chowla.Direct.NativeWord

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The unit observable bound is retained, even when the number of
factors grows with the budget. -/
theorem prod {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ} (hι : (Fintype.card ι : ℝ) ≤ p)
    (u : ι → ℤ → ℂ) (hu : ∀ i, NativeWord s p (u i)) :
    NativeWord s (productNiltestBudget p) (fun x => ∏ i, u i x) := by
  classical
  have hp := (Nat.cast_nonneg _).trans hι
  unfold NativeWord at hu
  choose d D T hT using hu
  let a : ∀ i, (D i).Observable p := fun i => ⟨T i, (hT i).1, (hT i).2.1⟩
  let S := Joint.test D hp hι a
  refine ⟨_, Joint.space D, S.val, S.property.1, S.property.2, ?_⟩
  funext x
  refine (Joint.test_eval D hp hι a (fun _ => x)).trans ?_
  exact Finset.prod_congr rfl (fun i _ => congrFun (hT i).2.2 x)

theorem exists_prod :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s : ℕ} {p : ℝ},
      (Fintype.card ι : ℝ) ≤ p → ∀ u : ι → ℤ → ℂ, (∀ i, NativeWord s p (u i)) →
        NativeWord s ((p + C) ^ C) (fun x => ∏ i, u i x) := by
  obtain ⟨C, hC, hbound⟩ := exists_productNiltestBudget_bound
  refine ⟨C, hC, ?_⟩
  intro ι _ s p hι u hu
  exact (prod hι u hu).mono (hbound p ((Nat.cast_nonneg _).trans hι))

theorem exists_mul :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s : ℕ} {p : ℝ}, 2 ≤ p → ∀ u v : ℤ → ℂ,
      NativeWord s p u → NativeWord s p v →
        NativeWord s ((p + C) ^ C) (fun x => u x * v x) := by
  obtain ⟨C, hC, hprod⟩ := exists_prod
  refine ⟨C, hC, ?_⟩
  intro s p hp u v hu hv
  have h : ∀ i : Fin 2, NativeWord s p (![u, v] i) := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
  simpa [Fin.prod_univ_two] using hprod (by simpa using hp) ![u, v] h

/-- The empty product of model spaces realizes constant tests, so the
zero word in the source requires no nonemptiness hypothesis. -/
theorem const (s : ℕ) {p : ℝ} (hp : 4 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    NativeWord s p (fun _ => z) := by
  let d := fun _ : Empty => 0
  let D : ∀ i, Geometry s (d i) := fun i => nomatch i
  let G := Joint.space D
  have hgeom : G.model.GeometryComplexityLE p :=
    (Joint.bound D (p := 0) le_rfl (by simp) (fun i => nomatch i)).mono G.model
      (by norm_num; exact hp)
  let T := RationalFilteredNilmanifold.Niltest.const G.model (fun _ : Unit => 1) z
  have hb : T.normBound ≤ 1 := by
    change ‖z‖₊ ≤ 1
    exact_mod_cast hz
  refine ⟨_, G, T, ⟨hgeom, ?_⟩, hb, rfl⟩
  change Real.log (2 + ‖z‖ + 0) ≤ p
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + ‖z‖ + 0)]

end Chowla.Direct.NativeWord
