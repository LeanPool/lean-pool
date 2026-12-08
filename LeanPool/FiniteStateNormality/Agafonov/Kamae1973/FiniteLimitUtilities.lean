/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw

/-!
# Finite empirical-law limit utilities

One-letter empirical laws, their coordinate marginals, and finite-sum continuity.
These are the finite-simplex and finite-observable limit passages used in the
finite-block proof of Kamae (1973), statement (4.9) and Lemmas 4.2–4.3,
pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The empirical mass of a single letter at a finite cutoff, used in the
finite-simplex passage for Kamae (1973), statement (4.9), pp. 142–147. -/
noncomputable def empiricalAtom {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N : ℕ) (a : C) : ℝ :=
  (wordCount x [a] N : ℝ) / (N : ℝ)

private def singletonWordEquiv (C : Type*) : C ≃ (Fin 1 → C) where
  toFun a := fun _ => a
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := by
    funext i
    exact congrArg w (Subsingleton.elim 0 i)

private theorem wordCount_singleton_succ {C : Type*} [DecidableEq C]
    (x : ℕ → C) (a : C) (N : ℕ) :
    wordCount x [a] (N + 1) =
      wordCount x [a] N + if x N = a then 1 else 0 := by
  simp [wordCount, List.range_succ, prefixList, eq_comm]

private theorem sum_wordCount_pair_fst
    {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (a : A) (N : ℕ) :
    (∑ b : B, wordCount (fun n => (x n, y n)) [(a, b)] N) =
      wordCount x [a] N := by
  classical
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_singleton_succ]
      rw [Finset.sum_add_distrib, ih]
      by_cases hx : x N = a
      · subst a
        simp
      · simp [hx]

private theorem sum_wordCount_pair_snd
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (b : B) (N : ℕ) :
    (∑ a : A, wordCount (fun n => (x n, y n)) [(a, b)] N) =
      wordCount y [b] N := by
  classical
  induction N with
  | zero => simp [wordCount]
  | succ N ih =>
      simp_rw [wordCount_singleton_succ]
      rw [Finset.sum_add_distrib, ih]
      by_cases hy : y N = b
      · subst b
        simp
      · simp [hy]

/-- A one-letter empirical atom is the corresponding one-block empirical law,
as used in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem empiricalAtom_eq_empiricalLaw {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N : ℕ) (a : C) :
    empiricalAtom x N a = empiricalLaw x N 1 (fun _ => a) := by
  simp [empiricalAtom, empiricalLaw]

/-- Every one-letter empirical atom is nonnegative, as required in the
finite-simplex passage for Kamae (1973), statement (4.9), pp. 142–147. -/
theorem empiricalAtom_nonneg {C : Type*} [DecidableEq C]
    (x : ℕ → C) (N : ℕ) (a : C) :
    0 ≤ empiricalAtom x N a := by
  rw [empiricalAtom_eq_empiricalLaw]
  exact empiricalLaw_nonneg x N 1 (fun _ => a)

/-- At a positive cutoff, the one-letter empirical atoms form a probability law,
the normalization used for Kamae (1973), statement (4.9), pp. 142–147. -/
theorem empiricalAtom_sum_eq_one {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) {N : ℕ} (hN : 0 < N) :
    ∑ a : C, empiricalAtom x N a = 1 := by
  classical
  calc
    (∑ a : C, empiricalAtom x N a) =
        ∑ a : C, empiricalLaw x N 1 (singletonWordEquiv C a) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [empiricalAtom_eq_empiricalLaw]
          rfl
    _ = ∑ w : Fin 1 → C, empiricalLaw x N 1 w := by
          exact Fintype.sum_equiv (singletonWordEquiv C) _ _ (fun _ => rfl)
    _ = 1 := empiricalLaw_sum_eq_one x hN 1

/-- The first marginal of the empirical pair-atom law is the empirical atom law
of the first coordinate, as used for Kamae (1973), statement (4.9), pp. 142–147. -/
theorem finiteFstMarginal_empiricalAtom_pair
    {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (N : ℕ) :
    finiteFstMarginal (empiricalAtom (fun n => (x n, y n)) N) =
      empiricalAtom x N := by
  classical
  funext a
  unfold finiteFstMarginal empiricalAtom
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_wordCount_pair_fst]

/-- The second marginal of the empirical pair-atom law is the empirical atom law
of the second coordinate, as used for Kamae (1973), statement (4.9), pp. 142–147. -/
theorem finiteSndMarginal_empiricalAtom_pair
    {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (N : ℕ) :
    finiteSndMarginal (empiricalAtom (fun n => (x n, y n)) N) =
      empiricalAtom y N := by
  classical
  funext b
  unfold finiteSndMarginal empiricalAtom
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_wordCount_pair_snd]

/-- Coordinatewise convergence of finite laws implies convergence of Shannon
entropy, the finite-simplex continuity step for Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem finiteLawEntropy_tendsto
    {ι X : Type*} [Fintype X] {l : Filter ι}
    {p : ι → X → ℝ} {q : X → ℝ}
    (h : ∀ x : X, Filter.Tendsto (fun i => p i x) l (𝓝 (q x))) :
    Filter.Tendsto (fun i => finiteLawEntropy (p i)) l
      (𝓝 (finiteLawEntropy q)) := by
  classical
  unfold finiteLawEntropy
  exact tendsto_finsetSum (Finset.univ : Finset X) fun x _ =>
    (Real.continuous_negMulLog.tendsto (q x)).comp (h x)

/-- Coordinatewise convergence of finite laws passes through every fixed finite
observable, the finite-observable passage for Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem finiteWeightedSum_tendsto
    {ι X : Type*} [Fintype X] {l : Filter ι}
    {p : ι → X → ℝ} {q : X → ℝ} (F : X → ℝ)
    (h : ∀ x : X, Filter.Tendsto (fun i => p i x) l (𝓝 (q x))) :
    Filter.Tendsto (fun i => ∑ x : X, p i x * F x) l
      (𝓝 (∑ x : X, q x * F x)) := by
  classical
  exact tendsto_finsetSum (Finset.univ : Finset X) fun x _ =>
    Filter.Tendsto.mul_const (F x) (h x)

end

end Agafonov.Kamae1973
