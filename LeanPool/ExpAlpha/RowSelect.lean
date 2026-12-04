/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Push

/-!
# Exponential approximation
-/

@[expose] public section

open Module

namespace ExpAlpha
variable {K : Type*} [Field K] {n M : ℕ}

theorem exists_rows (x : Fin n → K) (hx : x ≠ 0) (q : Fin M → Fin n → K)
    (hq : ∀ u : Fin n → K, (∀ m, ∑ i, u i * q m i = 0) → u = 0) :
    ∀ r, 1 ≤ r → r ≤ n → ∃ F : Fin r → Fin n → K, LinearIndependent K F ∧
      (∀ j : Fin r, (j : ℕ) = r - 1 → F j = x) ∧
      (∀ j : Fin r, (j : ℕ) ≠ r - 1 → ∃ m, F j = q m) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun _ => x, ?_, fun _ _ => rfl, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_one] at hg
      rcases smul_eq_zero.mp hg with h | h
      · rw [Fin.eq_zero i]
        exact h
      · exact absurd h hx
    · intro j hj
      exfalso
      have := j.isLt
      omega
  | succ r hr ih =>
    intro hrn
    obtain ⟨F, hF, hFx, hFq⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, q m ∉ Submodule.span K (Set.range F) := by
      by_contra hall
      push Not at hall
      have hfr : finrank K (Submodule.span K (Set.range F)) = r := by
        rw [finrank_span_eq_card hF, Fintype.card_fin]
      have hne : Submodule.span K (Set.range F) ≠ ⊤ := by
        intro h
        rw [h, finrank_top, Module.finrank_fin_fun] at hfr
        omega
      obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span K (Set.range F) := by
        by_contra h'
        push Not at h'
        exact hne (Submodule.eq_top_iff'.mpr h')
      obtain ⟨f, hfv, hfS⟩ := Submodule.exists_le_ker_of_notMem hv
      have hu := hq (fun i => f (fun j => if i = j then 1 else 0)) (by
        intro m
        have h1 : f (q m) = 0 := LinearMap.mem_ker.mp (hfS (hall m))
        rw [LinearMap.pi_apply_eq_sum_univ] at h1
        refine Eq.trans ?_ h1
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_eq_mul, mul_comm])
      apply hfv
      rw [LinearMap.pi_apply_eq_sum_univ]
      apply Finset.sum_eq_zero
      intro i _
      have h2 : f (fun j => if i = j then 1 else 0) = 0 := congrFun hu i
      rw [h2, smul_zero]
    refine ⟨Fin.cons (q m) F, linearIndependent_finCons.mpr ⟨hF, hm⟩, ?_, ?_⟩
    · intro j
      induction j using Fin.cases with
      | zero =>
        intro h
        exfalso
        have h0 : ((0 : Fin (r + 1)) : ℕ) = 0 := rfl
        omega
      | succ j' =>
        intro h
        rw [Fin.cons_succ]
        apply hFx
        have h1 : ((j'.succ : Fin (r + 1)) : ℕ) = (j' : ℕ) + 1 := Fin.val_succ j'
        omega
    · intro j
      induction j using Fin.cases with
      | zero =>
        intro _
        exact ⟨m, rfl⟩
      | succ j' =>
        intro h
        rw [Fin.cons_succ]
        apply hFq
        have h1 : ((j'.succ : Fin (r + 1)) : ℕ) = (j' : ℕ) + 1 := Fin.val_succ j'
        omega

/-- a nonzero `x` and `n - 1` members of a spanning family forming a nonsingular matrix -/
theorem exists_det_ne_zero (hn : 1 ≤ n) (x : Fin n → K) (hx : x ≠ 0) (q : Fin M → Fin n → K)
    (hq : ∀ u : Fin n → K, (∀ m, ∑ i, u i * q m i = 0) → u = 0) :
    ∃ F : Matrix (Fin n) (Fin n) K, F.det ≠ 0 ∧
      (∀ j : Fin n, (j : ℕ) = n - 1 → F j = x) ∧
      (∀ j : Fin n, (j : ℕ) ≠ n - 1 → ∃ m, F j = q m) := by
  obtain ⟨F, hF, hFx, hFq⟩ := exists_rows x hx q hq n hn le_rfl
  refine ⟨Matrix.of F, ?_, hFx, hFq⟩
  have h1 : IsUnit (Matrix.of F) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of F)).mp hF
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h1).ne_zero

end ExpAlpha
