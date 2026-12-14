/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! Ordered visits on doubling columns, including the true terminal visit (pl:2536–2547). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Select ordered visits to all doubling columns up to the last before the terminal step. -/
theorem profileRoot_exists_column_sequence {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {i : ℕ} (hi : i ≤ π.length) (hpos : 0 < (π.getVert i).1)
    (hwidth : 2 * (π.getVert i).1 ≤ y.1) :
    ∃ J : ℕ, ∃ k : ℕ → ℕ,
      k 0 = i ∧ k (J + 1) = π.length ∧
      (∀ j ≤ J, (π.getVert (k j)).1 = 2 ^ j * (π.getVert i).1) ∧
      (∀ j ≤ J, k j ≤ k (j + 1) ∧ k (j + 1) ≤ π.length ∧
        2 * (π.getVert (k j)).1 ≤ (π.getVert (k (j + 1))).1 ∧
        (π.getVert (k (j + 1))).1 ≤ 4 * (π.getVert (k j)).1) := by
  classical
  let l := (π.getVert i).1
  let d (j : ℕ) : ℤ := 2 ^ j * l
  have hdpos (j : ℕ) : 0 < d j := mul_pos (by positivity) hpos
  have hdstep (j : ℕ) : d (j + 1) = 2 * d j := by simp [d, pow_succ']; ring
  have hdmono : Monotone d := monotone_nat_of_le_succ (fun j => by
    rw [hdstep]
    linarith only [hdpos j])
  have hex : ∃ J, y.1 ≤ 4 * d J := by
    obtain ⟨n, hn⟩ := exists_nat_ge y.1
    have hh : (n : ℤ) ≤ 2 ^ n := by exact_mod_cast (show n ≤ 2 ^ n from Nat.le_of_lt
      (Nat.lt_two_pow_self))
    refine ⟨n, hn.trans (hh.trans ?_)⟩
    change 0 < l at hpos
    have h := le_mul_of_one_le_right (show (0 : ℤ) ≤ 2 ^ n by positivity)
      (show 1 ≤ l by omega)
    dsimp [d]
    linarith only [h, hdpos n]
  let J := Nat.find hex
  have hJ : y.1 ≤ 4 * d J := Nat.find_spec hex
  have hwidthJ : 2 * d J ≤ y.1 := by
    cases h : J with
    | zero => simpa [h, d, l] using hwidth
    | succ j =>
      have hlt : j < Nat.find hex := by change j < J; omega
      have hh := Nat.find_min hex hlt
      rw [hdstep]
      omega
  have hdN (j : ℕ) (hj : j ≤ J) : d j ≤ y.1 := by
    have hmono := hdmono hj
    linarith only [hmono, hwidthJ, hdpos J]
  let k₀ : ℕ → ℕ := fun j => Nat.rec i
    (fun j a => a + firstHitIndex (π.drop a) (d (j + 1))) j
  have hk (j : ℕ) (hj : j ≤ J) : k₀ j ≤ π.length ∧ (π.getVert (k₀ j)).1 = d j := by
    induction j with
    | zero => exact ⟨hi, by simp [k₀, d, l]⟩
    | succ j ih =>
      have hprev := ih (by omega)
      have hstep : (π.getVert (k₀ j)).1 ≤ d (j + 1) :=
        hprev.2.trans_le (hdmono (Nat.le_succ j))
      obtain ⟨hl, hh, _⟩ :=
        firstHitIndex_spec (π.drop (k₀ j)) (d (j + 1)) hstep (hdN _ hj)
      rw [Walk.drop_length] at hl
      rw [Walk.drop_getVert] at hh
      refine ⟨?_, hh⟩
      change k₀ j + firstHitIndex (π.drop (k₀ j)) (d (j + 1)) ≤ π.length
      omega
  let k (j : ℕ) := if j ≤ J then k₀ j else π.length
  have hcol (j : ℕ) (hj : j ≤ J) : (π.getVert (k j)).1 = d j := by
    simpa only [k, ite_eq_left hj] using (hk j hj).2
  have hlast : k (J + 1) = π.length := ite_eq_right (by omega)
  refine ⟨J, k, ite_eq_left (Nat.zero_le _), hlast, hcol, ?_⟩
  intro j hj
  rw [hcol j hj]
  by_cases hj' : j + 1 ≤ J
  · rw [hcol (j + 1) hj', hdstep]
    refine ⟨?_, by simpa only [k, ite_eq_left hj'] using (hk (j + 1) hj').1, le_rfl, ?_⟩
    · simp only [k, ite_eq_left hj, ite_eq_left hj']
      exact Nat.le_add_right _ _
    · linarith only [hdpos j]
  · have he : j = J := by omega
    subst j
    rw [hlast, Walk.getVert_length]
    exact ⟨by simpa only [k, ite_eq_left (Nat.le_refl J)] using (hk J le_rfl).1,
      le_rfl, hwidthJ, hJ⟩

/-- Once a terminal visit is good, an initially bad sequence has adjacent bad and good visits. -/
theorem profileRoot_exists_last_bad (P : ℕ → Prop) {J : ℕ} (h0 : P 0) (hJ : ¬ P (J + 1)) :
    ∃ j ≤ J, P j ∧ ¬ P (j + 1) := by
  classical
  let j := Nat.findGreatest P J
  have hj : j ≤ J := Nat.findGreatest_le J
  refine ⟨j, hj, Nat.findGreatest_spec (Nat.zero_le J) h0, ?_⟩
  intro h
  by_cases he : j + 1 ≤ J
  · have hh : j + 1 ≤ j := Nat.le_findGreatest he h
    omega
  · have hjJ : j = J := by omega
    exact hJ (hjJ ▸ h)

end FPPCurvature
