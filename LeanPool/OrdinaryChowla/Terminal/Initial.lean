/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Native
public import LeanPool.OrdinaryChowla.Abelian.Test
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a selected wave to a single bounded polynomial test -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

/-- Integer words produced by bounded niltests on the specified geometry. -/
def nativeFamily (G : Geometry s d) (q : ℝ) : Family :=
  {w | ∃ T : Nil G, T.ComplexityLE q ∧ T.normBound ≤ 1 ∧
    (fun n : ℤ => T.eval (fun _ => n)) = w}

/-- Niltest obtained by conjugating the observable and keeping its orbit. -/
def conjugate (T : Nil G) : Nil G where
  observable x := conj (T.observable x)
  orbit := T.orbit
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le x := by simpa using T.norm_le x
  lipschitz := by
    let _ := G.model.metricSpace
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Complex.dist_conj_conj]
    exact T.lipschitz.dist_le_mul x y

theorem Scene.Large.ne_zero {B : ℝ} (hl : D.Large B u f) (hh : 0 < D.h) :
    f ≠ 0 := by
  intro hf
  have h₀ : 0 < (D.h : ℝ) := by exact_mod_cast hh
  have h := hl.corr
  rw [hf] at h
  exact h₀.not_ge (by simpa [Scene.sizeAt, score] using h)

theorem Test.native (hf : Test (nativeFamily G q) h u f) (hn : f ≠ 0)
    (hp : 0 ≤ p) (hq : q ≤ p) :
    NativeTest G h p u f := by
  classical
  obtain ⟨w, ⟨T, hT, hb, rfl⟩, c, hc, I, hI, he⟩ := hf.shape.resolve_left hn
  let A := fun n : ℕ => (n : ℤ) ∈ I
  obtain ⟨l, r, hl, hr, hi⟩ := Abelian.clip h (fun n => A (u + n)) (by
    intro i j k hij hjk hi hk
    exact hI.out hi hk ⟨by exact_mod_cast Nat.add_le_add_left hij u,
      by exact_mod_cast Nat.add_le_add_left hjk u⟩)
  refine ⟨conjugate T, hT.mono hq, hb, u + l, u + r, 1, by omega, by omega, by omega,
    one_pos, by simpa using Real.one_le_exp_iff.mpr hp,
    fun _ => c, fun _ => rfl, fun _ => hc.le, ?_⟩
  intro n
  by_cases hm : u ≤ n ∧ n < u + h
  · have hn' : n ∈ Ico (u + l) (u + r) ↔ (n : ℤ) ∈ I := by
      have h₁ := hi (n - u)
      rw [show u + (n - u) = n by omega, and_iff_right (by omega : n - u < h)] at h₁
      rw [← show (n - u) ∈ Ico l r ↔ (n : ℤ) ∈ I from h₁]
      simp only [mem_Ico]
      omega
    rw [he]
    by_cases h : (n : ℤ) ∈ I
    · rw [ite_eq_left h, ite_eq_left (hn'.mpr h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (mt hn'.mp h)]
  · have hn' : n ∉ Ico (u + l) (u + r) := by simp only [mem_Ico]; omega
    rw [ite_eq_right hn']
    exact by_contra (fun hn => hm (hf.support n hn))

end Chowla.Terminal
