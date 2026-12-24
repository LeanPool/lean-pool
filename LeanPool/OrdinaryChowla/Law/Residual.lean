/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Fit
public import LeanPool.OrdinaryChowla.Law.Actions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the exterior residual -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable {u : Cut} {a b : ℕ} {f g : Obs} {δ ε t : ℝ}

theorem Fit.resid_le (hf : Fit u b f δ) (hg : Exterior {0} g) (t : ℝ) :
    2 * t * resid u b f g ≤ t ^ 2 * I u b (fun X n => (g X n) ^ 2) + δ := by
  have h := hf.near _ (hf.ext.add (hg.map fun x => t * x))
  rw [loss_variation u b hf.ext.bdd hg.bdd] at h
  linarith

theorem Fit.abs_resid_le (hf : Fit u b f δ) (hg : Exterior {0} g)
    {C : ℝ} (hC : ∀ X n, |g X n| ≤ C) (ht : 0 < t) :
    |resid u b f g| ≤ (t ^ 2 * (b * C ^ 2) + δ) / (2 * t) := by
  have h := I_mono u b hg.bdd.sq (bdd_const (C ^ 2)) (fun X n => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC X n) _)
  rw [I_const] at h
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [le_div_iff₀ (by positivity : 0 < 2 * t), mul_comm, ← abs_of_pos (by positivity : 0 < 2 * t),
    ← abs_mul, abs_le]
  have hn := hf.resid_le hg (-t)
  rw [neg_sq] at hn
  constructor <;> linarith only [hn, hm, hf.resid_le hg t]

/-- The prediction at site a may be tested against any observation omitting a. -/
theorem Fit.test (hf : Fit u b f δ) (a : ℕ) (hg : Exterior {↑a} g)
    {C : ℝ} (hC : ∀ X n, |g X n| ≤ C) (ht : 0 < t) :
    |I u b (fun X n => (L (n + a) - f X (n + a)) * g X n)| ≤
    (t ^ 2 * (b * C ^ 2) + δ) / (2 * t) := by
  let w : Obs := fun X n => if a ≤ n then g X (n - a) else 0
  have hw : Exterior {0} w := by simpa [w] using hg.shiftSub a
  have hwC : ∀ X n, |w X n| ≤ C := by
    intro X n
    dsimp [w]
    split
    · exact hC _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hC X n)
  have h := hf.abs_resid_le hw hwC ht
  unfold resid at h
  rw [← I_shift _ _ ((bdd_L.sub hf.ext.bdd).mul hw.bdd) a] at h
  simpa [w] using h

theorem Fit.unit_test (hf : Fit u b f (t ^ 2)) (a : ℕ) (hg : Exterior {↑a} g)
    (hC : UnitBound g) (ht : 0 < t) :
    |I u b (fun X n => (L (n + a) - f X (n + a)) * g X n)| ≤
    t * (b + 1) / 2 := by
  apply (hf.test a hg (C := 1) hC ht).trans
  exact le_of_eq (by field_simp)

end Chowla.Law
