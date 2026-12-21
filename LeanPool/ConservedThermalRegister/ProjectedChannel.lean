/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.Geometry
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Abel

/-! # Projected Channel -/

@[expose] public section

namespace C200.Physical
open Finset
noncomputable section

variable {X Z H : Type*} [Fintype X] [Fintype Z] [Fintype H]

/-- Push a finite raw law through an observation map, without assuming injectivity. -/
def pushLaw (p : Z → ℝ) (f : Z → X) (y : X) : ℝ := by
  classical
  exact ∑ z, if f z = y then p z else 0

omit [Fintype X] in
/-- Pushforward of independent reports through the same projection is the independent
product of the pushed law, including when the projection has nontrivial fibers. -/
theorem push_iid (K : ℕ) (p : Z → ℝ) (f : Z → X) (y : Fin K → X) :
    pushLaw (likelihood p) (fun z : Fin K → Z => f ∘ z) y =
      likelihood (pushLaw p f) y := by
  classical
  unfold pushLaw likelihood
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro z _
  rw [Fintype.prod_ite_zero]
  simp only [funext_iff, Function.comp_apply]
  split <;> rfl

/-- Integrate a test against the reported law rather than the unobservable full sample. -/
theorem push_expectation (p : Z → ℝ) (f : Z → X) (g : X → ℝ) :
    (∑ x, pushLaw p f x * g x) = ∑ z, p z * g (f z) := by
  classical
  simp only [pushLaw, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro z _
  simp [ite_mul]

/-- A projected charge seen from true lift a produces report a minus the projected noise. -/
def readLaw [AddCommGroup H] (p : H → ℝ) (a y : H) : ℝ := p (a - y)

omit [Fintype H] in
/-- Passing the endpoint through an additive projection intertwines the actual
signed report and its projected location experiment. -/
theorem project_signed_report [AddCommGroup Z] [AddCommGroup H]
    (P : Z →+ H) (p : Z → ℝ) (θ : Z) (y : H) :
    pushLaw p (fun z => P (θ - z)) y = readLaw (pushLaw p P) (P θ) y := by
  classical
  unfold readLaw pushLaw
  apply sum_congr rfl; intro z _
  simp only [map_sub]
  have hs : P θ - P z = y ↔ P z = P θ - y := by constructor <;> intro h <;> abel_nf at h ⊢ <;> grind
  simp only [hs]

/-- The TV distinguishing a pair of charge lifts does not depend on which
predecessor produced the pair: only their difference enters. -/
theorem variation_read [AddCommGroup H] (p : H → ℝ) (a t : H) :
    variation (readLaw p a) (readLaw p (a + t)) = variation p (fun z => p (z + t)) := by
  unfold variation readLaw
  congr 1
  calc
    _ = ∑ y : H, |p ((Equiv.subLeft a) y) - p ((Equiv.subLeft a) y + t)| := by
      apply sum_congr rfl; intro y _
      rw [Equiv.subLeft_apply, show a + t - y = (a - y) + t by abel]
    _ = _ := (Equiv.subLeft a).sum_comp (fun z => |p z - p (z + t)|)

/-- For the actual projected signed-report channel with equally likely lifts a
and a+t, the explicit K-report likelihood test attains the manuscript's β^K/2.
The real law p can in particular be the projected full-support thermal charge. -/
theorem signed_lift_error [AddCommGroup H] (p : H → ℝ) (hp : ∀ z, 0 ≤ p z)
    (pn : ∑ z, p z = 1) (a t : H) (K : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hTV : C ≤ variation p (fun z => p (z + t))) :
    testError K (readLaw p a) (readLaw p (a + t)) ≤ (Real.sqrt (1 - C ^ 2)) ^ K / 2 := by
  have hnorm (x : H) : ∑ z, readLaw p x z = 1 :=
    ((Equiv.subLeft x).sum_comp p).trans pn
  exact projectedTest_le K _ _ (fun z => hp _) (fun z => hp _) (hnorm _) (hnorm _)
    hC ((variation_read p a t).symm ▸ hTV)
end
end C200.Physical
