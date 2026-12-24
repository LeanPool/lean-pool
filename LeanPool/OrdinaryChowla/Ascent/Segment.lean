/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bins.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Labels and growth factors for a consecutive set of stages -/

@[expose] public section
noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Bins.Supply

variable {Q : ℕ} (s : Supply Q)

/-- The jth through (j+l−1)th stages. A segment starting at zero
is definitionally the block of length l. -/
abbrev segment (j l : ℕ) (i : Fin l × Fin (k Q)) : Slot :=
  s.stage (i.1.val + j) i.2

/-- The integral length multiplier at one stage. -/
def D (j : ℕ) (x : Label (s.stage j)) : ℕ :=
  ⌊Fixed.X (chosen (s.stage j) x)⌋₊

/-- The composite length multiplier for an entire segment. -/
def factor (j l : ℕ) (x : Label (s.segment j l)) : ℕ :=
  ∏ i : Fin l, s.D (i.val + j) (fun t => x (i, t))

theorem factor_pos (j l : ℕ) (x : Label (s.segment j l)) :
    0 < s.factor j l x :=
  prod_pos fun i _ => s.stage_D_pos (i.val + j) _

theorem factor_zero (j : ℕ) (x : Label (s.segment j 0)) :
    s.factor j 0 x = 1 := by simp [factor]

/-- Split off the fresh tuple of bin labels. -/
def split (j l : ℕ) : Label (s.segment j (l + 1)) ≃
    Label (s.segment j l) × Label (s.stage (l + j)) where
  toFun x := (fun i => x (i.1.castSucc, i.2), fun t => x (Fin.last l, t))
  invFun y := fun i => Fin.lastCases (motive := fun r => (s.segment j (l + 1) (r, i.2)).Label)
    (y.2 i.2) (fun r => y.1 (r, i.2)) i.1
  left_inv x := by
    ext ⟨i, t⟩
    induction i using Fin.lastCases <;> simp
  right_inv y := by
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · funext i
      simp

theorem factor_succ (j l : ℕ) (x : Label (s.segment j (l + 1))) :
    s.factor j (l + 1) x = s.D (l + j) ((s.split j l x).2) *
      s.factor j l ((s.split j l x).1) := by
  unfold factor
  rw [Fin.prod_univ_castSucc, mul_comm]
  rfl

theorem prior_succ (j l : ℕ) (x : Label (s.segment j (l + 1))) :
    prior (s.segment j (l + 1)) x =
      prior (s.segment j l) (s.split j l x).1 *
      prior (s.stage (l + j)) (s.split j l x).2 := by
  unfold prior
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  rfl

theorem weight_succ (j l : ℕ) (x : Label (s.segment j (l + 1))) (z : ℕ) :
    Fixed.L (chosen (s.segment j (l + 1)) x) z =
      Fixed.L (chosen (s.segment j l) (s.split j l x).1) z *
      Fixed.L (chosen (s.stage (l + j)) (s.split j l x).2) z := by
  unfold Fixed.L
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  rfl

theorem sum_succ (j l : ℕ) (F : Label (s.segment j l) → Label (s.stage (l + j)) → ℝ) :
    (∑ x, prior (s.segment j (l + 1)) x * F (s.split j l x).1 (s.split j l x).2) =
      ∑ y, prior (s.segment j l) y * ∑ t, prior (s.stage (l + j)) t * F y t := by
  simp only [s.prior_succ, mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type' (fun y t =>
    (prior (s.segment j l) y * prior (s.stage (l + j)) t) * F y t)]
  exact Fintype.sum_equiv (s.split j l) _ _ fun _ => rfl

end Chowla.Bins.Supply
