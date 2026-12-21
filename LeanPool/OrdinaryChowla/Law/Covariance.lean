/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Fit
public import LeanPool.OrdinaryChowla.Law.Actions
import Mathlib.Tactic.Linarith

/-! # Covariance of near-optimal exterior predictions

A competitor on a prefix or a divisibility slice can be used on the whole
interval by leaving the original predictor unchanged elsewhere. The change
in squared loss is therefore exactly the change on the smaller grid.
-/

@[expose] public section
noncomputable section
namespace Chowla.Law

variable {u : Cut} {a d b B : ℕ} {f g : Obs} {δ : ℝ}

private theorem loss_sub_eq (u : Cut) (b : ℕ) (hf : Bdd f) (hg : Bdd g) :
    loss u b f - loss u b g =
      I u b (fun X n => (L n - f X n) ^ 2 - (L n - g X n) ^ 2) :=
  (I_sub u b (bdd_L.sub hf).sq (bdd_L.sub hg).sq).symm

/-- A shorter prefix inherits the same absolute loss tolerance. -/
theorem Fit.restrict (hf : Fit u b f δ) (hab : a ≤ b) : Fit u a f δ := by
  refine ⟨hf.ext, hf.bound, ?_⟩
  intro g hg
  let k : Obs := fun X n => f X n + if n ≤ a * X then g X n - f X n else 0
  have hk : Exterior {0} k := hf.ext.add ((hg.sub hf.ext).restrict a)
  have e : loss u b f - loss u b k = loss u a f - loss u a g := by
    rw [loss_sub_eq u b hf.bound.bdd hk.bdd, loss_sub_eq u a hf.bound.bdd hg.bdd,
      ← I_restrict u hab]
    apply I_congr
    intro X n _ _
    by_cases hn : n ≤ a * X <;> simp [k, hn]
  linarith only [e, hf.near k hk]

private theorem sq_move_L (hd : 0 < d) (x y : ℝ) :
    (L d * x - y) ^ 2 = (x - L d * y) ^ 2 := by
  have h : L d * (L d * x - y) = x - L d * y := by
    rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]
  rw [← h, mul_pow, L_sq hd, one_mul]

/-- Pullback from multiples of d, corrected by the Liouville sign, is a fit. -/
theorem Fit.dilate (hf : Fit u (d * b) f δ) (hd : 0 < d) :
    Fit u b (fun X n => L d * f X (d * n)) δ := by
  let F : Obs := fun X n => L d * f X (d * n)
  have hF : Exterior {0} F := (Exterior.const (L d)).mul (hf.ext.dilate hd)
  refine ⟨hF, ?_, ?_⟩
  · intro X n
    rw [abs_mul, abs_L_eq hd, one_mul]
    exact hf.bound X _
  intro g hg
  let k : Obs := fun X n => f X n +
    ((if d ∣ n then L d * g X (n / d) else 0) - (if d ∣ n then f X n else 0))
  have hk : Exterior {0} k :=
    hf.ext.add ((((Exterior.const (L d)).mul hg).divide hd).sub (hf.ext.restrictDvd hd))
  let D : Obs := fun X n => (L n - f X n) ^ 2 - (L n - k X n) ^ 2
  have e : loss u (d * b) f - loss u (d * b) k = loss u b F - loss u b g := by
    rw [loss_sub_eq u (d * b) hf.bound.bdd hk.bdd, loss_sub_eq u b hF.bdd hg.bdd]
    calc
      I u (d * b) D = I u (d * b) (fun X n => if d ∣ n then D X n else 0) := by
        apply I_congr
        intro X n _ _
        by_cases hn : d ∣ n <;> simp [hn, D, k]
      _ = I u b (fun X n => D X (d * n)) := I_dilate u b D hd
      _ = _ := by
        apply I_congr
        intro X n _ _
        have hk' : k X (d * n) = L d * g X n := by
          simp [k, Nat.mul_div_cancel_left _ hd]
        dsimp only [D, F]
        rw [hk', L_mul, sq_move_L hd, ← mul_sub, mul_pow, L_sq hd, one_mul]
  change loss u b F ≤ loss u b g + δ
  linarith only [e, hf.near k hk]

/-- The discrepancy between a dilated fit and its signed value has squared
integral at most four times the loss tolerance throughout the common prefix. -/
theorem Fit.covariance (hf : Fit u B f δ) (hd : 0 < d) (hdb : d * b ≤ B) :
    sqerr u b (fun X n => f X (d * n)) (fun X n => L d * f X n) ≤ 4 * δ := by
  have hb : b ≤ B := (Nat.le_mul_of_pos_left b hd).trans hdb
  calc
    _ = sqerr u b (fun X n => L d * f X (d * n)) f :=
      I_congr u b fun X n _ _ => (sq_move_L hd (f X (d * n)) (f X n)).symm
    _ ≤ 2 * (δ + δ) := ((hf.restrict hdb).dilate hd).sqerr_le (hf.restrict hb)
    _ = 4 * δ := by linarith

end Chowla.Law
