/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.GainCheck

/-! # A sufficient integer test on a rectangle of row parameters -/

public section

namespace Lieb.Scalar
open Real Lieb.Frame Lieb.Phase

structure Data where
  M : Frac
  r : Frac
  s : Frac
  t : Frac
  β : Frac
  δ : Frac

namespace Data
variable {c : Data} {x q m : ℝ}

@[expose] def Valid (c : Data) : Prop :=
  0 < c.M.val ∧ 0 < c.t.val ∧ c.r.val ≤ c.s.val

@[expose] def Pass (c : Data) (x q m : ℝ) : Prop :=
  ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
    4*x*q/c.M.val + c.t.val*q * (1-averageResolvent (c.t.val*m)) +
      c.β.val * ratio q ^ 2 * (q*(m-q)) ≤
    log (retention q) + gain p (1 + 4*x + c.t.val*m) + c.δ.val

@[expose] def budget (c : Data) (lo hi v f : Frac) :=
  let R := 2 / (1+lo*lo)
  4*f/c.M + c.t*hi*(1-logRatio (c.t*v)) + c.β*(R*R)*(hi*(v-lo))

/-- Trial numerators over 256. Any choice is safe. Zero requests the
unthinned estimate using Euler's constant. -/
@[expose] def numerators :=
  ([1920, 1920, 1280, 832, 576, 416, 320, 256, 208, 176, 144, 128, 112, 96, 80, 72, 64,
    56, 48, 44, 40, 36,
      32,28,26,22,20,18,18,16,14,13,12,11,10,9,9,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8] : List ℕ)

@[expose] def trial (lo D : Frac) : ℕ :=
  if lo.num = 0 then 0 else
    let i := (16*D.num*lo.den) / (D.den*lo.num)
    numerators[i-16]?.getD 0

@[expose] def pickAt {α : Type} (f : ℕ → α) : ℕ → List ℕ → α
| _, [] => f 0
| 0, x :: _ => f x
| i+1, _ :: xs => pickAt f i xs

theorem pickAt_eq (f : ℕ → Frac) (i : ℕ) (xs : List ℕ) :
    pickAt f i xs = f (xs[i]?.getD 0) := by
  induction xs generalizing i with
  | nil => simp [pickAt]
  | cons x xs ih => cases i <;> simp [pickAt, ih]

/-- Dispatch the chosen numerator to the continuation so the kernel can
reuse a closed continued fraction for each distinct numerator. -/
@[expose] def pick (lo D : Frac) (f : ℕ → Frac) : Frac :=
  if lo.num = 0 then f 0 else
    let i := (16*D.num*lo.den) / (D.den*lo.num)
    pickAt f (i-16) numerators

theorem pick_eq (lo D : Frac) (f : ℕ → Frac) :
    pick lo D f = f (trial lo D) := by
  unfold pick trial
  split
  · rfl
  · exact pickAt_eq _ _ _

@[expose] def test (c : Data) (lo hi v f D : Frac) : Bool :=
  let B := c.budget lo hi v f
  decide (0 < D.num) && B.valid && B.up.le (pick lo D (gainCheck lo hi D) * c.δ.down)

theorem budget_le (hc : c.Valid) (lo hi v f : Frac) (hq : 0 < q)
    (hl : lo.val ≤ q) (hh : q ≤ hi.val) (hm : q ≤ m) (hv : m ≤ v.val) (hf : x * q ≤ f.val) :
    4*x*q/c.M.val + c.t.val*q * (1-averageResolvent (c.t.val*m)) +
      c.β.val * ratio q ^ 2 * (q*(m-q)) ≤ (c.budget lo hi v f).val := by
  have h := logRatio_lower (c.t*v)
  have ht : 0 < (c.t*v).val := by
    rw [Frac.val_mul]; exact mul_pos hc.2.1 (hq.trans_le (hm.trans hv))
  have hL : (logRatio (c.t*v)).val ≤ (1:Frac).val := by
    rw [Frac.one]
    apply le_of_mul_le_mul_left _ ht
    rw [mul_one]
    exact h.trans (by linarith [log_le_sub_one_of_pos (show 0 < 1 + (c.t*v).val by positivity)])
  have he : exp (c.t.val*v.val*(logRatio (c.t*v)).val) ≤ 1+c.t.val*v.val := by
    rw [← Frac.val_mul]
    exact (le_log_iff_exp_le (by positivity)).mp h
  have hr : 0 < (1+lo*lo).val := by simp; nlinarith [sq_nonneg lo.val]
  have hlv := hl.trans (hm.trans hv)
  have hb := upper_cost hc.1 c.β.nonneg hq lo.nonneg hl hh hc.2.1 hm hv hf he
    (hL.trans_eq Frac.one)
  simpa only [budget, Frac.val_add, Frac.val_mul, Frac.val_div _ hc.1, Frac.val_div _ hr,
    Frac.val_sub hL, Frac.val_sub hlv, Frac.four, Frac.two, Frac.one, ratio, sq] using hb

theorem test_sound (hc : c.Valid) (lo hi v f D : Frac) (hx : 0 ≤ x) (hq : 0 < q)
    (hl : lo.val ≤ q) (hh : q ≤ hi.val) (hm : q ≤ m) (hv : m ≤ v.val) (hf : x * q ≤ f.val)
    (hD : D.val ≤ q * (1 + 4 * x + c.t.val * m))
    (ht : c.test lo hi v f D = true) : c.Pass x q m := by
  simp only [test, pick_eq, Bool.and_eq_true, decide_eq_true_eq, Frac.pos_iff, Frac.le_iff,
    Frac.val_mul] at ht
  have hy : 0 < 1+4*x+c.t.val*m := by
    have := hc.2.1
    have := hq.trans_le hm
    positivity
  obtain ⟨p,hp,hu,hg⟩ := gainCheck_le hq hy lo hi D hl hh ht.1.1 hD (trial lo D)
  refine ⟨p,hp,hu, (budget_le hc lo hi v f hq hl hh hm hv hf).trans ?_⟩
  rw [← exp_le_exp, exp_add _ c.δ.val]
  exact ((Frac.exp_up ht.1.2).trans ht.2).trans
    (mul_le_mul hg (Frac.down_exp _) (Frac.nonneg _) (exp_pos _).le)

end Data
end Lieb.Scalar
