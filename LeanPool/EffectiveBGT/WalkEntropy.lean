/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A dual bound for the entropy gained by multiplication. -/

@[expose] public noncomputable section
namespace BGT.Walks.Law
open Finset
open scoped Pointwise

variable {G : Type} [DecidableEq G] (P : Law G)

/-- The Shannon entropy defined by the expected negative logarithm of the point probabilities. -/
def entropy : ℝ := P.avg (fun x => - Real.log (P.prob x))

theorem entropy_nonneg : 0 ≤ P.entropy :=
  P.ge fun x _ => neg_nonneg.mpr (Real.log_nonpos (P.prob_nonneg x) (P.prob_le x))

theorem entropy_le {a : ℝ} (h : P.dom.card ≤ Real.exp a) : P.entropy ≤ a := by
  let f := fun x => -Real.log (P.prob x) - a
  have b : P.avg f + 1 ≤ P.avg (fun x => Real.exp (f x)) := by
    rw [← P.const 1, ← P.add]
    exact P.mono fun _ _ => Real.add_one_le_exp _
  have small : P.avg (fun x => Real.exp (f x)) ≤ 1 := by
    rw [P.expand]
    calc
      _ = ∑ _x ∈ P.dom, (Real.exp a)⁻¹ := by
        apply sum_congr rfl
        intro x hx
        have px := P.prob_pos hx
        rw [show f x = - Real.log (P.prob x) - a from rfl, Real.exp_sub, Real.exp_neg,
          Real.exp_log px, ← mul_div_assoc, mul_inv_cancel₀ px.ne', one_div]
      _ ≤ 1 := by
        rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).mpr h
  have eq : P.avg f = P.entropy - a := by unfold f entropy; rw [P.sub, P.const]
  linarith

variable [Group G]

private theorem tilt_row {x : G} (hx : x ∈ P.dom) (F : G → G → ℝ) :
    let Q := P.times P
    P.avg (fun y => Real.exp (F x (x * y)) * Q.prob (x * y) / P.prob y) ≤
    Q.avg (fun z => Real.exp (F x z)) := by
  let Q := P.times P
  dsimp only
  rw [P.expand, Q.expand]
  calc
    _ = ∑ z ∈ P.dom.image (x * ·), Q.prob z * Real.exp (F x z) := by
      rw [sum_image (fun _ _ _ _ h => mul_left_cancel h)]
      apply sum_congr rfl
      intro y hy
      have py := P.prob_pos hy
      change P.prob y * (Real.exp _ * Q.prob _ / P.prob y) = _
      field_simp
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact mul_mem_mul hx hy
      · exact fun z _ _ => mul_nonneg (Q.prob_nonneg z) (Real.exp_pos _).le

/-- Dual information inequality. With X,Y independent of the same law P,
the cost of choosing a test of X after observing XY is H(XY) - H(Y). -/
theorem information (F : G → G → ℝ) (c : ℝ)
    (test : ∀ z ∈ (P.times P).dom, P.avg (fun x => Real.exp (F x z)) ≤ Real.exp c) :
    P.avg (fun x => P.avg (fun y => F x (x * y))) ≤
      c + (P.times P).entropy - P.entropy := by
  let Q := P.times P
  let W := fun x y => Real.exp (F x (x * y) - c) * Q.prob (x * y) / P.prob y
  have mass : P.avg (fun x => P.avg (W x)) ≤ 1 := by
    refine (P.mono (g := fun x => Q.avg (fun z => Real.exp (F x z - c)))
      fun x hx => P.tilt_row hx (fun a z => F a z - c)).trans ?_
    rw [P.swap Q (fun x z => Real.exp (F x z - c))]
    apply Q.le
    intro z hz
    simp only [Real.exp_sub, div_eq_mul_inv, P.rmul]
    rw [← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (test z hz)
  let neg := fun (p : Law G) (x : G) => - Real.log (p.prob x)
  have bd : P.avg (fun x => P.avg (fun y =>
      F x (x * y) - c + neg P y - neg Q (x * y) + 1)) ≤ 1 := by
    apply le_trans _ mass
    apply P.mono
    intro x hx
    apply P.mono
    intro y hy
    have py := P.prob_pos hy
    have pz : 0 < Q.prob (x * y) := Q.prob_pos (mul_mem_mul hx hy)
    refine (Real.add_one_le_exp _).trans_eq ?_
    unfold neg W
    rw [show F x (x * y) - c + -Real.log (P.prob y) - -Real.log (Q.prob (x * y)) =
      (F x (x * y) - c) + Real.log (Q.prob (x * y)) - Real.log (P.prob y) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log py, Real.exp_log pz]
  simp only [P.add, P.sub, P.const] at bd
  change _ ≤ c + Q.avg (neg Q) - P.avg (neg P)
  change _ ≤ c + (P.avg fun x => P.avg fun y => neg Q (x * y)) - P.avg (neg P)
  linarith only [bd]

theorem entropy_scale {j k : ℕ} (hj : 0 < j) {u : ℝ}
    (h : ((P.walk (k * 2 ^ j)).dom.card : ℝ) ≤ Real.exp (j * u)) :
    ∃ i < j, (P.walk (k * 2 ^ i * 2)).entropy ≤ u + (P.walk (k * 2 ^ i)).entropy := by
  by_contra! fail
  let e := fun i : ℕ => (P.walk (k * 2 ^ i)).entropy
  have growth (i : ℕ) (hi : i < j) : ((i : ℝ) + 1) * u < e (i + 1) := by
    have step (r : ℕ) (hr : r < j) : u + e r < e (r + 1) := by
      simpa only [e, pow_succ, ← mul_assoc] using fail r hr
    induction i with
    | zero =>
      have hn : 0 ≤ e 0 := entropy_nonneg _
      push_cast
      linarith only [hn, step 0 hi]
    | succ i ih =>
      push_cast
      linarith only [step (i + 1) hi, ih (by omega)]
  have he := growth (j - 1) (by omega)
  rw [Nat.sub_add_cancel hj, Nat.cast_sub hj, Nat.cast_one, sub_add_cancel] at he
  exact not_lt_of_ge ((P.walk _).entropy_le h) he

end BGT.Walks.Law
