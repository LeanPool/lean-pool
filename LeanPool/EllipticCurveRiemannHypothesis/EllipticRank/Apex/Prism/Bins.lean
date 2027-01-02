/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.API
public import LeanPool.EllipticCurveModularity.RankCircuits.Cash

/-! # Bins of a tint -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Tint

open Real Set
variable (T : Tint)

open scoped Classical in
/-- The real number `(1 + 100 * T.q) * T.h`. -/
def step := (1+100*T.q)*T.h
open scoped Classical in
/-- The natural number `⌊(1 - 500 * T.q) * log 2 / T.h⌋₊`. -/
def n := ⌊(1-500*T.q)*log 2/T.h⌋₊
open scoped Classical in
/-- The finite type `Fin T.n` of bins. -/
abbrev Bin := Fin T.n
open scoped Classical in
/-- The real number `exp (32 * T.q + i.val * T.step)` for the bin `i`. -/
def c (i : T.Bin) := exp (32*T.q + i.val*T.step)

open scoped Classical in
lemma c_pos (i) : 0 < T.c i := exp_pos _

namespace Good

variable {T} (g : T.Good)
include g

open scoped Classical in
lemma tiny : 0 < T.h ∧ T.h ≤ T.q ∧ 0 < T.δ ∧ T.δ ≤ T.q ∧ T.q ≤ 1/10^6 :=
  ⟨g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.q_le⟩

open scoped Classical in
lemma q_pos : 0 < T.q := g.h_pos.trans_le g.h_le

open scoped Classical in
omit g in
lemma log2 : 1/2 ≤ log 2 := by
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

open scoped Classical in
lemma count : (1-600*T.q)*log 2 ≤ T.n*T.h := by cash [g.tiny,log2] unfold [n]

open scoped Classical in
lemma left (i : T.Bin) : 1+32*T.q ≤ T.c i :=
  le_trans (by cash [g.tiny] unfold [step]) (add_one_le_exp _)

open scoped Classical in
lemma right (i : T.Bin) : T.c i ≤ 2-32*T.q := by
  have k : 32*T.q + i.val*T.step + 32*T.q ≤ log 2 := by
    have d : i.val*T.h ≤ (1-500*T.q)*log 2 := by
      have j := i.isLt
      change i.val < ⌊(1-500*T.q)*log 2/T.h⌋₊ at j
      cash [g.tiny,log2]
    have tiny := g.tiny
    have e : (1+100*T.q)*(1-500*T.q) ≤ 1-400*T.q := by cash
    have f := mul_le_mul_of_nonneg_left d (show 0 ≤ 1+100*T.q by cash)
    have z := mul_le_mul_of_nonneg_right e (show 0 ≤ log 2 by positivity)
    unfold step
    nlinarith only [f,z,mul_le_mul_of_nonneg_left log2 g.q_pos.le,g.q_pos]
  have e := exp_le_exp.mpr k
  rw [exp_add,exp_log (by norm_num)] at e
  change T.c i * _ ≤ _ at e
  cash [g.tiny,g.left i,add_one_le_exp (32*T.q)]

open scoped Classical in
lemma gap_aux {i j : T.Bin} (hij : i < j) :
    T.c i * (1+T.step) ≤ T.c j := by
  refine (mul_le_mul_of_nonneg_left
    (by simpa only [add_comm] using add_one_le_exp T.step)
    (T.c_pos i).le).trans ?_
  change T.c i * exp T.step ≤ _
  rw [c,c,← exp_add,exp_le_exp]
  change i.val < j.val at hij
  cash [g.tiny] unfold [step]

open scoped Classical in
lemma gap {i j : T.Bin} (hij : i ≠ j) :
    T.c i * (1+20*T.q)*T.h < |T.c i - T.c j| := by
  have q := g.tiny
  rcases hij.lt_or_gt with w | w
  · have e : (1+20*T.q)*T.h < T.step := by cash unfold [step]
    cash [g.gap_aux w,T.c_pos i]
  · have f : 0 < 1-(1+20*T.q)*T.h := by cash
    have e : 1 < (1+T.step)*(1-(1+20*T.q)*T.h) := by
      have w : (1+100*T.q)*(1+20*T.q)*T.h ≤ 4*T.q :=
        mul_le_mul (by cash) g.h_le g.h_pos.le (by norm_num)
      unfold step
      nlinarith only [mul_pos g.q_pos g.h_pos,
        mul_le_mul_of_nonneg_right w g.h_pos.le]
    have t := (mul_lt_mul_of_pos_left e (T.c_pos j))
    rw [mul_one,← mul_assoc] at t
    have k := t.trans_le (mul_le_mul_of_nonneg_right (g.gap_aux w) f.le)
    nlinarith only [k,le_abs_self (T.c i - T.c j)]

open scoped Classical in
lemma middle (i : T.Bin) {x} (hx : |x - 1| ≤ 2 * T.q) :
    T.c i*x ∈ Ioo (1+10*T.q) (2-10*T.q) := by
  rw [mem_Ioo]
  have q := g.tiny
  have x0 : 0 ≤ x := by cash
  rw [abs_le] at hx
  constructor
  · have h := mul_le_mul (g.left i) (show 1-2*T.q ≤ x by cash)
      (by cash) (T.c_pos i).le
    cash
  · have h := mul_le_mul (g.right i) (show x ≤ 1+2*T.q by cash) x0 (by cash)
    cash

open scoped Classical in
lemma in_x (i : T.Bin) {x} (hx : |x - 1| ≤ 2 * T.q) :
    T.c i*x ∈ Ioo 1 2 :=
  Ioo_subset_Ioo (by cash [g.tiny]) (by cash [g.tiny]) (g.middle i hx)

open scoped Classical in
lemma in_y (i : T.Bin) {x} (hx : |x - T.δ| ≤ T.q * T.δ) :
    T.c i*x ∈ Ioo T.δ (2*T.δ) := by
  obtain ⟨l,r⟩ := g.in_x i (x := x/T.δ) (by cash [g.tiny])
  rw [← mul_div_assoc,lt_div_iff₀ g.δ_pos,one_mul] at l
  rw [← mul_div_assoc,div_lt_iff₀ g.δ_pos] at r
  exact ⟨l,r⟩

open scoped Classical in
/-- For `w = 0`, any momentum sum forces X bin to match Z bin. Indeed
the Y vertical is tiny compared with bin spacing and X and Z have tight
vertical localization in their bins. -/
lemma rigid {i j k : T.Bin} {x y z : ℝ} (hx : |x - 1| ≤ T.h / 2)
    (hy : |y - T.δ| ≤ T.q * T.δ) (hz : |z - (1 + T.δ)| ≤ T.h / 2)
    (e : T.c i * x + T.c j * y = T.c k * z) (w : T.w = 0) :
    i = k := by
  by_contra ne
  have gi := g.gap ne
  have gk := g.gap (Ne.symm ne)
  rw [abs_sub_comm] at gk
  refine (add_lt_add gi gk).not_ge ?_
  have ⟨yl,yr⟩ := g.in_y j hy
  have a := mul_le_mul_of_nonneg_left hx (T.c_pos i).le
  have b := mul_le_mul_of_nonneg_left hz (T.c_pos k).le
  have aux (i : T.Bin) (u : ℝ) : T.c i * |u| = |T.c i * u| := by
    rw [abs_mul,abs_of_pos (T.c_pos _)]
  rw [aux,abs_le] at a b
  have ck : T.c k*T.δ ≤ 2*T.δ :=
    mul_le_mul_of_nonneg_right ((g.right k).trans (by cash [g.tiny])) g.δ_pos.le
  have qh := mul_nonneg g.q_pos.le g.h_pos.le
  have slack (i : T.Bin) := mul_le_mul_of_nonneg_right
    (show 1 ≤ T.c i by cash [g.left i,g.tiny]) qh
  rcases abs_choice (T.c i - T.c k) with h|h <;> rw [h] <;>
    linarith only [a,b,e,ck,yl,yr,g.δ_pos,mul_pos (T.c_pos k) g.δ_pos,
      qh,g.rig w,slack i,slack k]

end Good
end Tint
end OAI.NumberTheory.EllipticRank.Apex
