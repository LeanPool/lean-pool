/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.ForceDerivative
public import LeanPool.FigureEight.Soundness.Interval
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar

/-!
# Pair

(section `PairS` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set

namespace Fig8C

/-- The complex number lies in the box. -/
def P2.mem (z : ℂ) (p : P2) : Prop := IV.mem z.re p.x ∧ IV.mem z.im p.y

lemma P2.add_mem {z w : ℂ} {a b : P2} (hz : P2.mem z a) (hw : P2.mem w b) :
    P2.mem (z + w) (a.add b) := ⟨by simpa [P2.add] using IV.add_mem hz.1 hw.1,
        by simpa [P2.add] using IV.add_mem hz.2 hw.2⟩
lemma P2.sub_mem {z w : ℂ} {a b : P2} (hz : P2.mem z a) (hw : P2.mem w b) :
    P2.mem (z - w) (a.sub b) := ⟨by simpa [P2.sub] using IV.sub_mem hz.1 hw.1,
        by simpa [P2.sub] using IV.sub_mem hz.2 hw.2⟩
lemma P2.neg_mem {z : ℂ} {a : P2} (hz : P2.mem z a) : P2.mem (-z) a.neg :=
  ⟨by simpa [P2.neg] using IV.neg_mem hz.1, by simpa [P2.neg] using IV.neg_mem hz.2⟩
lemma P2.smul_mem {c : ℝ} {z : ℂ} {C : IV} {a : P2} (hc : IV.mem c C) (hz : P2.mem z a) :
    P2.mem ((c : ℂ) * z) (a.smul C) :=
  ⟨by simpa [P2.smul] using IV.mul_mem hc hz.1, by simpa [P2.smul] using IV.mul_mem hc hz.2⟩

lemma r2_mem {z : ℂ} {d : P2} (hz : P2.mem z d) : IV.mem (z.re ^ 2 + z.im ^ 2) (r2 d) :=
  IV.add_mem (IV.sq_mem hz.1) (IV.sq_mem hz.2)

lemma norm_sq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Figure8.norm_eq_sqrt', Real.sq_sqrt (by positivity)]

lemma r3_mem {z : ℂ} {d : P2} (hz : P2.mem z d) : IV.mem (‖z‖ ^ 3) (r3 d) := by
  have h1 := r2_mem hz
  have h2 := IV.sqrt_mem h1 (by positivity)
  have := IV.mul_mem h1 h2
  rw [← Figure8.norm_eq_sqrt', ← norm_sq'] at this
  convert this using 1
  · ring
  · rfl

lemma pairOK_spec {z : ℂ} {d : P2} (hz : P2.mem z d) (h : pairOK d = true) :
    1 / 2 < ‖z‖ ∧ 0 < (r3 d).lo ∧ 0 < (r2 d).lo := by
  unfold pairOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2, ?_⟩
  · have h1 := (r2_mem hz).1
    have h2 : toR (S / 4) < toR (r2 d).lo := toR_lt h.1
    have h3 : toR (S / 4) = 1 / 4 := by unfold toR S; norm_num
    rw [← norm_sq'] at h1
    have : (1 / 2 : ℝ) ^ 2 < ‖z‖ ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  · have : (0 : Int) ≤ S / 4 := by unfold S; norm_num
    omega

lemma force_mem {z : ℂ} {d : P2} (hz : P2.mem z d) (h : pairOK d = true) :
    P2.mem (z / ((‖z‖ ^ 3 : ℝ) : ℂ)) (force d) := by
  obtain ⟨-, h3, -⟩ := pairOK_spec hz h
  have hi := IV.inv_mem (r3_mem hz) h3
  have := P2.smul_mem hi hz
  rw [div_eq_inv_mul]; push_cast at this ⊢; exact this

lemma jforce_mem {z w : ℂ} {d e : P2} (hz : P2.mem z d) (hw : P2.mem w e) (h : pairOK d = true) :
    P2.mem (Figure8.jf z w) (jforce d e) := by
  obtain ⟨hn, h3, h2⟩ := pairOK_spec hz h
  have hzn : 0 < ‖z‖ := by linarith
  have hri := IV.inv_mem (r3_mem hz) h3
  have hr2i := IV.inv_mem (r2_mem hz) h2
  have hde := IV.add_mem (IV.mul_mem hz.1 hw.1) (IV.mul_mem hz.2 hw.2)
  have h3m : IV.mem 3 three := by unfold three IV.mem toR S; norm_num
  have hc := IV.mul_mem (IV.mul_mem h3m hde) (IV.mul_mem hri hr2i)
  have ex := IV.sub_mem (IV.mul_mem hw.1 hri) (IV.mul_mem hz.1 hc)
  have ey := IV.sub_mem (IV.mul_mem hw.2 hri) (IV.mul_mem hz.2 hc)
  have k : (z.re ^ 2 + z.im ^ 2)⁻¹ = (‖z‖ ^ 2)⁻¹ := by rw [norm_sq']
  rw [k] at ex ey
  have hz5 : (‖z‖ ^ 5)⁻¹ = (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
  unfold Figure8.jf
  constructor
  · rw [Complex.sub_re, Complex.div_ofReal_re, Complex.re_mul_ofReal, div_eq_mul_inv,
      div_eq_mul_inv, hz5]
    convert ex using 1; rfl
  · rw [Complex.sub_im, Complex.div_ofReal_im, Complex.im_mul_ofReal, div_eq_mul_inv,
      div_eq_mul_inv, hz5]
    convert ey using 1; rfl

end Fig8C
