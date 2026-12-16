/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Shooting.Map
import LeanPool.FigureEight.Shooting.CenterOfMass
import LeanPool.FigureEight.Soundness.Krawczyk
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar

/-!
# Zero

(section `Main5` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8 Metric

namespace Fig8C

lemma sum4_mem {f : Fin 4 → ℝ} {F : Fin 4 → IV} (h : ∀ k, IV.mem (f k) (F k)) :
    IV.mem (∑ k, f k) (sum4 F) := by
  rw [Fin.sum_univ_four]
  have := IV.add_mem (IV.add_mem (h 0) (h 1)) (IV.add_mem (h 2) (h 3))
  convert this using 1
  · ring
  · rfl

lemma toR_abs (n : Int) : toR |n| = |toR n| := by
  unfold toR; rw [abs_div]; push_cast; rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]

lemma abs_le_maxabs {x : ℝ} {a : IV} (h : IV.mem x a) : |x| ≤ toR (maxabs a) := by
  have hm : toR (maxabs a) = max |toR a.lo| |toR a.hi| := by
    unfold maxabs
    rcases le_total |a.lo| |a.hi| with h' | h'
    · rw [max_eq_right h', max_eq_right, toR_abs]; rw [← toR_abs, ← toR_abs]; exact toR_le h'
    · rw [max_eq_left h', max_eq_left, toR_abs]; rw [← toR_abs, ← toR_abs]; exact toR_le h'
  rw [hm]
  obtain ⟨h1, h2⟩ := h
  exact abs_le_max_abs_abs h1 h2

lemma Row.get_ne {R : Row} (h : R.ne = true) (j : Fin 4) : toR (R.get j).lo ≤ toR (R.get j).hi := by
  unfold Row.ne at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, i3⟩ := h
  fin_cases j
  · exact IV.ne_spec i0
  · exact IV.ne_spec i1
  · exact IV.ne_spec i2
  · exact IV.ne_spec i3

lemma krawOK_spec : qI < S ∧ 0 ≤ qI ∧
    (∀ i, rsum i ≤ qI ∧ maxabs (CFint i) * S + qI * RR ≤ RR * S) ∧ ∀ k, (Mrow k).ne = true := by
  have h := krawOK_true
  simp only [krawOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem exists_zero (hc : Cert) : ∃ z ∈ closedBall zc rr, Fz z = 0 := by
  obtain ⟨hqS, hq0, hrows, hne⟩ := krawOK_spec
  have hS : toR S = 1 := toR_S
  have hrr : 0 ≤ rr := toR_nonneg (by norm_num [RR])
  refine kraw_real (F := Fz) (zc := zc) (r := rr) (q := toR qI) hrr (toR_nonneg hq0)
    (by rw [← hS]; exact toR_lt hqS)
    (fun i k => toR (Cn i k)) (fun i k => (Dq i k : ℝ)) ?_
    (fun i j => toR (maxabs (Rint i j))) (fun k j => {x | IV.mem x ((Mrow k).get j)}) ?_ ?_ ?_
    (fun i => toR (maxabs (CFint i))) ?_ ?_
  · intro i j
    have := congrArg (fun x : ℚ => (x : ℝ)) (DC_inv i j)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat] at this
    rw [show (∑ k, (Dq i k : ℝ) * toR (Cn k j)) = ∑ k, (Dq i k : ℝ) * ((Cn k j : ℝ) / 2 ^ 80) from
        rfl,
      this]
    split_ifs <;> simp
  · intro z hz z' hz'
    by_cases hw : z - z' = 0
    · have he : z = z' := sub_eq_zero.mp hw
      subst he
      refine ⟨fun k j => toR ((Mrow k).get j).lo, fun k j => ⟨le_rfl, Row.get_ne (hne k) j⟩,
        fun k => by simp⟩
    · have hd := Fz_diff hc hz hz' hw
      choose m hm he using fun k => Row.mem_iff_sum (hd k)
      exact ⟨m, fun k j => hm k j, fun k => by rw [he k]; rfl⟩
  · intro m hm i j
    apply abs_le_maxabs
    unfold Rint
    apply IV.sub_mem
    · split_ifs <;> [exact toR_ivp _ hS.symm; exact toR_ivp _ toR_zero.symm]
    · exact sum4_mem fun k => IV.mul_mem (toR_ivp _ rfl) (hm k j)
  · intro i
    have := (hrows i).1
    unfold rsum at this
    rw [Fin.sum_univ_four]
    have := toR_le this
    simp only [toR_add] at this
    exact this
  · intro i
    apply abs_le_maxabs
    exact sum4_mem fun k => IV.mul_mem (toR_ivp _ rfl) (Fz_pt hc k)
  · intro i
    have h := (hrows i).2
    have h' : ((maxabs (CFint i) * S + qI * RR : Int) : ℝ) ≤ ((RR * S : Int) : ℝ) :=
        by exact_mod_cast h
    simp only [rr, toR, S] at h' ⊢
    push_cast at h' ⊢
    have h80 : (2 : ℝ)^80 = 1208925819614629174706176 := by norm_num
    rw [h80, div_mul_div_comm, div_add_div _ _ (by norm_num) (by norm_num),
      div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [h']

end Fig8C
