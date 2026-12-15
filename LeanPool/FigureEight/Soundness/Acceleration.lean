/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.ExistenceODE
public import LeanPool.FigureEight.Soundness.Pair
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# Acceleration

(section `AccS` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8

namespace Fig8C

/-- the jerk `d/dt accel(q)` along velocity `v` -/
noncomputable def jerk (q v : Fin 3 → ℂ) (i : Fin 3) : ℂ := ∑ j, jf (q j - q i) (v j - v i)

lemma f_neg (d : ℂ) : (-d) / ((‖-d‖ ^ 3 : ℝ) : ℂ) = -(d / ((‖d‖ ^ 3 : ℝ) : ℂ)) := by
  rw [norm_neg, neg_div]

lemma jf_neg (d e : ℂ) : jf (-d) (-e) = -jf d e := by
  unfold jf; simp only [norm_neg, Complex.neg_re, Complex.neg_im]
  push_cast; ring

lemma jf_zero (e : ℂ) : jf 0 e = 0 := by simp [jf]

lemma accel_0 (q : Fin 3 → ℂ) : accel q 0 =
    (q 1 - q 0) / ((‖q 1 - q 0‖ ^ 3 : ℝ) : ℂ) + (q 2 - q 0) / ((‖q 2 - q 0‖ ^ 3 : ℝ) : ℂ) := by
  rw [accel_eq_sum, Fin.sum_univ_three]; simp
lemma accel_1 (q : Fin 3 → ℂ) : accel q 1 =
    (q 2 - q 1) / ((‖q 2 - q 1‖ ^ 3 : ℝ) : ℂ) - (q 1 - q 0) / ((‖q 1 - q 0‖ ^ 3 : ℝ) : ℂ) := by
  rw [accel_eq_sum, Fin.sum_univ_three]
  have : q 0 - q 1 = -(q 1 - q 0) := by ring
  rw [this, f_neg]; simp; ring
lemma accel_2 (q : Fin 3 → ℂ) : accel q 2 =
    -((q 2 - q 0) / ((‖q 2 - q 0‖ ^ 3 : ℝ) : ℂ) + (q 2 - q 1) / ((‖q 2 - q 1‖ ^ 3 : ℝ) : ℂ)) := by
  rw [accel_eq_sum, Fin.sum_univ_three]
  have h1 : q 0 - q 2 = -(q 2 - q 0) := by ring
  have h2 : q 1 - q 2 = -(q 2 - q 1) := by ring
  rw [h1, h2, f_neg, f_neg]; simp; ring

lemma jerk_0 (q v : Fin 3 → ℂ) : jerk q v 0 = jf (q 1 - q 0) (v 1 - v 0) + jf (q 2 - q 0) (v 2 - v
    0) := by
  unfold jerk; rw [Fin.sum_univ_three]; simp [jf_zero]
lemma jerk_1 (q v : Fin 3 → ℂ) : jerk q v 1 = jf (q 2 - q 1) (v 2 - v 1) - jf (q 1 - q 0) (v 1 - v
    0) := by
  unfold jerk; rw [Fin.sum_univ_three]
  have h1 : q 0 - q 1 = -(q 1 - q 0) := by ring
  have h2 : v 0 - v 1 = -(v 1 - v 0) := by ring
  rw [h1, h2, jf_neg]; simp [jf_zero]; ring
lemma jerk_2 (q v : Fin 3 → ℂ) : jerk q v 2 = -(jf (q 2 - q 0) (v 2 - v 0) + jf (q 2 - q 1) (v 2 - v
    1)) := by
  unfold jerk; rw [Fin.sum_univ_three]
  have h1 : q 0 - q 2 = -(q 2 - q 0) := by ring
  have h2 : v 0 - v 2 = -(v 2 - v 0) := by ring
  have h3 : q 1 - q 2 = -(q 2 - q 1) := by ring
  have h4 : v 1 - v 2 = -(v 2 - v 1) := by ring
  rw [h1, h2, h3, h4, jf_neg, jf_neg]; simp [jf_zero]; ring

/-- state membership -/
def St.mem (x : PS) (B : St) : Prop :=
  P2.mem (x.1 0) B.q0 ∧ P2.mem (x.1 1) B.q1 ∧ P2.mem (x.1 2) B.q2 ∧
  P2.mem (x.2 0) B.v0 ∧ P2.mem (x.2 1) B.v1 ∧ P2.mem (x.2 2) B.v2

lemma okSt_spec {x : PS} {B : St} (_hx : St.mem x B) (h : okSt B = true) :
    pairOK (B.q1.sub B.q0) = true ∧ pairOK (B.q2.sub B.q0) = true ∧ pairOK (B.q2.sub B.q1) = true :=
        by
  unfold okSt at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩

lemma okSt_sep {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    ∀ i j, i ≠ j → 1 / 2 < ‖x.1 j - x.1 i‖ := by
  obtain ⟨h1, h2, h3⟩ := okSt_spec hx h
  obtain ⟨m0, m1, m2, -⟩ := hx
  have a := (pairOK_spec (P2.sub_mem m1 m0) h1).1
  have b := (pairOK_spec (P2.sub_mem m2 m0) h2).1
  have c := (pairOK_spec (P2.sub_mem m2 m1) h3).1
  have a' : ‖x.1 0 - x.1 1‖ = ‖x.1 1 - x.1 0‖ := norm_sub_rev _ _
  have b' : ‖x.1 0 - x.1 2‖ = ‖x.1 2 - x.1 0‖ := norm_sub_rev _ _
  have c' : ‖x.1 1 - x.1 2‖ = ‖x.1 2 - x.1 1‖ := norm_sub_rev _ _
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

lemma okSt_Sep {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) : Sep (1 / 2) x.1 :=
  fun i j hij => (okSt_sep hx h i j hij).le

lemma acc_mem {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    P2.mem (accel x.1 0) (acc0 B) ∧ P2.mem (accel x.1 1) (acc1 B) ∧ P2.mem (accel x.1 2) (acc2 B) :=
        by
  obtain ⟨h1, h2, h3⟩ := okSt_spec hx h
  obtain ⟨m0, m1, m2, -⟩ := hx
  have a := force_mem (P2.sub_mem m1 m0) h1
  have b := force_mem (P2.sub_mem m2 m0) h2
  have c := force_mem (P2.sub_mem m2 m1) h3
  refine ⟨?_, ?_, ?_⟩
  · rw [accel_0]; exact P2.add_mem a b
  · rw [accel_1]; exact P2.sub_mem c a
  · rw [accel_2]; exact P2.neg_mem (P2.add_mem b c)

lemma jrk_mem {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    P2.mem (jerk x.1 x.2 0) (jrk0 B) ∧ P2.mem (jerk x.1 x.2 1) (jrk1 B) ∧
      P2.mem (jerk x.1 x.2 2) (jrk2 B) := by
  obtain ⟨h1, h2, h3⟩ := okSt_spec hx h
  obtain ⟨m0, m1, m2, n0, n1, n2⟩ := hx
  have a := jforce_mem (P2.sub_mem m1 m0) (P2.sub_mem n1 n0) h1
  have b := jforce_mem (P2.sub_mem m2 m0) (P2.sub_mem n2 n0) h2
  have c := jforce_mem (P2.sub_mem m2 m1) (P2.sub_mem n2 n1) h3
  refine ⟨?_, ?_, ?_⟩
  · rw [jerk_0]; exact P2.add_mem a b
  · rw [jerk_1]; exact P2.sub_mem c a
  · rw [jerk_2]; exact P2.neg_mem (P2.add_mem b c)

theorem hasDerivAt_accel {γ : ℝ → Fin 3 → ℂ} {w : Fin 3 → ℂ} {t : ℝ} (hγ : HasDerivAt γ w t)
    (hs : ∀ i j, i ≠ j → γ t i ≠ γ t j) (i : Fin 3) :
    HasDerivAt (fun s => accel (γ s) i) (jerk (γ t) w i) t := by
  have hc : ∀ k, HasDerivAt (fun s => γ s k) (w k) t := fun k => hasDerivAt_pi.mp hγ k
  simp_rw [accel_eq_sum]
  unfold jerk
  apply HasDerivAt.fun_sum
  intro j _
  by_cases hij : j = i
  · subst hij
    have : (fun s => (γ s j - γ s j) / ((‖γ s j - γ s j‖ ^ 3 : ℝ) : ℂ)) = fun _ => 0 := by
      funext s; simp
    rw [this, sub_self, jf_zero]; exact hasDerivAt_const _ _
  · exact hasDerivAt_force ((hc j).sub (hc i)) (sub_ne_zero.mpr (hs j i hij))

end Fig8C
