/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Shooting.Parameters
public import LeanPool.FigureEight.Soundness.SecantDifference
import LeanPool.FigureEight.Soundness.NearCrossing
import LeanPool.FigureEight.Soundness.Step
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar

/-!
# CenterOfMass

(section `Main3` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8 Metric

namespace Fig8C

lemma toR_S : toR S = 1 := by norm_num [toR, S]
lemma toR_zero : toR 0 = 0 := by simp [toR]

lemma row_e0 {w : Fin 4 → ℝ} {x : ℝ} (c : Int) (h : x = toR c * w 0) : Row.mem x (erow 0 c) w :=
  ⟨toR c, 0, 0, 0, toR_ivp _ rfl, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm,
    toR_ivp _ toR_zero.symm, by rw [h]; ring⟩
lemma row_e1 {w : Fin 4 → ℝ} {x : ℝ} (c : Int) (h : x = toR c * w 1) : Row.mem x (erow 1 c) w :=
  ⟨0, toR c, 0, 0, toR_ivp _ toR_zero.symm, toR_ivp _ rfl, toR_ivp _ toR_zero.symm,
    toR_ivp _ toR_zero.symm, by rw [h]; ring⟩
lemma row_e2 {w : Fin 4 → ℝ} {x : ℝ} (c : Int) (h : x = toR c * w 2) : Row.mem x (erow 2 c) w :=
  ⟨0, 0, toR c, 0, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm, toR_ivp _ rfl,
    toR_ivp _ toR_zero.symm, by rw [h]; ring⟩
lemma row_e3 {w : Fin 4 → ℝ} {x : ℝ} (c : Int) (h : x = toR c * w 3) : Row.mem x (erow 3 c) w :=
  ⟨0, 0, 0, toR c, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm,
    toR_ivp _ rfl, by rw [h]; ring⟩
lemma row_z {w : Fin 4 → ℝ} {x : ℝ} (h : x = 0) : Row.mem x zrow w :=
  ⟨0, 0, 0, 0, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm,
    toR_ivp _ toR_zero.symm, by rw [h]; ring⟩

lemma N0_mem (z z' : Fin 4 → ℝ) : SMm (Xs z) (Xs z') N0 (z - z') := by
  have tS : toR S = 1 := toR_S
  have tnS : toR (-S) = -1 := by rw [toR_neg, tS]
  have t2S : toR (-2 * S) = -2 := by unfold toR S; norm_num
  refine ⟨⟨row_z ?_, row_z ?_⟩, ⟨row_e0 _ ?_, row_e1 _ ?_⟩, ⟨row_e0 _ ?_, row_e1 _ ?_⟩,
    ⟨row_e2 _ ?_, row_e3 _ ?_⟩, ⟨row_e2 _ ?_, row_e3 _ ?_⟩, ⟨row_e2 _ ?_, row_e3 _ ?_⟩⟩ <;>
    simp only [Xs, tS, tnS, t2S, Pi.sub_apply] <;> simp <;> ring

/-! ### conservation of the center of mass -/

lemma phiR_neg (ρ : ℝ) (d : ℂ) : phiR ρ (-d) = -phiR ρ d := by
  unfold phiR; rw [norm_neg, neg_div]

lemma accelR_sum (ρ : ℝ) (q : Fin 3 → ℂ) : ∑ i, accelR ρ q i = 0 := by
  unfold accelR
  simp only [Fin.sum_univ_three]
  have h1 : q 0 - q 1 = -(q 1 - q 0) := by ring
  have h2 : q 0 - q 2 = -(q 2 - q 0) := by ring
  have h3 : q 1 - q 2 = -(q 2 - q 1) := by ring
  rw [h1, h2, h3, phiR_neg, phiR_neg, phiR_neg]
  simp [phiR]; ring

lemma const_of_deriv_zero {f : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt f 0 s) : f t = f 0 := by
  obtain ⟨c1, -, e1⟩ := mvt_Icc ht (fun s hs => hasDerivAt_re (hd s hs))
  obtain ⟨c2, -, e2⟩ := mvt_Icc ht (fun s hs => hasDerivAt_im (hd s hs))
  simp at e1 e2
  apply Complex.ext <;> linarith

theorem com_zero (z : Fin 4 → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (3 / 4 : ℝ)) :
    ∑ i, (αz z t).1 i = 0 ∧ ∑ i, (αz z t).2 i = 0 := by
  have hdom : ∀ s ∈ Icc 0 t, s ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  have hv : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => ∑ i, (αz z s).2 i) 0 s := fun s hs => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => dvel (αzD z) (hdom s hs) i
    rwa [accelR_sum] at this
  have hP : ∀ s ∈ Icc 0 t, ∑ i, (αz z s).2 i = 0 := fun s hs => by
    rcases hs.1.lt_or_eq with h | h
    · rw [const_of_deriv_zero h (fun r hr => hv r ⟨hr.1, hr.2.trans hs.2⟩), αz0]
      simp [Xs, Fin.sum_univ_three]; ring
    · subst h; rw [αz0]; simp [Xs, Fin.sum_univ_three]; ring
  have hq : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => ∑ i, (αz z s).1 i) 0 s := fun s hs => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => dpos (αzD z) (hdom s hs) i
    rwa [hP s hs] at this
  refine ⟨?_, hP t ⟨ht.1.le, le_rfl⟩⟩
  rw [const_of_deriv_zero ht.1 hq, αz0]
  simp [Xs, Fin.sum_univ_three]

end Fig8C
