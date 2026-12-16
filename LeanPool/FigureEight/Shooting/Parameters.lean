/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Acceleration
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar

/-!
# Parameters

(section `Main1` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8 Metric

namespace Fig8C

/-! ### parameters, initial states, regularized solutions -/

/-- The time `T/12` of the isosceles configuration, `T = 6.32591398`. -/
noncomputable def τ0 : ℝ := 632591398 / 100000000 / 12
/-- The step `τ0 / 400`. -/
noncomputable def hh : ℝ := τ0 / 400

/-- Centre of the parameter box. -/
def Zk : Fin 4 → Int := ![Z0, Z1, Z2, Z3]
/-- Centre of the parameter box, as real numbers. -/
noncomputable def zc : Fin 4 → ℝ := fun k => toR (Zk k)
/-- Radius of the parameter box, as a real number. -/
noncomputable def rr : ℝ := toR RR

/-- The initial Euler configuration with parameter `z`. -/
noncomputable def Xs (z : Fin 4 → ℝ) : PS :=
  (![0, ⟨z 0, z 1⟩, -⟨z 0, z 1⟩], ![-2 * ⟨z 2, z 3⟩, ⟨z 2, z 3⟩, ⟨z 2, z 3⟩])

lemma exR (z : Fin 4 → ℝ) : ∃ α : ℝ → PS, α 0 = Xs z ∧
    ∀ t ∈ Ioo (-(3 / 4) : ℝ) (3 / 4), HasDerivAt α (FR (1 / 2) (α t)) t :=
  existsR (by norm_num) (Xs z)

/-- A solution of the regularized problem with parameter `z`. -/
noncomputable def αz (z : Fin 4 → ℝ) : ℝ → PS := Classical.choose (exR z)
lemma αz0 (z : Fin 4 → ℝ) : αz z 0 = Xs z := (Classical.choose_spec (exR z)).1
lemma αzD (z : Fin 4 → ℝ) : ∀ t ∈ Ioo (-(3 / 4) : ℝ) (3 / 4),
    HasDerivAt (αz z) (FR (1 / 2) (αz z t)) t :=
  (Classical.choose_spec (exR z)).2

lemma toR_ivp (n : Int) {x : ℝ} (h : x = toR n) : IV.mem x (ivp n) := ⟨h.ge, h.le⟩

lemma ivmem_of {x : ℝ} {lo hi : Int} (h1 : toR lo ≤ x) (h2 : x ≤ toR hi) : IV.mem x ⟨lo, hi⟩ := ⟨h1,
    h2⟩

lemma Xs_mem (r : Int) (z : Fin 4 → ℝ) (h : ∀ k, |z k - toR (Zk k)| ≤ toR r) :
    St.mem (Xs z) (Xinit r) := by
  have b : ∀ k, toR (Zk k) - toR r ≤ z k ∧ z k ≤ toR (Zk k) + toR r := fun k => by
    have := abs_le.mp (h k); constructor <;> linarith [this.1, this.2]
  have t2 : ∀ n : Int, toR (2 * n) = 2 * toR n := fun n => by unfold toR; push_cast; ring
  obtain ⟨b0, b0'⟩ := b 0; obtain ⟨b1, b1'⟩ := b 1; obtain ⟨b2, b2'⟩ := b 2; obtain ⟨b3, b3'⟩ := b 3
  change toR Z0 - toR r ≤ z 0 at b0; change z 0 ≤ toR Z0 + toR r at b0'
  change toR Z1 - toR r ≤ z 1 at b1; change z 1 ≤ toR Z1 + toR r at b1'
  change toR Z2 - toR r ≤ z 2 at b2; change z 2 ≤ toR Z2 + toR r at b2'
  change toR Z3 - toR r ≤ z 3 at b3; change z 3 ≤ toR Z3 + toR r at b3'
  have e0 : (Xs z).1 0 = 0 := rfl
  have e1 : (Xs z).1 1 = ⟨z 0, z 1⟩ := rfl
  have e2 : (Xs z).1 2 = -⟨z 0, z 1⟩ := rfl
  have e3 : (Xs z).2 0 = -2 * ⟨z 2, z 3⟩ := rfl
  have e4 : (Xs z).2 1 = ⟨z 2, z 3⟩ := rfl
  have e5 : (Xs z).2 2 = ⟨z 2, z 3⟩ := rfl
  have h0 : toR 0 = 0 := by simp [toR]
  unfold St.mem P2.mem Xinit
  rw [e0, e1, e2, e3, e4, e5]
  simp only [ivp, Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im]
  refine ⟨⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩, ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩,
    ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩, ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩,
    ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩, ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩⟩ <;>
    simp only [toR_sub, toR_add, toR_neg, t2, h0] <;> norm_num <;> (try simp only [toR_neg,
        t2]) <;> linarith

lemma X0_mem {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) : St.mem (Xs z) X0 := by
  apply Xs_mem
  intro k
  have := dist_le_pi_dist z zc k
  rw [Real.dist_eq] at this
  exact this.trans hz

lemma Xpt_mem : St.mem (Xs zc) Xpt := by
  apply Xs_mem; intro k; simp [zc, toR]

end Fig8C
