/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Data
public import LeanPool.FigureEight.Shooting.Parameters
public import LeanPool.FigureEight.Soundness.SecantDifference
public import LeanPool.FigureEight.Soundness.Step
import LeanPool.FigureEight.Soundness.SecantRun
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Chunks

(section `Main2` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8 Metric

namespace Fig8C

lemma hh_pos : 0 < hh := by norm_num [hh, τ0]
lemma τ0_eq : 400 * hh = τ0 := by unfold hh; ring
lemma τ0_lt : τ0 < 3 / 4 := by norm_num [τ0]
lemma τ0_pos : 0 < τ0 := by norm_num [τ0]

lemma hdOK : HDok hd hh := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num [hd, toR, hh, τ0]
  · constructor <;> norm_num [hd, toR, hh, τ0]
  · constructor <;> norm_num [hd, toR, hh, τ0]
  · intro s hs
    have : hh ≤ toR 1593241821475654355998 := by norm_num [toR, hh, τ0]
    constructor
    · simp only [hd, toR]; norm_num; exact hs.1
    · exact hs.2.trans this

lemma h2OK : ∀ r ∈ Icc 0 hh, IV.mem (r ^ 2 / 2) h2I := by
  intro r hr
  have : hh ^ 2 / 2 ≤ toR 1049865699165990221 := by norm_num [toR, hh, τ0]
  constructor
  · simp only [h2I, toR]; norm_num; positivity
  · refine le_trans ?_ this
    have := pow_le_pow_left₀ hr.1 hr.2 2
    linarith

/-- chunk boundaries -/
def XS : ℕ → St
  | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | 5 => X5 | 6 => X6 | 7 => X7 | 8 => X8
  | 9 => X9 | _ => X10
/-- Secant matrix at the start of chunk `k`. -/
def NS : ℕ → SM
  | 0 => N0 | 1 => N1 | 2 => N2 | 3 => N3 | 4 => N4 | 5 => N5 | 6 => N6 | 7 => N7 | 8 => N8
  | 9 => N9 | _ => N10
/-- The step check used in chunk `k`. -/
def CH (k : ℕ) : St → Bool := if k < 2 then chkNear else chkFar

/-- the kernel-checked certificate -/
structure Cert : Prop where
  chunks : ∀ k < 10, runS hd h2I (CH k) 40 (XS k) (NS k) = some (XS (k + 1), NS (k + 1))
  pt1 : run hd (fun _ => true) 200 Xpt = some Ppt1
  pt2 : run hd (fun _ => true) 200 Ppt1 = some Ppt2

/-- The time at the start of chunk `k`. -/
noncomputable def tk (k : ℕ) : ℝ := (40 * k : ℝ) * hh

lemma tk_dom {k : ℕ} (hk : k < 10) : Icc (tk k) (tk k + (40 : ℕ) * hh) ⊆ Ioo (-(3 / 4) : ℝ) (3 / 4)
    :=
    by
  intro s hs
  have h1 : 0 ≤ tk k := by unfold tk; have := hh_pos; positivity
  have hk' : (k : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  have h2 : tk k + (40 : ℕ) * hh ≤ τ0 := by
    unfold tk; rw [← τ0_eq]; push_cast; nlinarith [hh_pos]
  constructor <;> linarith [hs.1, hs.2, τ0_lt]

lemma tk_succ (k : ℕ) : tk k + (40 : ℕ) * hh = tk (k + 1) := by unfold tk; push_cast; ring

theorem box_chain (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    ∀ k ≤ 10, St.mem (αz z (tk k)) (XS k) ∧
      ∀ j < k, ∀ s ∈ Icc (tk j) (tk (j + 1)), ∃ B, CH j B = true ∧ okSt B = true ∧ St.mem (αz z s) B
          := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have : tk 0 = 0 := by simp [tk]
    rw [this, αz0]; exact X0_mem hz
  | succ k ih =>
    intro hk
    obtain ⟨hx, hprev⟩ := ih (Nat.le_of_succ_le hk)
    have hk' : k < 10 := hk
    obtain ⟨hy, hall⟩ := run_sound (αzD z) hh_pos hdOK 40 (tk_dom hk') (runS_run 40 (hc.chunks k
        hk')) hx
    rw [tk_succ] at hy hall
    refine ⟨hy, fun j hj s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact hprev j hj s hs
    · subst hj; exact hall (by norm_num) s hs

theorem sec_chain (hc : Cert) {z z' : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr)
    (hz' : z' ∈ closedBall zc rr) (hw : z - z' ≠ 0) (h0 : SMm (Xs z) (Xs z') N0 (z - z')) :
    ∀ k ≤ 10, SMm (αz z (tk k)) (αz z' (tk k)) (NS k) (z - z') := by
  intro k
  induction k with
  | zero =>
    intro _
    have : tk 0 = 0 := by simp [tk]
    rw [this, αz0, αz0]; exact h0
  | succ k ih =>
    intro hk
    have hk' : k < 10 := hk
    have hN := ih (Nat.le_of_succ_le hk)
    have hx := (box_chain hc hz k (Nat.le_of_succ_le hk)).1
    have hx' := (box_chain hc hz' k (Nat.le_of_succ_le hk)).1
    have := runS_sound (αzD z) (αzD z') hh_pos hdOK h2OK hw 40 (tk_dom hk') (hc.chunks k hk') hx hx'
        hN
    rwa [tk_succ] at this

end Fig8C
