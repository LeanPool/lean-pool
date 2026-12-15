/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Convex.Transport
public import LeanPool.FigureEight.Curvature
public import LeanPool.FigureEight.Shooting.FigureEight
import LeanPool.FigureEight.Convex.SupportLines
import LeanPool.FigureEight.Shooting.CenterOfMass
import LeanPool.FigureEight.Shooting.Zero
import LeanPool.FigureEight.Soundness.NearCrossing
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar

/-!
# Certificate

(section `Main7` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8 Metric Fig8Cvx

namespace Fig8C

/-- The curvature check used in chunk `k`. -/
def CC (k : ℕ) : St → Bool := if k < 2 then chkCurvBase else chkCurvFar

/-- the kernel-checked curvature certificate (reusing the chunk boxes) -/
structure CCert : Prop where
  chunks : ∀ k < 10, run hd (CC k) 40 (XS k) = some (XS (k + 1))

theorem curv_chain (hc : Cert) (hcc : CCert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    ∀ j < 10, ∀ s ∈ Icc (tk j) (tk (j + 1)), ∃ B, CC j B = true ∧ okSt B = true ∧ St.mem (αz z s) B
        := by
  intro j hj s hs
  have hx := (box_chain hc hz j hj.le).1
  have := (run_sound (αzD z) hh_pos hdOK 40 (tk_dom hj) (hcc.chunks j hj) hx).2 (by norm_num)
  rw [tk_succ] at this
  exact this s hs

lemma CC_base {j : ℕ} {B : St} (h : CC j B = true) : chkCurvBase B = true := by
  unfold CC at h; split_ifs at h
  · exact h
  · unfold chkCurvFar at h; simp only [Bool.and_eq_true] at h; exact h.1

lemma cr_mem {p q : ℂ} {P Q : P2} (hp : P2.mem p P) (hq : P2.mem q Q) : IV.mem (cr p q) (imcI P Q)
    := by
  rw [cr_eq]; exact IV.sub_mem (IV.mul_mem hp.1 hq.2) (IV.mul_mem hp.2 hq.1)

lemma hasDerivAt_cr2 {f g : ℝ → ℂ} {f' g' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g
    g' s) :
    HasDerivAt (fun u => cr (f u) (g u)) (cr f' (g s) + cr (f s) g') s := by
  have := (((hasDerivAt_re' hf).mul (hasDerivAt_im' hg)).sub ((hasDerivAt_im' hf).mul
      (hasDerivAt_re' hg)))
  refine (this.congr_deriv (by rw [cr_eq, cr_eq]; ring)).congr_of_eventuallyEq ?_
  filter_upwards with u
  simp only [Pi.sub_apply, Pi.mul_apply, cr_eq]

lemma lift_yz {z : Fin 4 → ℝ} {s : ℝ} (hs : s ∈ Icc 0 τ0) :
    lift (yz z) s = ((αz z s).1, (αz z s).2) := by
  unfold lift
  congr 1
  funext i
  exact deriv_yz (Icc_dom hs) i

theorem curvData (hc : Cert) (hcc : CCert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    CurvData τ0 (yz z) := by
  have hall : ∀ s ∈ Icc 0 τ0, ∃ B, chkCurvBase B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
    intro s hs
    obtain ⟨j, hj, hsj⟩ := cover hs
    obtain ⟨B, h1, h2, h3⟩ := curv_chain hc hcc hz j hj s hsj
    exact ⟨B, CC_base h1, h2, h3⟩
  have kap : ∀ s ∈ Icc 0 τ0, ∀ i, κ (lift (yz z) s) i = cr ((αz z s).2 i) (accel (αz z s).1 i) := by
    intro s hs i; rw [lift_yz hs]; rfl
  have vel : ∀ s ∈ Icc 0 τ0, ∀ i, (lift (yz z) s).2 i = (αz z s).2 i := by
    intro s hs i; rw [lift_yz hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s ∈ Icc 0 τ0 := ⟨hs.1.le, hs.2⟩
    rw [kap s hs']
    by_cases h2 : s ≤ tk 2
    · -- near the crossing: κ₀(0) = 0 and κ₀' = cr(v₀, j₀) < 0
      have hT : ∀ u ∈ Icc 0 s, u ∈ Icc 0 τ0 := fun u hu => ⟨hu.1, hu.2.trans hs.2⟩
      have hT2 : ∀ u ∈ Icc 0 s, u ∈ Icc 0 (tk 2) := fun u hu => ⟨hu.1, hu.2.trans h2⟩
      have hd : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => cr ((αz z u).2 0) (accel (αz z u).1 0))
          (cr (accel (αz z u).1 0) (accel (αz z u).1 0) + cr ((αz z u).2 0) (jerk (αz z u).1 (αz z
              u).2 0)) u := by
        intro u hu
        obtain ⟨B, -, hok, hm⟩ := near_box hc hz (hT2 u hu)
        have hv := dvel (αzD z) (Icc_dom (hT u hu)) 0
        rw [accelR_eq (okSt_Sep hm hok) (by norm_num)] at hv
        have ha := hasDerivAt_accel (γ := fun w => (αz z w).1) (dposv (αzD z) (Icc_dom (hT u hu)))
          (ne_of_box hm hok) 0
        exact hasDerivAt_cr2 hv ha
      obtain ⟨c, hc', e⟩ := mvt_Icc hs.1 hd
      have k0 : cr ((αz z 0).2 0) (accel (αz z 0).1 0) = 0 := by
        rw [αz0, accel_Xs, cr_zero_right]
      rw [k0, sub_zero] at e
      rw [e]
      have hcc' : c ∈ Icc 0 (tk 2) := hT2 c (Ioo_subset_Icc_self hc')
      obtain ⟨B, hn, hok, hm⟩ := near_box hc hz hcc'
      unfold chkNear at hn; simp only [Bool.and_eq_true] at hn
      have hv := P2.mem_sub' hn.1.2 hm.2.2.2.1
      have hj := P2.mem_sub' hn.2 (jrk_mem hm hok).1
      have hm2 := cr_mem hv hj
      have h0 := toR_lt VJ_neg
      rw [toR_zero] at h0
      have hself : cr (accel (αz z c).1 0) (accel (αz z c).1 0) = 0 := by rw [cr_eq]; ring
      rw [hself, zero_add]
      exact mul_neg_of_pos_of_neg (by linarith [hc'.1, hc'.2]) (lt_of_le_of_lt hm2.2 h0)
    · -- far: the box check for body 0
      push Not at h2
      obtain ⟨j, hj, hsj⟩ := cover hs'
      obtain ⟨B, h1, hok, hm⟩ := curv_chain hc hcc hz j hj s hsj
      have hj2 : ¬ j < 2 := fun h => by
        have := tk_mono (show j + 1 ≤ 2 by omega); linarith [hsj.2]
      unfold CC at h1; rw [ite_eq_right hj2] at h1
      unfold chkCurvFar at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have := cr_mem hm.2.2.2.1 (acc_mem hm hok).1
      have h0 := toR_lt h1.2
      rw [toR_zero] at h0
      exact lt_of_le_of_lt this.2 h0
  · intro s hs
    rw [kap s hs]
    obtain ⟨B, hb, hok, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := cr_mem hm.2.2.2.2.1 (acc_mem hm hok).2.1
    have h0 := toR_lt hb.1.1.1.1; rw [toR_zero] at h0
    exact lt_of_le_of_lt this.2 h0
  · intro s hs
    rw [kap s hs]
    obtain ⟨B, hb, hok, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := cr_mem hm.2.2.2.2.2 (acc_mem hm hok).2.2
    have h0 := toR_lt hb.1.1.1.2; rw [toR_zero] at h0
    exact lt_of_lt_of_le h0 this.1
  · intro s hs
    rw [vel s hs]
    obtain ⟨B, hb, -, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact lt_of_lt_of_le (toR_pos hb.1.1.2) hm.2.2.2.1.1.1
  · intro s hs
    rw [vel s hs]
    obtain ⟨B, hb, -, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have h0 := toR_lt hb.1.2; rw [toR_zero] at h0
    exact lt_of_le_of_lt hm.2.2.2.2.1.1.2 h0
  · intro s hs
    rw [vel s hs]
    obtain ⟨B, hb, -, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have h0 := toR_lt hb.2; rw [toR_zero] at h0
    exact lt_of_le_of_lt hm.2.2.2.2.2.2.2 h0

lemma X0v0_pos : 0 < X0.v0.y.lo := by decide +kernel

theorem fig8_convex_of_cert (hc : Cert) (hcc : CCert) :
    ∃ x T, IsFigureEight 3 x T ∧
      ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧ frontier K = x '' Set.Icc 0 (T / 2) := by
  obtain ⟨z, hz, hF⟩ := exists_zero hc
  obtain ⟨ε, hε, hsep⟩ := sep_nbhd hc hz
  have ha := arc hc hz hF hε hsep
  have hl := lobe hc hz
  refine ⟨_, _, figure_eight_of_arc ha hl, convex_of_arc ha hl (curvData hc hcc hz) ⟨?_, ?_⟩⟩
  · have := (curvData hc hcc hz).d0 0 ⟨le_rfl, τ0_pos.le⟩
    exact this
  · rw [lift_yz ⟨le_rfl, τ0_pos.le⟩, αz0]
    have hm := (X0_mem hz).2.2.2.1.2
    exact lt_of_lt_of_le (toR_pos X0v0_pos) hm.1

end Fig8C
