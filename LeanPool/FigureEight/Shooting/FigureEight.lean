/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Shooting.Map
public import LeanPool.FigureEight.Symmetry.Shape
import LeanPool.FigureEight.Shooting.CenterOfMass
import LeanPool.FigureEight.Shooting.Zero
import LeanPool.FigureEight.Soundness.NearCrossing
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# FigureEight

(section `Main6` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate Set Figure8 Metric

namespace Fig8C

/-- The regularized solution with parameter `z`. -/
noncomputable def yz (z : Fin 4 → ℝ) : ℝ → Fin 3 → ℂ := fun s => (αz z s).1

lemma Icc_dom {s : ℝ} (hs : s ∈ Icc 0 τ0) : s ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) :=
  ⟨by linarith [hs.1], by linarith [hs.2, τ0_lt]⟩

lemma deriv_yz {z : Fin 4 → ℝ} {s : ℝ} (hs : s ∈ Ioo (-(3 / 4) : ℝ) (3 / 4)) (i : Fin 3) :
    deriv (fun u => yz z u i) s = (αz z s).2 i :=
  (dpos (αzD z) hs i).deriv

lemma tk_zero : tk 0 = 0 := by simp [tk]

lemma tk_mono {j k : ℕ} (h : j ≤ k) : tk j ≤ tk k := by
  unfold tk
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  nlinarith [hh_pos]

lemma cover {s : ℝ} (hs : s ∈ Icc 0 τ0) : ∃ j < 10, s ∈ Icc (tk j) (tk (j + 1)) := by
  have hc : 0 < 40 * hh := by have := hh_pos; positivity
  set n := ⌊s / (40 * hh)⌋₊ with hn
  have h1 : (n : ℝ) ≤ s / (40 * hh) := Nat.floor_le (div_nonneg hs.1 hc.le)
  have h2 : s / (40 * hh) < n + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hc] at h1
  rw [div_lt_iff₀ hc] at h2
  refine ⟨min n 9, by omega, ?_, ?_⟩
  · unfold tk
    have : ((min n 9 : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_left _ _
    nlinarith [hh_pos]
  · rcases le_total n 9 with h | h
    · rw [min_eq_left h]; unfold tk; push_cast; nlinarith
    · rw [min_eq_right h]; change s ≤ tk 10; rw [tk10]; exact hs.2

lemma CH_all {j : ℕ} {B : St} (h : CH j B = true) : allChk B = true := by
  unfold CH at h
  split_ifs at h
  · unfold chkNear at h; simp only [Bool.and_eq_true] at h; exact h.1.1
  · unfold chkFar at h; simp only [Bool.and_eq_true] at h; exact h.1.1

lemma box_at (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) {s : ℝ} (hs : s ∈ Icc 0 τ0) :
    ∃ B, allChk B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
  obtain ⟨j, hj, hsj⟩ := cover hs
  obtain ⟨B, h1, h2, h3⟩ := (box_chain hc hz 10 le_rfl).2 j hj s hsj
  exact ⟨B, CH_all h1, h2, h3⟩

lemma near_box (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) {s : ℝ}
    (hs : s ∈ Icc 0 (tk 2)) : ∃ B, chkNear B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
  have hb := (box_chain hc hz 10 le_rfl).2
  rcases le_total s (tk 1) with h | h
  · obtain ⟨B, h1, h2, h3⟩ := hb 0 (by norm_num) s ⟨by rw [tk_zero]; exact hs.1, h⟩
    exact ⟨B, h1, h2, h3⟩
  · obtain ⟨B, h1, h2, h3⟩ := hb 1 (by norm_num) s ⟨h, hs.2⟩
    exact ⟨B, h1, h2, h3⟩

lemma far_box (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) {s : ℝ}
    (hs : s ∈ Icc 0 τ0) (h2 : tk 2 < s) : ∃ B, chkFar B = true ∧ okSt B = true ∧ St.mem (αz z s) B
        := by
  obtain ⟨j, hj, hsj⟩ := cover hs
  obtain ⟨B, h1, h3, h4⟩ := (box_chain hc hz 10 le_rfl).2 j hj s hsj
  have hj2 : ¬ j < 2 := fun h => by
    have := tk_mono (show j + 1 ≤ 2 by omega); linarith [hsj.2]
  refine ⟨B, ?_, h3, h4⟩
  unfold CH at h1; rw [ite_eq_right hj2] at h1; exact h1

/-! ### separation on a neighbourhood of `[0, τ0]` -/

/-- The smallest mutual distance in a configuration. -/
noncomputable def gmin (x : PS) : ℝ :=
  min (min ‖x.1 1 - x.1 0‖ ‖x.1 2 - x.1 0‖) ‖x.1 2 - x.1 1‖

lemma sep_of_gmin {x : PS} (h : 1 / 2 < gmin x) : Sep (1 / 2) x.1 := by
  unfold gmin at h
  simp only [lt_min_iff] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> first
    | linarith
    | (rw [norm_sub_rev]; linarith)

lemma gmin_of_sep {x : PS} (h : ∀ i j, i ≠ j → 1 / 2 < ‖x.1 j - x.1 i‖) : 1 / 2 < gmin x := by
  unfold gmin
  simp only [lt_min_iff]
  exact ⟨⟨h 0 1 (by decide), h 0 2 (by decide)⟩, h 1 2 (by decide)⟩

lemma sep_nbhd (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) (τ0 + ε), t ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) ∧ Sep (1 / 2) (αz z t).1 := by
  have hcont : ContinuousOn (αz z) (Ioo (-(3 / 4) : ℝ) (3 / 4)) := fun t ht =>
    (αzD z t ht).continuousAt.continuousWithinAt
  have hg : Continuous gmin := by unfold gmin; fun_prop
  have hU : IsOpen (Ioo (-(3 / 4) : ℝ) (3 / 4) ∩ (gmin ∘ αz z) ⁻¹' Ioi (1 / 2)) :=
    (hg.comp_continuousOn hcont).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hsub : Icc 0 τ0 ⊆ Ioo (-(3 / 4) : ℝ) (3 / 4) ∩ (gmin ∘ αz z) ⁻¹' Ioi (1 / 2) := by
    intro s hs
    obtain ⟨B, -, hok, hm⟩ := box_at hc hz hs
    exact ⟨Icc_dom hs, gmin_of_sep (okSt_sep hm hok)⟩
  obtain ⟨δ, hδ, hth⟩ := isCompact_Icc.exists_thickening_subset_open hU hsub
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have : t ∈ thickening δ (Icc 0 τ0) := by
    rw [Metric.mem_thickening_iff]
    by_cases h1 : t ≤ 0
    · exact ⟨0, ⟨le_rfl, τ0_pos.le⟩,
        by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [ht.1]⟩
    by_cases h2 : τ0 ≤ t
    · exact ⟨τ0, ⟨τ0_pos.le, le_rfl⟩,
        by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [ht.2]⟩
    · exact ⟨t, ⟨by linarith, by linarith⟩, by simpa using hδ⟩
  obtain ⟨h1, h2⟩ := hth this
  exact ⟨h1, sep_of_gmin h2⟩

/-! ### the arc data -/

lemma Fz_eqs {z : Fin 4 → ℝ} (hF : Fz z = 0) :
    ((αz z τ0).1 0 - (αz z τ0).1 1).re = 0 ∧ ((αz z τ0).1 0 + (αz z τ0).1 1).im = 0 ∧
    ((αz z τ0).2 0 + (αz z τ0).2 1).re = 0 ∧ ((αz z τ0).2 0 - (αz z τ0).2 1).im = 0 := by
  have e0 := congrFun hF 0
  have e1 := congrFun hF 1
  have e2 := congrFun hF 2
  have e3 := congrFun hF 3
  simp only [Fz, Gs] at e0 e1 e2 e3
  exact ⟨e0, e1, e2, e3⟩

theorem arc (_hc : Cert) {z : Fin 4 → ℝ} (_hz : z ∈ closedBall zc rr) (hF : Fz z = 0) {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ t ∈ Ioo (-ε) (τ0 + ε), t ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) ∧ Sep (1 / 2) (αz z
        t).1) :
    ArcData τ0 ε (yz z) := by
  have hτ : τ0 ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) := Icc_dom ⟨τ0_pos.le, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) := by norm_num
  obtain ⟨a, b, c, d⟩ := Fz_eqs hF
  obtain ⟨cq, cv⟩ := com_zero z (t := τ0) ⟨τ0_pos, τ0_lt⟩
  rw [Fin.sum_univ_three] at cq cv
  have cqi := congrArg Complex.im cq
  have cvr := congrArg Complex.re cv
  simp only [Complex.add_im, Complex.add_re, Complex.zero_im, Complex.zero_re] at cqi cvr
  simp only [Complex.sub_re, Complex.add_im, Complex.add_re, Complex.sub_im] at a b c d
  refine ⟨τ0_pos, hε, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hd, hs⟩ := hsep t ht
    exact isSolAt_of_R (by norm_num) (αzD z) hd hs
  · simp [yz, αz0, Xs]
  · simp [yz, αz0, Xs]
  · rw [deriv_yz h0, deriv_yz h0, αz0]; rfl
  · simp only [yz]
    apply Complex.ext <;> simp <;> linarith
  · simp only [yz]
    apply Complex.ext
    · simp
    · simp
      linarith
  · rw [deriv_yz hτ, deriv_yz hτ]
    apply Complex.ext <;> simp <;> linarith
  · rw [deriv_yz hτ]
    apply Complex.ext
    · simp
      linarith
    · simp

/-! ### the lobe data -/

lemma imc_mem {q v : ℂ} {Q V : P2} (hq : P2.mem q Q) (hv : P2.mem v V) :
    IV.mem (conj q * v).im (imcI Q V) := by
  rw [imc_eq]; exact IV.sub_mem (IV.mul_mem hq.1 hv.2) (IV.mul_mem hq.2 hv.1)

lemma IV.mem_sub' {x : ℝ} {a b : IV} (h : a.sub' b = true) (hx : IV.mem x a) : IV.mem x b := by
  unfold IV.sub' at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(toR_le h.1).trans hx.1, hx.2.trans (toR_le h.2)⟩

lemma P2.mem_sub' {x : ℂ} {a b : P2} (h : a.sub' b = true) (hx : P2.mem x a) : P2.mem x b := by
  unfold P2.sub' at h; simp only [Bool.and_eq_true] at h
  exact ⟨IV.mem_sub' h.1 hx.1, IV.mem_sub' h.2 hx.2⟩

lemma Vlit_pos : 0 < Vlit.x.lo := by decide
lemma VJ_neg : (imcI Vlit Jlit).hi < 0 := by decide +kernel

lemma accel_Xs (z : Fin 4 → ℝ) : accel (Xs z).1 0 = 0 := by
  rw [accel_0]
  simp only [Xs]
  simp [norm_neg]
  ring

lemma ne_of_box {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    ∀ i j, i ≠ j → x.1 i ≠ x.1 j := fun i j hij e => by
  have := okSt_sep hx h i j hij
  rw [e, sub_self, norm_zero] at this; norm_num at this

theorem lobe (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) : LobeData τ0 (yz z) := by
  -- near-zero part for body 0
  have hnear : ∀ t ∈ Ioc 0 (tk 2), 0 < ((αz z t).1 0).re ∧
      (conj ((αz z t).1 0) * (αz z t).2 0).im < 0 := by
    have hT : ∀ s ∈ Icc 0 (tk 2), s ∈ Icc 0 τ0 := fun s hs =>
      ⟨hs.1, hs.2.trans (by rw [← tk10]; exact tk_mono (by norm_num))⟩
    apply near_zero (q := fun s => (αz z s).1 0) (v := fun s => (αz z s).2 0)
      (a := fun s => accel (αz z s).1 0) (j := fun s => jerk (αz z s).1 (αz z s).2 0)
    · intro s hs; exact dpos (αzD z) (Icc_dom (hT s hs)) 0
    · intro s hs
      obtain ⟨B, -, hok, hm⟩ := near_box hc hz hs
      have := dvel (αzD z) (Icc_dom (hT s hs)) 0
      rwa [accelR_eq (okSt_Sep hm hok) (by norm_num)] at this
    · intro s hs
      obtain ⟨B, -, hok, hm⟩ := near_box hc hz hs
      exact hasDerivAt_accel (γ := fun u => (αz z u).1) (dposv (αzD z) (Icc_dom (hT s hs)))
        (ne_of_box hm hok) 0
    · simp [αz0, Xs]
    · simp only [αz0]; exact accel_Xs z
    · intro s hs
      obtain ⟨B, hn, -, hm⟩ := near_box hc hz hs
      unfold chkNear at hn; simp only [Bool.and_eq_true] at hn
      have := (P2.mem_sub' hn.1.2 hm.2.2.2.1).1
      exact lt_of_lt_of_le (toR_pos Vlit_pos) this.1
    · intro s hs u hu
      obtain ⟨B, hn, -, hm⟩ := near_box hc hz hs
      obtain ⟨B', hn', hok', hm'⟩ := near_box hc hz hu
      unfold chkNear at hn hn'; simp only [Bool.and_eq_true] at hn hn'
      have hv := P2.mem_sub' hn.1.2 hm.2.2.2.1
      have hj := P2.mem_sub' hn'.2 (jrk_mem hm' hok').1
      have : IV.mem _ (imcI Vlit Jlit) := IV.sub_mem (IV.mul_mem hv.1 hj.2) (IV.mul_mem hv.2 hj.1)
      have h0 := toR_lt VJ_neg
      rw [toR_zero] at h0
      exact lt_of_le_of_lt this.2 h0
  have hT0 : ∀ s ∈ Ioc 0 τ0, s ∈ Icc 0 τ0 := fun s hs => ⟨hs.1.le, hs.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases h2 : s ≤ tk 2
    · exact (hnear s ⟨hs.1, h2⟩).1
    · obtain ⟨B, hf, -, hm⟩ := far_box hc hz (hT0 s hs) (not_le.mp h2)
      unfold chkFar at hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact lt_of_lt_of_le (toR_pos hf.1.2) hm.1.1.1
  · intro s hs
    obtain ⟨B, ha, -, hm⟩ := box_at hc hz hs
    unfold allChk at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact lt_of_lt_of_le (toR_pos ha.1.1.1) hm.2.1.1.1
  · intro s hs
    obtain ⟨B, ha, -, hm⟩ := box_at hc hz hs
    unfold allChk at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact lt_of_le_of_lt hm.2.2.1.1.2 (by have := toR_lt ha.1.1.2; simpa [toR] using this)
  · intro s hs
    rw [deriv_yz (Icc_dom (hT0 s hs))]
    by_cases h2 : s ≤ tk 2
    · exact (hnear s ⟨hs.1, h2⟩).2
    · obtain ⟨B, hf, -, hm⟩ := far_box hc hz (hT0 s hs) (not_le.mp h2)
      unfold chkFar at hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact lt_of_le_of_lt (imc_mem hm.1 hm.2.2.2.1).2
          (by have := toR_lt hf.2; simpa [toR] using this)
  · intro s hs
    rw [deriv_yz (Icc_dom hs)]
    obtain ⟨B, ha, -, hm⟩ := box_at hc hz hs
    unfold allChk at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact lt_of_le_of_lt (imc_mem hm.2.1 hm.2.2.2.2.1).2
      (by have := toR_lt ha.1.2; simpa [toR] using this)
  · intro s hs
    rw [deriv_yz (Icc_dom hs)]
    obtain ⟨B, ha, -, hm⟩ := box_at hc hz hs
    unfold allChk at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact lt_of_lt_of_le (toR_pos ha.2) (imc_mem hm.2.2.1 hm.2.2.2.2.2).1

theorem fig8_of_cert (hc : Cert) : ∃ x T, IsFigureEight 3 x T := by
  obtain ⟨z, hz, hF⟩ := exists_zero hc
  obtain ⟨ε, hε, hsep⟩ := sep_nbhd hc hz
  exact ⟨_, _, figure_eight_of_arc (arc hc hz hF hε hsep) (lobe hc hz)⟩

end Fig8C
