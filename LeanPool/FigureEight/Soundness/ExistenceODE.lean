/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Regularized
import LeanPool.FigureEight.Soundness.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# ExistenceODE

(section `Exist` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Filter Topology

namespace Figure8

/-- regularized pair force -/
noncomputable def phiR (ρ : ℝ) (d : ℂ) : ℂ := d / (((max ‖d‖ ρ) ^ 3 : ℝ) : ℂ)

lemma phiR_eq {ρ : ℝ} {d : ℂ} (h : ρ ≤ ‖d‖) : phiR ρ d = d / ((‖d‖ ^ 3 : ℝ) : ℂ) := by
  simp [phiR, max_eq_left h]

lemma phiR_eq' {ρ : ℝ} {d : ℂ} (h : ‖d‖ ≤ ρ) : phiR ρ d = d / ((ρ ^ 3 : ℝ) : ℂ) := by
  simp [phiR, max_eq_right h]

lemma phiR_lip_in {ρ : ℝ} (hρ : 0 < ρ) {d e : ℂ} (hd : ‖d‖ ≤ ρ) (he : ‖e‖ ≤ ρ) :
    ‖phiR ρ d - phiR ρ e‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  rw [phiR_eq' hd, phiR_eq' he, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_eq_inv_mul]
  gcongr
  rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (pow_pos hρ 3)]

lemma phiR_lip_out {ρ : ℝ} (hρ : 0 < ρ) {d e : ℂ} (hd : ρ ≤ ‖d‖) (he : ρ ≤ ‖e‖) :
    ‖phiR ρ d - phiR ρ e‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  rw [phiR_eq hd, phiR_eq he]; exact Fig8.force_lip hρ hd he

lemma phiR_lip_mix {ρ : ℝ} (hρ : 0 < ρ) {d e : ℂ} (hd : ‖d‖ ≤ ρ) (he : ρ ≤ ‖e‖) :
    ‖phiR ρ d - phiR ρ e‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  set c : ℝ → ℂ := fun s => d + (s : ℂ) * (e - d)
  have hc : ContinuousOn (fun s => ‖c s‖) (Icc 0 1) := by
    apply Continuous.continuousOn; simp only [c]; fun_prop
  have h0 : c 0 = d := by simp [c]
  have h1 : c 1 = e := by simp [c]
  obtain ⟨s, hs, hcs⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ‖c s‖ = ρ := by
    have := intermediate_value_Icc (zero_le_one) hc
    have hm : ρ ∈ Icc ‖c 0‖ ‖c 1‖ := by rw [h0, h1]; exact ⟨hd, he⟩
    exact this hm
  have e1 : d - c s = -((s : ℂ) * (e - d)) := by simp [c]
  have e2 : c s - e = (((1 - s : ℝ)) : ℂ) * (d - e) := by simp [c]; ring
  have n1 : ‖d - c s‖ = s * ‖d - e‖ := by
    rw [e1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1,
      norm_sub_rev]
  have n2 : ‖c s - e‖ = (1 - s) * ‖d - e‖ := by
    rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
  calc ‖phiR ρ d - phiR ρ e‖ = ‖(phiR ρ d - phiR ρ (c s)) + (phiR ρ (c s) - phiR ρ e)‖ := by
        ring_nf
    _ ≤ ‖phiR ρ d - phiR ρ (c s)‖ + ‖phiR ρ (c s) - phiR ρ e‖ := norm_add_le _ _
    _ ≤ 2 / ρ ^ 3 * ‖d - c s‖ + 2 / ρ ^ 3 * ‖c s - e‖ :=
        add_le_add (phiR_lip_in hρ hd hcs.le) (phiR_lip_out hρ hcs.ge he)
    _ = 2 / ρ ^ 3 * ‖d - e‖ := by rw [n1, n2]; ring

lemma phiR_lip {ρ : ℝ} (hρ : 0 < ρ) (d e : ℂ) :
    ‖phiR ρ d - phiR ρ e‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  rcases le_total ‖d‖ ρ with hd | hd <;> rcases le_total ‖e‖ ρ with he | he
  · exact phiR_lip_in hρ hd he
  · exact phiR_lip_mix hρ hd he
  · rw [norm_sub_rev, norm_sub_rev d]; exact phiR_lip_mix hρ he hd
  · exact phiR_lip_out hρ hd he

lemma phiR_bound {ρ : ℝ} (hρ : 0 < ρ) (d : ℂ) : ‖phiR ρ d‖ ≤ 1 / ρ ^ 2 := by
  unfold phiR
  have hm : 0 < max ‖d‖ ρ := lt_max_of_lt_right hρ
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ‖d‖ ≤ max ‖d‖ ρ := le_max_left _ _
  have h2 : ρ ≤ max ‖d‖ ρ := le_max_right _ _
  calc ‖d‖ * ρ ^ 2 ≤ max ‖d‖ ρ * (max ‖d‖ ρ) ^ 2 := by gcongr
    _ = 1 * max ‖d‖ ρ ^ 3 := by ring

/-- regularized acceleration -/
noncomputable def accelR (ρ : ℝ) (q : Fin 3 → ℂ) (i : Fin 3) : ℂ := ∑ j, phiR ρ (q j - q i)

lemma accelR_eq {ρ : ℝ} {q : Fin 3 → ℂ} (h : Sep ρ q) (_hρ : 0 < ρ) : accelR ρ q = accel q := by
  funext i
  rw [accel_eq_sum]
  unfold accelR
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [phiR]
  · exact phiR_eq (h i j hij)

lemma accelR_lip {ρ : ℝ} (hρ : 0 < ρ) (q q' : Fin 3 → ℂ) :
    ‖accelR ρ q - accelR ρ q'‖ ≤ 12 / ρ ^ 3 * ‖q - q'‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply]
  unfold accelR
  rw [← Finset.sum_sub_distrib]
  have hb : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      ‖phiR ρ (q j - q i) - phiR ρ (q' j - q' i)‖ ≤ 4 / ρ ^ 3 * ‖q - q'‖ := by
    intro j _
    refine (phiR_lip hρ _ _).trans ?_
    have h1 : ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 * ‖q - q'‖ := by
      have e : (q j - q i) - (q' j - q' i) = (q - q') j - (q - q') i := by simp; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := norm_le_pi_norm (q - q') j
      have := norm_le_pi_norm (q - q') i
      linarith
    calc 2 / ρ ^ 3 * ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 / ρ ^ 3 * (2 * ‖q - q'‖) := by gcongr
      _ = 4 / ρ ^ 3 * ‖q - q'‖ := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hb).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; push_cast; ring

lemma accelR_bound {ρ : ℝ} (hρ : 0 < ρ) (q : Fin 3 → ℂ) : ‖accelR ρ q‖ ≤ 3 / ρ ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  unfold accelR
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => phiR_bound hρ (q j - q i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; push_cast; ring


/-- Positions and velocities of three bodies. -/
abbrev PS := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- regularized first-order field -/
noncomputable def FR (ρ : ℝ) (p : PS) : PS := (p.2, accelR ρ p.1)

lemma FR_lip {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (Real.toNNReal (max 1 (12 / ρ ^ 3))) (FR ρ) := by
  apply LipschitzWith.of_dist_le_mul
  intro p p'
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_of_le_left zero_le_one)]
  simp only [FR]
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 := accelR_lip hρ p.1 p'.1
  have hK : 0 ≤ max 1 (12 / ρ ^ 3) := le_max_of_le_left zero_le_one
  apply max_le
  · calc ‖p.2 - p'.2‖ ≤ max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ := le_max_right _ _
      _ ≤ max 1 (12 / ρ ^ 3) * max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ :=
        le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _)
  · calc ‖accelR ρ p.1 - accelR ρ p'.1‖ ≤ 12 / ρ ^ 3 * ‖p.1 - p'.1‖ := h1
      _ ≤ max 1 (12 / ρ ^ 3) * max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ :=
        mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hK

lemma FR_bound {ρ : ℝ} (hρ : 0 < ρ) (p : PS) : ‖FR ρ p‖ ≤ ‖p‖ + 3 / ρ ^ 2 := by
  simp only [FR]
  rw [Prod.norm_def]
  have h1 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have h2 := accelR_bound hρ p.1
  have h3 : 0 ≤ 3 / ρ ^ 2 := by positivity
  apply max_le <;> linarith [norm_nonneg p]

/-- global solution of the regularized system on `(-3/4, 3/4)` -/
theorem existsR {ρ : ℝ} (hρ : 0 < ρ) (x₀ : PS) :
    ∃ α : ℝ → PS, α 0 = x₀ ∧ ∀ t ∈ Ioo (-(3/4) : ℝ) (3/4), HasDerivAt α (FR ρ (α t)) t := by
  set A : ℝ := 3 * ‖x₀‖ + 9 / ρ ^ 2
  have hA : 0 ≤ A := by positivity
  set Lr : ℝ := ‖x₀‖ + A + 3 / ρ ^ 2
  have hL : 0 ≤ Lr := by positivity
  let t₀ : Icc (-(3/4) : ℝ) (3/4) := ⟨0, by norm_num, by norm_num⟩
  have hf : IsPicardLindelof (fun _ => FR ρ) t₀ x₀ ⟨A, hA⟩ 0 ⟨Lr, hL⟩
      (Real.toNNReal (max 1 (12 / ρ ^ 3))) := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      change ‖FR ρ x‖ ≤ Lr
      refine (FR_bound hρ x).trans ?_
      have : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      change ‖x - x₀‖ ≤ A at hx
      simp only [Lr]; linarith
    · exact (FR_lip hρ).lipschitzOnWith
    · change Lr * max ((3/4 : ℝ) - 0) (0 - -(3/4)) ≤ A - 0
      simp only [Lr, A]
      norm_num
      have : (9 : ℝ) / ρ ^ 2 = 3 * (3 / ρ ^ 2) := by ring
      linarith
  obtain ⟨α, h0, hd⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α, h0, fun t ht => ?_⟩
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma accelR_continuous {ρ : ℝ} (hρ : 0 < ρ) : Continuous (accelR ρ) :=
  (LipschitzWith.of_dist_le_mul fun q q' => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (accelR_lip hρ q q').trans (le_of_eq (by
      rw [Real.coe_toNNReal _ (by positivity)])) : LipschitzWith (Real.toNNReal (12 / ρ ^ 3))
          _).continuous

/-- a regularized solution is a true solution wherever the bodies are `ρ`-separated -/
theorem isSolAt_of_R {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} {α : ℝ → PS}
    (hα : ∀ t ∈ Ioo a b, HasDerivAt α (FR ρ (α t)) t) {t : ℝ} (ht : t ∈ Ioo a b)
    (hs : Sep ρ (α t).1) : IsSolAt (fun s => (α s).1) t := by
  set I := Ioo a b
  have hI : IsOpen I := isOpen_Ioo
  have hy : ∀ i, ∀ s ∈ I, HasDerivAt (fun s => (α s).1 i) ((α s).2 i) s := fun i s hs' =>
    (hasDerivAt_pi.mp (hα s hs').fst) i
  have hw : ∀ i, ∀ s ∈ I, HasDerivAt (fun s => (α s).2 i) (accelR ρ (α s).1 i) s := fun i s hs' =>
    (hasDerivAt_pi.mp (hα s hs').snd) i
  have hαc : ContinuousOn α I := fun s hs' => (hα s hs').continuousAt.continuousWithinAt
  have hg : ∀ i, ContinuousOn (fun s => accelR ρ (α s).1 i) I := fun i =>
    ((continuous_apply i).comp (accelR_continuous hρ)).comp_continuousOn
      (continuous_fst.comp_continuousOn hαc)
  have hw1 : ∀ i, ContDiffOn ℝ 1 (fun s => (α s).2 i) I := by
    intro i
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun s hs' => (hw i s hs').differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hg i).congr fun s hs' => (hw i s hs').deriv
  have hy2 : ∀ i, ContDiffOn ℝ 2 (fun s => (α s).1 i) I := by
    intro i
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun s hs' => (hy i s hs').differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (hw1 i).congr fun s hs' => (hy i s hs').deriv
  refine ⟨?_, fun i => (hy2 i).contDiffAt (hI.mem_nhds ht), fun i => ?_⟩
  · intro i j hij h
    have := hs i j hij
    simp only at h
    rw [h, sub_self, norm_zero] at this
    linarith
  · have he : deriv (fun s => (α s).1 i) =ᶠ[𝓝 t] fun s => (α s).2 i :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs' => (hy i s hs').deriv
    rw [he.deriv_eq, (hw i t ht).deriv, accelR_eq hs hρ]

end Figure8
