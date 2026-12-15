/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Convex.TangentAngle
public import LeanPool.FigureEight.Symmetry.Lobe
public import LeanPool.FigureEight.Symmetry.Shape
import LeanPool.FigureEight.Convex.Frontier
import LeanPool.FigureEight.Symmetry.Extension
import LeanPool.FigureEight.Symmetry.Transforms
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# Convex lobes for a figure-eight built from arc data: transport of curvature to the lobe

Convex lobes for a figure-eight built from arc data: transport of curvature to the lobe.
-/

@[expose] public section

open ComplexConjugate

open ComplexConjugate Set Filter Topology Fig8Cvx

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

/-- Curvature (cross product of velocity and acceleration) of body `i`. -/
noncomputable def κ (P : PS) (i : Fin 3) : ℝ := cr (P.2 i) (accel P.1 i)

lemma accel_c (q : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    accel (fun k => conj (q (σ k))) i = conj (accel q (σ i)) := by
  simpa only [accel_perm] using accel_conj (fun k => q (σ k)) i

lemma accel_nc (q : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    accel (fun k => -conj (q (σ k))) i = -conj (accel q (σ i)) := by
  simpa only [accel_c] using accel_neg (fun k => conj (q (σ k))) i

lemma κ_TA (P : PS) (i : Fin 3) : κ (TA P) i = -κ P (rot.symm i) := by
  unfold κ TA
  simp only
  rw [accel_nc]
  simp only [cr_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

lemma κ_TR (P : PS) (i : Fin 3) : κ (TR P) i = κ P (sw01 i) := by
  unfold κ TR
  simp only
  rw [accel_c]
  simp only [cr_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

lemma slit_nc (w : ℂ) : Complex.I * -conj w ∈ Complex.slitPlane ↔ Complex.I * w ∈ Complex.slitPlane
    := by
  simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> simpa using h

/-- curvature and tangent-direction data on the arc -/
structure CurvData (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop where
  c0 : ∀ s ∈ Ioc 0 τ, κ (lift y s) 0 < 0
  c1 : ∀ s ∈ Icc 0 τ, κ (lift y s) 1 < 0
  c2 : ∀ s ∈ Icc 0 τ, 0 < κ (lift y s) 2
  d0 : ∀ s ∈ Icc 0 τ, 0 < ((lift y s).2 0).re
  d1 : ∀ s ∈ Icc 0 τ, ((lift y s).2 1).re < 0
  d2 : ∀ s ∈ Icc 0 τ, ((lift y s).2 2).im < 0

lemma slit_of {w : ℂ} (h : w.re ≠ 0 ∨ w.im < 0) : Complex.I * w ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rcases h with h | h
  · right; simpa using h
  · left; simp; linarith

lemma lobe_curv_slit (h : ArcData τ ε y) (hc : CurvData τ y) {t : ℝ} (ht : t ∈ Icc 0 (6 * τ)) :
    (t ∈ Ioo 0 (6 * τ) → κ (lift (Qf τ y) t) 0 < 0) ∧
      Complex.I * (lift (Qf τ y) t).2 0 ∈ Complex.slitPlane := by
  have hτ := h.tau_pos
  rcases le_or_gt t τ with h1 | h1
  · rw [lift_Q_y h t ⟨ht.1, h1⟩]
    exact ⟨fun ht' => hc.c0 t ⟨ht'.1, h1⟩, slit_of (Or.inl (hc.d0 t ⟨ht.1, h1⟩).ne')⟩
  rcases le_or_gt t (2 * τ) with h2 | h2
  · have hs : 2 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    rw [lift_Q_lobe_reflected h hs, κ_TR]
    simp only [TR, sw01_0, slit_nc]
    exact ⟨fun _ => hc.c1 _ hs, slit_of (Or.inl (hc.d1 _ hs).ne)⟩
  rcases le_or_gt t (3 * τ) with h3 | h3
  · have hs : t - 2 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    rw [lift_Q_lobe_shifted h hs, κ_TA]
    simp only [TA, rots_0, slit_nc]
    exact ⟨fun _ => neg_lt_zero.mpr (hc.c2 _ hs), slit_of (Or.inr (hc.d2 _ hs))⟩
  rcases le_or_gt t (4 * τ) with h4 | h4
  · have hs : 4 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    rw [lift_Q_lobe_shifted_reflected h hs, κ_TA, κ_TR]
    simp only [TA, TR, rots_0, sw01_2, slit_nc]
    exact ⟨fun _ => neg_lt_zero.mpr (hc.c2 _ hs), slit_of (Or.inr (hc.d2 _ hs))⟩
  rcases le_or_gt t (5 * τ) with h5 | h5
  · have hs : t - 4 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    rw [lift_Q_lobe_twice_shifted h hs, κ_TA, κ_TA]
    simp only [TA, rots_0, rots_2, neg_neg, slit_nc]
    exact ⟨fun _ => hc.c1 _ hs, slit_of (Or.inl (hc.d1 _ hs).ne)⟩
  · have hs : 6 * τ - t ∈ Icc 0 τ := ⟨by linarith [ht.2], by linarith⟩
    rw [lift_Q_lobe_twice_shifted_reflected h hs, κ_TA, κ_TA, κ_TR]
    simp only [TA, TR, rots_0, rots_2, sw01_1, neg_neg, slit_nc]
    exact ⟨fun ht' => hc.c0 _ ⟨by linarith [ht'.2], by linarith⟩,
      slit_of (Or.inl (hc.d0 _ hs).ne')⟩

/-- **Convex lobes from arc data.** -/
theorem convex_of_arc (h : ArcData τ ε y) (hl : LobeData τ y) (hc : CurvData τ y)
    (hv0 : 0 < ((lift y 0).2 0).re ∧ 0 < ((lift y 0).2 0).im) :
    ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧
      frontier K = (fun t => Qf τ y t 0) '' Icc 0 (12 * τ / 2) := by
  have hτ := h.tau_pos
  have hF := figure_eight_of_arc h hl
  set x : ℝ → ℂ := fun t => Qf τ y t 0
  have hd : ∀ t, HasDerivAt x ((lift (Qf τ y) t).2 0) t := fun t =>
    (((Q_sol h t).2.1 0).differentiableAt (by norm_num)).hasDerivAt
  have hdv : ∀ t, HasDerivAt (fun t => (lift (Qf τ y) t).2 0) (accel (lift (Qf τ y) t).1 0) t := by
    intro t
    have := hasDerivAt_lift (Q_sol h t)
    exact hasDerivAt_pi.mp this.snd 0
  have h6 : 12 * τ / 2 = 6 * τ := by ring
  rw [h6]
  have v0 : (lift (Qf τ y) 0).2 0 = (lift y 0).2 0 := by rw [lift_Q_y h 0 ⟨le_rfl, hτ.le⟩]
  apply lobe_convex (v := fun t => (lift (Qf τ y) t).2 0) (a :=
      fun t => accel (lift (Qf τ y) t).1 0)
  refine ⟨by positivity, fun s _ => hd s, fun s _ => hdv s, hF.apply_zero, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · have := hF.apply_half; rwa [h6] at this
  · intro s hs; exact (lobe_point h hl hs).1
  · intro s hs; rw [cr_eq]; have := (lobe_point h hl hs).2
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at this
    have e : (lift (Qf τ y) s).1 0 = Qf τ y s 0 := rfl
    rw [e] at this
    simp only [x]; linarith
  · intro s hs; exact (lobe_curv_slit h hc hs).2
  · intro s hs; exact (lobe_curv_slit h hc (Ioo_subset_Icc_self hs)).1 hs
  · rw [v0]; exact hv0.1
  · rw [v0]; exact hv0.2
  · -- velocity at the half period
    have e : ∀ t, x (t + 6 * τ) = -conj (x t) := fun t => Q_add6 h t
    have d1 : HasDerivAt (fun t => x (t + 6 * τ)) ((lift (Qf τ y) (0 + 6 * τ)).2 0) 0 :=
      (hd (0 + 6 * τ)).comp_add_const 0 (6 * τ)
    have d2 : HasDerivAt (fun t => -conj (x t)) (-conj ((lift (Qf τ y) 0).2 0)) 0 :=
      (hd 0).star.neg
    have : (fun t => x (t + 6 * τ)) = fun t => -conj (x t) := funext e
    rw [this] at d1
    have := d1.unique d2
    simp only [zero_add] at this
    exact this

end Figure8
