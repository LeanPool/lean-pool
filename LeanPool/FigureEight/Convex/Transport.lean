/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Convex.TangentAngle
public import LeanPool.FigureEight.Symmetry.Shape
import LeanPool.FigureEight.Convex.Frontier
import LeanPool.FigureEight.Symmetry.Extension
import LeanPool.FigureEight.Symmetry.Lobe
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

/-- Positions and velocities of three bodies. -/
abbrev St3 := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- curvature (cross product of velocity and acceleration) of body `i` -/
noncomputable def κ (P : St3) (i : Fin 3) : ℝ := cr (P.2 i) (accel P.1 i)

/-- shift by `2τ` -/
noncomputable def TA (P : St3) : St3 :=
  (fun k => -conj (P.1 (rot.symm k)), fun k => -conj (P.2 (rot.symm k)))
/-- reflection about `τ` -/
noncomputable def TR (P : St3) : St3 :=
  (fun k => conj (P.1 (sw01 k)), fun k => -conj (P.2 (sw01 k)))

lemma accel_c (q : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    accel (fun k => conj (q (σ k))) i = conj (accel q (σ i)) := by
  rw [accel_eq_sum, accel_eq_sum]
  have : ∀ j, (conj (q (σ j)) - conj (q (σ i))) / ((‖conj (q (σ j)) - conj (q (σ i))‖ ^ 3 : ℝ) : ℂ)
      =
      conj ((q (σ j) - q (σ i)) / ((‖q (σ j) - q (σ i)‖ ^ 3 : ℝ) : ℂ)) := by
    intro j; rw [← map_sub, Complex.norm_conj, map_div₀, Complex.conj_ofReal]
  simp_rw [this, ← map_sum]
  congr 1
  exact Equiv.sum_comp σ (fun j => (q j - q (σ i)) / ((‖q j - q (σ i)‖ ^ 3 : ℝ) : ℂ))

lemma accel_nc (q : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    accel (fun k => -conj (q (σ k))) i = -conj (accel q (σ i)) := by
  rw [accel_eq_sum, accel_eq_sum]
  have : ∀ j, (-conj (q (σ j)) - -conj (q (σ i))) / ((‖-conj (q (σ j)) - -conj (q (σ i))‖ ^ 3 : ℝ) :
      ℂ) =
      -conj ((q (σ j) - q (σ i)) / ((‖q (σ j) - q (σ i)‖ ^ 3 : ℝ) : ℂ)) := by
    intro j
    rw [show -conj (q (σ j)) - -conj (q (σ i)) = -conj (q (σ j) - q (σ i)) by rw [map_sub]; ring,
      norm_neg, Complex.norm_conj, neg_div, map_div₀, Complex.conj_ofReal]
  simp_rw [this, Finset.sum_neg_distrib, ← map_sum]
  congr 2
  exact Equiv.sum_comp σ (fun j => (q j - q (σ i)) / ((‖q j - q (σ i)‖ ^ 3 : ℝ) : ℂ))

lemma κ_TA (P : St3) (i : Fin 3) : κ (TA P) i = -κ P (rot.symm i) := by
  unfold κ TA
  simp only
  rw [accel_nc]
  simp only [cr_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

lemma κ_TR (P : St3) (i : Fin 3) : κ (TR P) i = κ P (sw01 i) := by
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
  have hy := lift_Q_y h
  have hr : ∀ s ∈ Icc 0 τ, lift (Qf τ y) (2 * τ - s) = TR (lift y s) := lift_Q_refl h
  have hadd : ∀ t, lift (Qf τ y) (t + 2 * τ) = TA (lift (Qf τ y) t) := lift_Q_add h
  have vTA : ∀ P : St3, (TA P).2 0 = -conj (P.2 2) := fun P => rfl
  have vTR : ∀ P : St3, (TR P).2 0 = -conj (P.2 1) := fun P => rfl
  have vTA2 : ∀ P : St3, (TA P).2 2 = -conj (P.2 1) := fun P => rfl
  have vTA1 : ∀ P : St3, (TA P).2 1 = -conj (P.2 0) := fun P => rfl
  have vTR2 : ∀ P : St3, (TR P).2 2 = -conj (P.2 2) := fun P => rfl
  have vTR1 : ∀ P : St3, (TR P).2 1 = -conj (P.2 0) := fun P => rfl
  rcases le_or_gt t τ with h1 | h1
  · rw [hy t ⟨ht.1, h1⟩]
    exact ⟨fun ht' => hc.c0 t ⟨ht'.1, h1⟩, slit_of (Or.inl (hc.d0 t ⟨ht.1, h1⟩).ne')⟩
  rcases le_or_gt t (2 * τ) with h2 | h2
  · have hs : 2 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hr _ hs
    rw [show 2 * τ - (2 * τ - t) = t by ring] at e
    rw [e, κ_TR, vTR, slit_nc]
    exact ⟨fun _ => hc.c1 _ hs, slit_of (Or.inl (hc.d1 _ hs).ne)⟩
  rcases le_or_gt t (3 * τ) with h3 | h3
  · have hs : t - 2 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (t - 2 * τ)
    rw [sub_add_cancel] at e
    rw [e, hy _ hs, κ_TA, vTA, slit_nc]
    exact ⟨fun _ => by simp only [rots_0]; linarith [hc.c2 _ hs], slit_of (Or.inr (hc.d2 _ hs))⟩
  rcases le_or_gt t (4 * τ) with h4 | h4
  · have hs : 4 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (2 * τ - (4 * τ - t))
    rw [show 2 * τ - (4 * τ - t) + 2 * τ = t by ring] at e
    rw [e, hr _ hs, κ_TA, κ_TR, vTA, vTR2, slit_nc, slit_nc]
    exact ⟨fun _ => by simp only [rots_0, sw01_2]; linarith [hc.c2 _ hs],
        slit_of (Or.inr (hc.d2 _ hs))⟩
  rcases le_or_gt t (5 * τ) with h5 | h5
  · have hs : t - 4 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (t - 4 * τ + 2 * τ)
    rw [show t - 4 * τ + 2 * τ + 2 * τ = t by ring, hadd (t - 4 * τ), hy _ hs] at e
    rw [e, κ_TA, κ_TA, vTA, vTA2, slit_nc, slit_nc]
    exact ⟨fun _ => by simp only [rots_0, rots_2, neg_neg]; exact hc.c1 _ hs,
      slit_of (Or.inl (hc.d1 _ hs).ne)⟩
  · have hs' : 6 * τ - t ∈ Icc 0 τ := ⟨by linarith [ht.2], by linarith⟩
    have e := hadd (2 * τ - (6 * τ - t) + 2 * τ)
    rw [show 2 * τ - (6 * τ - t) + 2 * τ + 2 * τ = t by ring, hadd (2 * τ - (6 * τ - t)),
      hr _ hs'] at e
    rw [e, κ_TA, κ_TA, κ_TR, vTA, vTA2, vTR1, slit_nc, slit_nc, slit_nc]
    refine ⟨fun ht' => ?_, slit_of (Or.inl (hc.d0 _ hs').ne')⟩
    simp only [rots_0, rots_2, sw01_1, neg_neg]
    exact hc.c0 _ ⟨by linarith [ht'.2], by linarith⟩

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
