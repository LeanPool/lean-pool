/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Symmetry.Arc
import LeanPool.FigureEight.Symmetry.Extension
import LeanPool.FigureEight.Symmetry.Lobe
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Shape

(section `Shape` of the figure-eight soundness proof)
-/

@[expose] public section

open ComplexConjugate


open ComplexConjugate Set Filter Topology

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

/-- sign conditions on the fundamental arc that force the right lobe -/
structure LobeData (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop where
  s0 : ∀ s ∈ Ioc 0 τ, 0 < (y s 0).re
  s1 : ∀ s ∈ Icc 0 τ, 0 < (y s 1).re
  s2 : ∀ s ∈ Icc 0 τ, (y s 2).re < 0
  a0 : ∀ s ∈ Ioc 0 τ, (conj (y s 0) * deriv (fun u => y u 0) s).im < 0
  a1 : ∀ s ∈ Icc 0 τ, (conj (y s 1) * deriv (fun u => y u 1) s).im < 0
  a2 : ∀ s ∈ Icc 0 τ, 0 < (conj (y s 2) * deriv (fun u => y u 2) s).im

lemma lobe_point (h : ArcData τ ε y) (hl : LobeData τ y) {t : ℝ} (ht : t ∈ Ioo 0 (6 * τ)) :
    0 < ((lift (Qf τ y) t).1 0).re ∧ (conj ((lift (Qf τ y) t).1 0) * (lift (Qf τ y) t).2 0).im < 0
        := by
  have hτ := h.tau_pos
  have hy := lift_Q_y h
  have hr := lift_Q_refl h
  have hadd := lift_Q_add h
  -- shorthand for y-data
  have ly : ∀ s k, (lift y s).1 k = y s k := fun _ _ => rfl
  have ly' : ∀ s k, (lift y s).2 k = deriv (fun u => y u k) s := fun _ _ => rfl
  rcases le_or_gt t τ with h1 | h1
  · -- (0, τ]
    rw [hy t ⟨ht.1.le, h1⟩, ly, ly']
    exact ⟨hl.s0 t ⟨ht.1, h1⟩, hl.a0 t ⟨ht.1, h1⟩⟩
  rcases le_or_gt t (2 * τ) with h2 | h2
  · -- [τ, 2τ]
    have hs : 2 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hr _ hs
    rw [show 2 * τ - (2 * τ - t) = t by ring] at e
    rw [e]
    simp only [ly, ly', sw01_0]
    have a := hl.s1 _ hs
    have b := hl.a1 _ hs
    refine ⟨by simpa using a, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
        Complex.neg_im] at b ⊢
    linarith
  rcases le_or_gt t (3 * τ) with h3 | h3
  · -- [2τ, 3τ]: t = s + 2τ
    have hs : t - 2 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (t - 2 * τ)
    rw [sub_add_cancel] at e
    rw [e, hy _ hs]
    simp only [ly, ly', rots_0]
    have a := hl.s2 _ hs
    have b := hl.a2 _ hs
    refine ⟨by simp; linarith, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
        Complex.neg_im] at b ⊢
    linarith
  rcases le_or_gt t (4 * τ) with h4 | h4
  · -- [3τ, 4τ]: t = (2τ - s) + 2τ
    have hs : 4 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (2 * τ - (4 * τ - t))
    rw [show 2 * τ - (4 * τ - t) + 2 * τ = t by ring] at e
    rw [e, hr _ hs]
    simp only [ly, ly', rots_0, sw01_2]
    have a := hl.s2 _ hs
    have b := hl.a2 _ hs
    refine ⟨by simp; linarith, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
        Complex.neg_im] at b ⊢
    linarith
  rcases le_or_gt t (5 * τ) with h5 | h5
  · -- [4τ, 5τ]: t = (s + 2τ) + 2τ
    have hs : t - 4 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (t - 4 * τ + 2 * τ)
    rw [show t - 4 * τ + 2 * τ + 2 * τ = t by ring, hadd (t - 4 * τ), hy _ hs] at e
    rw [e]
    simp only [ly, ly', rots_0, rots_2]
    have a := hl.s1 _ hs
    have b := hl.a1 _ hs
    refine ⟨by simpa using a, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      neg_neg] at b ⊢
    linarith
  · -- (5τ, 6τ): t = ((2τ - s) + 2τ) + 2τ
    have hs : 6 * τ - t ∈ Ioc 0 τ := ⟨by linarith [ht.2], by linarith⟩
    have hs' : 6 * τ - t ∈ Icc 0 τ := ⟨hs.1.le, hs.2⟩
    have e := hadd (2 * τ - (6 * τ - t) + 2 * τ)
    rw [show 2 * τ - (6 * τ - t) + 2 * τ + 2 * τ = t by ring, hadd (2 * τ - (6 * τ - t)),
      hr _ hs'] at e
    rw [e]
    simp only [ly, ly', rots_0, rots_2, sw01_1]
    have a := hl.s0 _ hs
    have b := hl.a0 _ hs
    refine ⟨by simpa using a, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      neg_neg] at b ⊢
    linarith

end Figure8

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

lemma injOn_of_angle {x : ℝ → ℂ} {a b : ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt x (deriv x t) t)
    (hre : ∀ t ∈ Ioo a b, 0 < (x t).re)
    (hang : ∀ t ∈ Ioo a b, (conj (x t) * deriv x t).im < 0) : InjOn x (Ioo a b) := by
  set σ : ℝ → ℝ := fun t => (x t).im / (x t).re
  have hσ : ∀ t ∈ Ioo a b, HasDerivAt σ
      (((deriv x t).im * (x t).re - (x t).im * (deriv x t).re) / (x t).re ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => (x t).re) (deriv x t).re t := by
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht) :)
    have h2 : HasDerivAt (fun t => (x t).im) (deriv x t).im t := by
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht) :)
    exact h2.div h1 (hre t ht).ne'
  have hanti : StrictAntiOn σ (Ioo a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo a b)
    · exact fun t ht => (hσ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hσ t ht).deriv]
      have := hang t ht
      have hr := hre t ht
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at this
      apply div_neg_of_neg_of_pos _ (by positivity)
      linarith
  intro s hs t ht hst
  apply hanti.injOn hs ht
  simp only [σ, hst]

theorem figure_eight_of_arc (h : ArcData τ ε y) (hl : LobeData τ y) :
    IsFigureEight 3 (fun t => Qf τ y t 0) (12 * τ) := by
  have hτ := h.tau_pos
  have hd : ∀ t, HasDerivAt (fun t => Qf τ y t 0) ((lift (Qf τ y) t).2 0) t := fun t =>
    (((Q_sol h t).2.1 0).differentiableAt (by norm_num)).hasDerivAt
  have hderiv : ∀ t, deriv (fun t => Qf τ y t 0) t = (lift (Qf τ y) t).2 0 := fun t => rfl
  refine ⟨by positivity, fun t => Q_add12 h t, Q_isSolution h, fun t => Q_odd h t, fun t => ?_,
    fun t ht => ?_, ?_⟩
  · rw [show t + 12 * τ / 2 = t + 6 * τ by ring]; exact Q_add6 h t
  · rw [show 12 * τ / 2 = 6 * τ by ring] at ht
    exact (lobe_point h hl ht).1
  · rw [show 12 * τ / 2 = 6 * τ by ring]
    apply injOn_of_angle (fun t _ => by rw [hderiv]; exact hd t)
    · exact fun t ht => (lobe_point h hl ht).1
    · intro t ht; rw [hderiv]; exact (lobe_point h hl ht).2

end Figure8
