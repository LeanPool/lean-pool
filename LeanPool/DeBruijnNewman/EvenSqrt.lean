/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Lemma

/-!
# Even entire functions as functions of `z²`

An even entire function is `g(z²)` with `g` entire: `g(w) = f(√w)`.

Away from `0`, `g` is differentiable because `g(w) = f(√w) = f(i √(−w))` (the two square roots
differ by a sign and `f` is even), and `√` is differentiable on the slit plane; at `0`, `g` is
continuous, and the removable singularity theorem concludes.
-/

@[expose] public section

open Complex Set Filter Topology

noncomputable section

namespace DBN

lemma sqrt_sq_eq (w : ℂ) : (Complex.sqrt w) ^ 2 = w := by
  simp [Complex.sqrt]

lemma even_apply_of_sq_eq {f : ℂ → ℂ} (heven : ∀ z, f (-z) = f z) {a b : ℂ} (h : a ^ 2 = b ^ 2) :
    f a = f b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · rw [h]
  · rw [h, heven]

/-- The function `g(w) = f(√w)`. -/
def sqrtComp (f : ℂ → ℂ) (w : ℂ) : ℂ := f (Complex.sqrt w)

lemma sqrtComp_sq {f : ℂ → ℂ} (heven : ∀ z, f (-z) = f z) (z : ℂ) : sqrtComp f (z ^ 2) = f z :=
  even_apply_of_sq_eq heven (sqrt_sq_eq _)

lemma sqrtComp_eq_neg {f : ℂ → ℂ} (heven : ∀ z, f (-z) = f z) (w : ℂ) :
    sqrtComp f w = f (I * Complex.sqrt (-w)) := by
  apply even_apply_of_sq_eq heven
  rw [sqrt_sq_eq, mul_pow, sqrt_sq_eq, I_sq]
  ring

theorem differentiable_sqrtComp {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heven : ∀ z, f (-z) = f z) : Differentiable ℂ (sqrtComp f) := by
  have hpunct : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (sqrtComp f) w := by
    intro w hw
    by_cases hs : w ∈ slitPlane
    · exact (hf _).comp w (differentiableAt_sqrt hs)
    · -- `w` lies on the negative real half-axis: use `i √(−w)`.
      have hs' : -w ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        push Not at hs
        rcases hs with ⟨hre, him⟩
        left
        rw [neg_re]
        have : w.re ≠ 0 := by
          intro h0
          exact hw (Complex.ext h0 (by simpa using him))
        have : w.re < 0 := lt_of_le_of_ne hre this
        linarith
      have heq : sqrtComp f = fun v ↦ f (I * Complex.sqrt (-v)) :=
        funext (sqrtComp_eq_neg heven)
      rw [heq]
      have h1 : DifferentiableAt ℂ (fun v : ℂ ↦ Complex.sqrt (-v)) w :=
        (differentiableAt_sqrt hs').comp w differentiableAt_id.neg
      exact (hf _).comp w ((differentiableAt_const I).mul h1)
  have hcont : ContinuousAt (sqrtComp f) 0 :=
    (hf.continuous.continuousAt).comp (continuousAt_sqrt (by simp))
  have hd := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (s := univ) (c := 0) univ_mem).mp
    ⟨fun w hw ↦ (hpunct w hw.2).differentiableWithinAt, hcont⟩
  exact differentiableOn_univ.mp hd

/-- **Ready-to-use form:** every even entire function is `g(z²)` with `g` entire. -/
theorem exists_entire_comp_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heven : ∀ z, f (-z) = f z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, g (z ^ 2) = f z :=
  ⟨sqrtComp f, differentiable_sqrtComp hf heven, sqrtComp_sq heven⟩

end DBN
