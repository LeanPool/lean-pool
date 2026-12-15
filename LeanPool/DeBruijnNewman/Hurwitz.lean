/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Defs
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-! # Real-rootedness of locally uniform limits -/

@[expose] public section

open Complex Filter Metric Set Topology

namespace DBN

/-- A locally uniform limit of entire functions is entire. -/
lemma differentiable_of_tendstoLocallyUniformly {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hlim : TendstoLocallyUniformly F f atTop) :
    Differentiable ℂ f := by
  have h := (tendstoLocallyUniformlyOn_univ.mpr hlim).differentiableOn
    (Eventually.of_forall fun n ↦ (hF n).differentiableOn) isOpen_univ
  exact differentiableOn_univ.mp h

/-- A locally uniform limit of entire functions with only real zeros has only real zeros
provided the limit is nonzero as a function. -/
theorem onlyRealZeros_of_tendstoLocallyUniformly {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hzeros : ∀ n, OnlyRealZeros (F n))
    (hlim : TendstoLocallyUniformly F f atTop) (hf0 : f ≠ 0) : OnlyRealZeros f := by
  intro z₀ hz₀
  by_contra him
  obtain ⟨n, z, hz, hn⟩ :=
    (TauCeti.hurwitz_eventually_exists_eq_zero (Ω := univ) isOpen_univ isPreconnected_univ
      (Eventually.of_forall fun n ↦ (hF n).differentiableOn)
      (tendstoLocallyUniformlyOn_univ.mpr hlim)
      (mem_univ z₀) hz₀ (fun h ↦ hf0 (funext fun z ↦ h z (mem_univ z))) (abs_pos.mpr him)).exists
  have hdist := abs_im_le_norm (z - z₀)
  rw [sub_im, hzeros n z hn, zero_sub, abs_neg, ← dist_eq_norm] at hdist
  exact (not_lt_of_ge hdist) (mem_ball.mp hz.2)

end DBN
