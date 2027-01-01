/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import LeanPool.LiYau.Form.Product
public import LeanPool.LiYau.Form.Approx

/-! # Time translations and a quadratic bound for normalized averaging -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.FormData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → F}

omit [NormedSpace ℝ F] in
lemma norm_integral_sq {g : Lp F 2 (volume : Measure ℝ)} (h : ⇑g =ᵐ[volume] f) :
    (∫ t, ‖f t‖^2) = ‖g‖^2 := by
  have hn := (Lp.memLp g).norm
  have he : ⇑(hn.toLp _) =ᵐ[volume] (fun t => ‖f t‖) :=
    hn.coeFn_toLp.trans (h.mono fun _ hx => congrArg norm hx)
  rw [(sq_L2 _ he).2,Lp.norm_toLp,eLpNorm_norm _ (Lp.memLp g).aestronglyMeasurable,Lp.norm_def]

omit [NormedSpace ℝ F] in
lemma translation_continuous (hf : MemLp f 2 volume) :
    Continuous (fun s : ℝ => ∫ t, ‖f (t-s) - f t‖^2) := by
  let T : ℝ → C(ℝ,ℝ) := fun s => ⟨fun t => t-s,by fun_prop⟩
  have ht : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T
    (show Continuous (fun q : ℝ × ℝ => q.2-q.1) by fun_prop)
  have mp (s : ℝ) : MeasurePreserving (T s) volume volume :=
    measurePreserving_sub_right volume s
  let g := hf.toLp f
  have hc := (continuous_const (y := g)).compMeasurePreservingLp ht mp (by simp)
  have he (s : ℝ) :
      (∫ t, ‖f (t-s)-f t‖^2) = ‖Lp.compMeasurePreserving _ (mp s) g - g‖^2 := by
    apply norm_integral_sq
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving g (mp s),hf.coeFn_toLp,
      (mp s).quasiMeasurePreserving.ae hf.coeFn_toLp] with t h h' h''
    exact congrArg₂ (· - ·) (h.trans h'') h'
  simp_rw [he]
  exact (hc.sub continuous_const).norm.pow 2

lemma weighted_square {η : ℝ → ℝ} (hn : ∀ s, 0 ≤ η s)
    (hi : Integrable η volume) (h1 : ∫ s, η s = 1)
    (hw : Integrable (fun s => η s • f s) volume)
    (hs : Integrable (fun s => η s * ‖f s‖ ^ 2) volume) :
    ‖∫ s, η s • f s‖^2 ≤ ∫ s, η s * ‖f s‖^2 := by
  let a := ‖∫ s, η s • f s‖
  have h := integral_mono (hw.norm.const_mul (2*a)) ((hi.mul_const (a^2)).add hs)
    (fun s => by
      dsimp only [Pi.add_apply]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn s)]
      linarith only [mul_nonneg (hn s) (sq_nonneg (a-‖f s‖))])
  rw [integral_const_mul,integral_add' (hi.mul_const _) hs,integral_mul_const,h1] at h
  have h' := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm
    (μ := volume) (fun s => η s • f s)) (show 0 ≤ 2*a by unfold a; positivity)
  unfold a at *
  linarith

end LiYau.FormData
