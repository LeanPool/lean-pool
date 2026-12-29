/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Echo
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Growth conditions on vertical strips, and the Archimedean factor -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open DirSeries Filter
open scoped Topology ComplexConjugate

open scoped Real

open scoped Classical in
/-- The exponential growth function `exp (B (1 + ‖s‖))`. -/
def ramp (B : ℝ) (s : ℂ) := Real.exp (B*(1+‖s‖))

open scoped Classical in
lemma ramp_add (B C : ℝ) (s : ℂ) : ramp (B+C) s = ramp B s * ramp C s := by
  simp [ramp,add_mul,Real.exp_add]

open scoped Classical in
lemma ramp_le {B C : ℝ} (h : B ≤ C) (s : ℂ) : ramp B s ≤ ramp C s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

open scoped Classical in
lemma one_le_ramp {B : ℝ} (h : 0 ≤ B) (s : ℂ) : 1 ≤ ramp B s :=
  Real.one_le_exp (by positivity)

open scoped Classical in
lemma le_ramp {B : ℝ} (h : 0 ≤ B) (s : ℂ) : B ≤ ramp B s := by
  exact ((lt_add_one B).le.trans (Real.add_one_le_exp _)).trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_right h (le_add_of_nonneg_right (norm_nonneg _))))

open scoped Classical in
/-- On every vertical strip, `f` is bounded by `exp (B (1 + ‖s‖))` for some `B`. -/
def Rises (f : ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, ∃ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ ramp B s

open scoped Classical in
/-- On the line `Re s = 3/2`, `‖f s‖` is bounded below by `exp (B (1 + ‖s‖))` for some `B`. -/
def Anchor (f : ℂ → ℂ) : Prop :=
  ∃ B, ∀ s : ℂ, s.re = 3/2 → ramp B s ≤ ‖f s‖

variable {f g : ℂ → ℂ}

namespace Rises

open scoped Classical in
lemma pos (h : Rises f) (a b : ℝ) :
    ∃ B > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ ramp B s :=
  let ⟨B,hB⟩ := h a b
  ⟨max B 1,by positivity,fun s l r ↦ (hB s l r).trans (ramp_le (le_max_left ..) _)⟩

open scoped Classical in
lemma of_bdd (h : ∀ a b : ℝ, ∃ B : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ B) :
    Rises f := fun a b ↦
  let ⟨B,hB⟩ := h a b
  ⟨B,fun s l r ↦ (hB s l r).trans (le_ramp ((norm_nonneg _).trans (hB s l r)) _)⟩

open scoped Classical in
lemma const (c : ℂ) : Rises (fun _ ↦ c) :=
  of_bdd (fun _ _ ↦ ⟨_, fun _ _ _ ↦ le_rfl⟩)

open scoped Classical in
lemma self : Rises (fun s ↦ s) := fun _ _ ↦
  ⟨1,fun s _ _ ↦ ((lt_add_one _).le.trans (Real.add_one_le_exp _)).trans
      (Real.exp_le_exp.mpr (by linarith))⟩

open scoped Classical in
lemma mul (h : Rises f) (j : Rises g) : Rises (fun s ↦ f s * g s) := fun a b ↦
  let ⟨B,i⟩ := h a b
  let ⟨C,k⟩ := j a b
  ⟨B+C,fun s l r ↦ by
    rw [norm_mul,ramp_add]
    exact mul_le_mul (i _ l r) (k _ l r) (norm_nonneg _) (Real.exp_pos _).le⟩

open scoped Classical in
lemma add (h : Rises f) (j : Rises g) : Rises (fun s ↦ f s + g s) := by
  intro a b
  obtain ⟨B,i⟩ := h a b
  obtain ⟨C,k⟩ := j a b
  refine ⟨2+max B C,fun s l r ↦ (norm_add_le ..).trans ?_⟩
  rw [ramp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_ramp (by norm_num : (0:ℝ) ≤ 2) s)
    (Real.exp_pos _).le)
  rw [two_mul]
  exact add_le_add ((i _ l r).trans (ramp_le (le_max_left ..) _))
    ((k _ l r).trans (ramp_le (le_max_right ..) _))

open scoped Classical in
lemma bar (h : Rises f) : Rises (fun s ↦ conj (f (conj s))) := fun a b ↦
  let ⟨B,i⟩ := h a b
  ⟨B,fun s l r ↦ by simpa [ramp] using i (conj s) l r⟩

end Rises

namespace Anchor

open scoped Classical in
lemma mul (h : Anchor f) (j : Anchor g) : Anchor (fun s ↦ f s * g s) :=
  let ⟨B,i⟩ := h
  let ⟨C,k⟩ := j
  ⟨B+C,fun s l ↦ by
    rw [norm_mul,ramp_add]
    exact mul_le_mul (i _ l) (k _ l) (Real.exp_pos _).le (norm_nonneg _)⟩

open scoped Classical in
lemma of_lower {c : ℝ} (hc : 0 < c) (h : ∀ s : ℂ, s.re = 3/2 → c ≤ ‖f s‖) :
    Anchor f := by
  refine ⟨min (Real.log c) 0, fun s l ↦ le_trans ?_ (h _ l)⟩
  rw [ramp,← Real.le_log_iff_exp_le hc,mul_add,mul_one]
  exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (min_le_right ..) (norm_nonneg _))).trans
    (min_le_left ..)

open scoped Classical in
lemma one : Anchor (fun _ ↦ 1) := of_lower one_pos (by simp)

open scoped Classical in
lemma bar (h : Anchor f) : Anchor (fun s ↦ conj (f (conj s))) :=
  let ⟨B,i⟩ := h
  ⟨B,fun s l ↦ by simpa [ramp] using i (conj s) l⟩

open scoped Classical in
lemma pow (h : Anchor f) (n : ℕ) : Anchor (fun s ↦ f s ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

open scoped Classical in
lemma ne (h : Anchor f) {s : ℂ} (hs : s.re = 3 / 2) : f s ≠ 0 :=
  let ⟨_,i⟩ := h
  norm_pos_iff.mp ((Real.exp_pos _).trans_le (i _ hs))

end Anchor

open scoped Classical in
lemma gamma_line {s : ℂ} (hs : s.re = 3 / 2) :
    ‖Complex.Gamma s‖^2 =
      ‖s-1‖^2 * (π / Real.cosh (π*s.im)) := by
  have half : (s-1).re = 1/2 := by simp [hs]; norm_num
  have ne : s-1 ≠ 0 := by intro h; rw [h] at half; norm_num at half
  have up := Complex.Gamma_add_one (s-1) ne
  rw [sub_add_cancel] at up
  rw [up,norm_mul,mul_pow]
  congr 1
  have r := Complex.Gamma_mul_Gamma_one_sub (s-1)
  have eq : (π:ℂ) * (s-1) = π/2 - -((π:ℂ)*s.im*Complex.I) := by
    apply Complex.ext <;> simp [hs]; ring
  rw [show 1-(s-1) = conj (s-1) by apply Complex.ext <;> simp; linarith,
    Complex.Gamma_conj, eq,Complex.sin_pi_div_two_sub,Complex.cos_neg, Complex.cos_mul_I,
    ← Complex.ofReal_mul,← Complex.ofReal_cosh] at r
  have := congrArg norm r
  rwa [norm_mul, Complex.norm_conj, ← sq,norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le] at this

open scoped Classical in
lemma gamma_anchor : Anchor Complex.Gamma := by
  refine ⟨-π,fun s hs ↦ ?_⟩
  rw [← sq_le_sq₀ (show 0 ≤ ramp (-π) s from (Real.exp_pos _).le) (norm_nonneg _), gamma_line hs,
    ← mul_div_assoc, le_div_iff₀ (Real.cosh_pos _)]
  have bound : Real.cosh (π*s.im) ≤ Real.exp (π*‖s‖) := by
    have m : π*s.im ≤ π*‖s‖ := by gcongr; exact Complex.im_le_norm _
    have n : -(π*s.im) ≤ π*‖s‖ := by
      rw [← mul_neg]
      gcongr
      simpa using Complex.im_le_norm (-s)
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr m,Real.exp_le_exp.mpr n]
  calc
    _ ≤ (ramp (-π) s)^2 * Real.exp (π*‖s‖) := by gcongr
    _ ≤ Real.exp (-1) := by
      rw [ramp,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith [Real.two_le_pi,mul_nonneg Real.pi_pos.le (norm_nonneg s)]
    _ ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]; gcongr
      linarith [Real.add_one_le_exp 1]
    _ ≤ (1/2)^2 * π := by linarith [Real.two_le_pi]
    _ ≤ _ := by
      gcongr
      apply le_trans _ (Complex.re_le_norm _)
      simp [hs]; norm_num

open scoped Classical in
/-- The exponential `exp (s r)`. -/
def wave (r : ℝ) (s : ℂ) := Complex.exp (s*r)

open scoped Classical in
lemma diff_wave (r : ℝ) : Differentiable ℂ (wave r) := by unfold wave; fun_prop

open scoped Classical in
lemma wave_ne (r : ℝ) (s : ℂ) : wave r s ≠ 0 := Complex.exp_ne_zero _

open scoped Classical in
lemma norm_wave (r : ℝ) (s : ℂ) : ‖wave r s‖ = Real.exp (s.re*r) := by
  rw [wave,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

open scoped Classical in
lemma wave_add (r t : ℝ) (s : ℂ) : wave (r+t) s = wave r s * wave t s := by
  rw [wave,Complex.ofReal_add,mul_add,Complex.exp_add]; rfl

open scoped Classical in
lemma anchor_wave (r : ℝ) : Anchor (wave r) :=
  Anchor.of_lower (Real.exp_pos (3/2*r)) (fun s h ↦ by rw [norm_wave,h])

open scoped Classical in
lemma wave_conj (r : ℝ) (s : ℂ) : wave r (conj s) = conj (wave r s) := by
  rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

open scoped Classical in
/-- The Archimedean factor `(2π)^(-s) Γ(s)`. -/
def diskGamma (s : ℂ) := wave (-Real.log (2*π)) s * Complex.Gamma s

open scoped Classical in
lemma diskGamma_ne {s : ℂ} (hs : 0 < s.re) : diskGamma s ≠ 0 :=
  mul_ne_zero (wave_ne _ _) (Complex.Gamma_ne_zero_of_re_pos hs)

open scoped Classical in
lemma diskGamma_conj (s : ℂ) : diskGamma (conj s) = conj (diskGamma s) := by
  rw [diskGamma,diskGamma,wave_conj,Complex.Gamma_conj,map_mul]

open scoped Classical in
lemma diskGamma_anchor : Anchor diskGamma := (anchor_wave _).mul gamma_anchor

open scoped Classical in
lemma diff_diskGamma {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ diskGamma s := by
  apply (diff_wave _ _).mul (Complex.differentiableAt_Gamma _ _)
  rintro m rfl
  simp at hs
  linarith

open scoped Classical in
lemma diff_diskGamma_inv : Differentiable ℂ (fun s ↦ (diskGamma s)⁻¹) := by
  unfold diskGamma; simp only [mul_inv_rev]
  exact Complex.differentiable_one_div_Gamma.mul ((diff_wave _).inv (wave_ne _))

open scoped Classical in
lemma echo_anchor (E : Echo) : Anchor E.L :=
  let ⟨_,hc,h⟩ := E.L_lower (by norm_num : (1:ℝ) < 3/2)
  Anchor.of_lower hc (fun s hs ↦ h s hs.ge)

end OAI.NumberTheory.RankCircuits.XL.Seed
