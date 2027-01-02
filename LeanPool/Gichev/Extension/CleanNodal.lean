/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Stability

/-!
# Regular nodal sets under small tilts
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

open Polynomial
/-- A tangent vector on the sphere pointing toward increasing height away from the poles. -/
def north (p : Pt) : Pt := (-p.1 * p.2.2, -p.2.1 * p.2.2, p.1 ^ 2 + p.2.1 ^ 2)
/-- Derivative of the function along the northward tangent vector. -/
def slopeAt (f : V) (p : Pt) := fderiv ℝ (read f) p (north p)
/-- At every spherical zero, the derivative along `north` is nonzero. -/
def Clean (f : V) := ∀ p : Pt, sq p = 0 → read f p = 0 → slopeAt f p ≠ 0

lemma smooth_tilt {f : ℝ → V} (h : Smooth f) :
    Continuous (fun w : Param => slopeAt (f w.1) w.2) := by
  let F := fun w : Param => read (f w.1) w.2
  have H : ContDiff ℝ 1 F := h
  have e : (fun w : Param => slopeAt (f w.1) w.2) =
      fun w => fderiv ℝ F w (0, north w.2) := by
    funext w
    have d : HasFDerivAt (fun x : Pt => (w.1, x)) (.inr ℝ ℝ Pt) w.2 :=
      (hasFDerivAt_const w.1 w.2 (𝕜:=ℝ)).prodMk (hasFDerivAt_id w.2)
    have D : HasFDerivAt (read (f w.1)) ((fderiv ℝ F w).comp (.inr ℝ ℝ Pt)) w.2 :=
      by
        have G : HasFDerivAt F (fderiv ℝ F w) ((fun x : Pt => (w.1, x)) w.2) :=
          ((H.differentiable one_ne_zero) w).hasFDerivAt
        have L := G.comp w.2 d
        exact L
    rw [slopeAt, D.fderiv]; rfl
  rw [e]
  apply (H.continuous_fderiv one_ne_zero).clm_apply
  unfold north;fun_prop

lemma clean_near {f : ℝ → V} (h : Smooth f) (good : Clean (f 0)) :
    ∀ᶠ e in 𝓝 (0 : ℝ), Clean (f e) := by
  have C : Continuous (fun w : Param => read (f w.1) w.2) := h.continuous
  have A : Continuous (fun w : Param => sq w.2) := by unfold sq;fun_prop
  have B : ∀ p ∈ ball, ∀ᶠ w : Param in 𝓝 ((0 : ℝ), p),
      sq w.2 = 0 → read (f w.1) w.2 = 0 → slopeAt (f w.1) w.2 ≠ 0 := by
    intro p _
    by_cases h1 : sq p = 0
    case neg =>
      exact (A.continuousAt.eventually_ne (x:=(0, p)) (y:=0) h1).mono fun _ ne z => (ne z).elim
    by_cases h2 : read (f 0) p = 0
    case neg =>
      exact (C.continuousAt.eventually_ne (x:=(0, p)) (y:=0) h2).mono fun _ ne _ z => (ne z).elim
    exact ((smooth_tilt h).continuousAt.eventually_ne (x:=(0, p)) (y:=0) (good p h1 h2)).mono
      fun _ ne _ _ => ne
  filter_upwards [tube ball_compact B] with e he p hs hp
  exact he p (in_ball (sub_eq_zero.mp hs)) hs hp

lemma clean_z (n : ℕ) : Clean (Z n) := by
  rintro ⟨x, y, t⟩ h z
  change (L n).eval t = 0 at z
  have d : Differentiable ℝ (read (Z n)) := by unfold read Z; fun_prop
  let p : Pt := (x, y, t)
  have D : HasDerivAt (fun s : ℝ => p + s • north p) (north p) 0 :=
    by simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const (north p)).const_add p)
  have F : HasFDerivAt (read (Z n)) (fderiv ℝ (read (Z n)) p)
      ((fun s : ℝ => p + s • north p) 0) := by simpa using (d p).hasFDerivAt
  have a : HasDerivAt (fun s : ℝ => (L n).eval (t + s * (x ^ 2 + y ^ 2))) (slopeAt (Z n) p) 0 :=
    by have u := F.comp_hasDerivAt 0 D; exact u
  have e := a.unique (((L n).hasDerivAt (t + 0 * (x ^ 2 + y ^ 2))).comp
    (h:=fun s => t + s * (x ^ 2 + y ^ 2)) 0
    (line t (x ^ 2 + y ^ 2)))
  rw [zero_mul, add_zero] at e
  rw [show (x, y, t) = p from rfl, e]
  exact mul_ne_zero (simple z) (by rw [show x ^ 2 + y ^ 2 = 1 - t ^ 2 by
    change x ^ 2 + y ^ 2 + t ^ 2 - 1 = 0 at h;linarith];exact interior z)

end SplitRoots.Joint
end
