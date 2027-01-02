/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Latitude

/-!
# The sign of a local winding number
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open Real unitInterval

theorem Winds.reverse {F : I → ℂ} {d : ℤ} (h : Winds F d) :
    Winds (fun t => F (unitInterval.symm t)) (-d) := by
  obtain ⟨hn, a, ca, he, ha⟩ := h
  refine ⟨fun _ => hn _, _, ca.comp unitInterval.continuous_symm, ?_, fun _ => ha _⟩
  simp; linarith

/-- Translate a point by the real and imaginary parts of a complex number. -/
def offset (p : Point) (z : ℂ) : Point := (p.1 + z.re, p.2 + z.im)
/-- Move from `p` by the signed radius `r` in the direction of angle `a`. -/
def radial (p : Point) (r a : ℝ) : Point := (p.1 + r * cos a, p.2 + r * sin a)

variable {P : Type} {n : ℕ} {f g : Form} (D : Chart P n f g) (i : P)

theorem disk_ne {r : ℝ} (hr : 0 < r) (hr' : r ≤ D.radius i) (a : ℝ) :
    pairAt f g (radial (D.center i) r a) ≠ 0 := by
  intro he
  obtain ⟨j, hj⟩ := (D.roots _).mp ((pair_zero _ _ _).mp he)
  have h : distanceSq (D.center i) (radial (D.center i) r a) = r ^ 2 := by
    simp only [distanceSq, radial, add_sub_cancel_left, mul_pow, ← mul_add,
      cos_sq_add_sin_sq, mul_one]
  rw [hj] at h
  by_cases hij : i = j
  · subst j; simp only [distanceSq, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h
    exact (sq_pos_of_pos hr).ne h
  · have hh : D.radius i ^ 2 < distanceSq (D.center i) (D.center j) := D.separated _ _ hij
    nlinarith

theorem polar_offset (p : Point) (z : ℂ) (a : ℝ) (ha : (a : Angle) = (z.arg : Angle)) :
    radial p ‖z‖ a = offset p z := by
  have hc : cos a = cos z.arg := by simpa using congrArg Angle.cos ha
  have hs : sin a = sin z.arg := by simpa using congrArg Angle.sin ha
  rw [radial, hc, hs, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]; rfl

theorem loop_pos {γ : I → ℂ} (hc : Continuous γ) (hl : γ 1 = γ 0)
    (hw : Winds γ 1) (hr : ∀ t, ‖γ t‖ ≤ D.radius i) :
    Winds (fun t => pairAt f g (offset (D.center i) (γ t))) (D.degree i) := by
  obtain ⟨hn, a, ca, he, ha⟩ := hw
  have he' : a 1 = a 0 + 2 * π := by push_cast at he; linarith
  let R (s t : I) := (1 - s) * D.radius i + s * ‖γ t‖
  let B (s t : I) := (1 - s) * (2 * π * t) + s * a t
  let F (s t : I) := pairAt f g (radial (D.center i) (R s t) (B s t))
  have cf : Continuous (Function.uncurry F) := by
    have := pair_cont f g
    unfold Function.uncurry F radial R B; fun_prop
  have h₁ (s : I) : F s 1 = F s 0 := by
    have hb : B s 1 = B s 0 + 2 * π := by simp [B, he']; ring
    simp [F, radial, hb, R, hl, cos_add_two_pi, sin_add_two_pi]
  have h₂ (s t : I) : F s t ≠ 0 := by
    have hpos := norm_pos_iff.mpr (hn t)
    have hle := hr t
    apply disk_ne D i
    · unfold R; nlinarith [s.property.2]
    · unfold R; nlinarith [s.property.1]
  have h₀ : Winds (F 0) (D.degree i) := by
    have eq : F 0 = (D.boundary i).path := by
      funext t
      simp [F, R, B]
      rfl
    rw [eq]; exact Winds.of_boundary _
  have eq : F 1 = fun t => pairAt f g (offset (D.center i) (γ t)) := by
    funext t
    simp [F, R, B, polar_offset _ _ _ (ha t)]
  rw [← eq]; exact (winds_homotopy F cf h₁ h₂).mp h₀

theorem loop_sign {γ : I → ℂ} (hc : Continuous γ) (hl : γ 1 = γ 0) {a : ℝ}
    (ha : a ≠ 0) (hw : Winds γ (sgn a)) (hr : ∀ t, ‖γ t‖ ≤ D.radius i) :
    Winds (fun t => pairAt f g (offset (D.center i) (γ t))) (sgn a * D.degree i) := by
  rcases ha.lt_or_gt with h|h
  · simp [sgn, h, not_lt.mpr h.le] at hw ⊢
    have hh := loop_pos D i (hc.comp unitInterval.continuous_symm) (by simp [hl])
      (by simpa [Function.comp_def] using hw.reverse) (fun _ => hr _)
    simpa using hh.reverse
  · simp only [sgn, h, ↓reduceIte, one_mul] at hw ⊢
    exact loop_pos D i hc hl hw hr

end ForgetDB.Harmonics.Signed.Gichev
