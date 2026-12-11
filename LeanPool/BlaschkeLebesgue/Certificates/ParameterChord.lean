/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

/-! Linear interpolation from a one-sided bound on the second derivative. -/

@[expose] public noncomputable section

open Set

namespace BlaschkeLebesgue.Certificates.ParameterChord

/-- Affine interpolation from `x` at zero to `y` at one. -/
def blend (t x y : ℝ) : ℝ := (1-t)*x + t*y

theorem blend_mono {t x x' y y' : ℝ} (ht : t ∈ Icc 0 1) (hx : x ≤ x') (hy : y ≤ y') :
    blend t x y ≤ blend t x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hy
      ht.1)

theorem blend_self (t x : ℝ) : blend t x x = x := by unfold blend; ring

theorem blend_mem {t x y : ℝ} (ht : t ∈ Icc 0 1) (hxy : x ≤ y) : blend t x y ∈ Icc x y := by
  exact ⟨(blend_self t x).symm.le.trans (blend_mono ht le_rfl hxy),
    (blend_mono ht hxy le_rfl).trans (blend_self t y).le⟩

theorem exists_blend {x l r : ℝ} (hx : x ∈ Icc l r) : ∃ t ∈ Icc (0:ℝ) 1, x = blend t l r := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with he | hl
  · exact ⟨0, by norm_num, by simp [blend, le_antisymm hx.2 (he ▸ hx.1), he]⟩
  · have h : 0 < r-l := sub_pos.mpr hl
    refine ⟨(x-l)/(r-l), ⟨div_nonneg (sub_nonneg.mpr hx.1) h.le, (div_le_one h).2 (by linarith
      [hx.2])⟩, ?_⟩
    unfold blend
    field_simp
    ring

theorem lower {l r t M : ℝ} {f d dd : ℝ → ℝ} (hlr : l ≤ r) (ht : t ∈ Icc 0 1) (hM : 0 ≤ M)
    (hd : ∀ x ∈ Icc l r, HasDerivAt f (d x) x)
    (hdd : ∀ x ∈ Icc l r, HasDerivAt d (dd x) x)
    (hb : ∀ x ∈ Icc l r, dd x ≤ M) :
    blend t (f l) (f r) - M*(r-l)^2/8 ≤ f (blend t l r) := by
  let g := fun x ↦ f x - (M/2)*x^2
  let dg := fun x ↦ d x - M*x
  have h1 (x : ℝ) (hx : x ∈ Icc l r) : HasDerivAt g (dg x) x := by
    dsimp only [g,dg]
    convert (hd x hx).fun_sub ((hasDerivAt_pow 2 x).const_mul (M/2)) using 1
    simp
    ring
  have h2 (x : ℝ) (hx : x ∈ Icc l r) : HasDerivAt dg (dd x-M) x := by
    dsimp only [dg]
    simpa using (hdd x hx).fun_sub ((hasDerivAt_id x).const_mul M)
  have hc : ConcaveOn ℝ (Icc l r) g := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc l r)
    (fun x hx ↦ (h1 x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ (h2 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ sub_nonpos.mpr (hb x (interior_subset hx)))
  have hi := hc.2 (show l ∈ Icc l r from ⟨le_rfl,hlr⟩) (show r ∈ Icc l r from ⟨hlr,le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t = 1 by ring)
  simp only [smul_eq_mul, g] at hi
  unfold blend
  nlinarith only [hi, mul_nonneg hM (mul_nonneg (sq_nonneg (r-l)) (sq_nonneg (t-1/2)))]

/-- Interpolate the four corner values successively along the two parameters. -/
def bilinear (s t v₀₀ v₀₁ v₁₀ v₁₁ : ℝ) : ℝ :=
  blend s (blend t v₀₀ v₀₁) (blend t v₁₀ v₁₁)

theorem rectangle_lower {x₀ x₁ y₀ y₁ s t E₁ E₂ : ℝ} {f : ℝ → ℝ → ℝ}
    (hs : s ∈ Icc 0 1)
    (hx : blend s (f x₀ (blend t y₀ y₁)) (f x₁ (blend t y₀ y₁)) - E₁ ≤ f (blend s x₀ x₁) (blend t
      y₀ y₁))
    (hy₀ : blend t (f x₀ y₀) (f x₀ y₁) - E₂ ≤ f x₀ (blend t y₀ y₁))
    (hy₁ : blend t (f x₁ y₀) (f x₁ y₁) - E₂ ≤ f x₁ (blend t y₀ y₁)) :
    bilinear s t (f x₀ y₀) (f x₀ y₁) (f x₁ y₀) (f x₁ y₁) - E₁ - E₂ ≤
      f (blend s x₀ x₁) (blend t y₀ y₁) := by
  have h := blend_mono hs hy₀ hy₁
  unfold bilinear blend at *
  linarith only [h,hx]

end BlaschkeLebesgue.Certificates.ParameterChord
