/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed Quantile Rigidity -/

public section
noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace C181Broader

/-- Normalized lower and complementary upper cut masses for two bodies of
unit mass, with r = reciprocal of the dimension. -/
@[expose] def lowerCut (r x y : ℝ) := ((x^r + y^r) / 2)^r⁻¹
/-- The upper quantile cut obtained by reflecting both inputs and the lower cut. -/
@[expose] def upperCut (r x y : ℝ) := 1-lowerCut r (1-x) (1-y)

private theorem half_slope {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (lowerCut r x) (1 / 2) x := by
  let f (z : ℝ) := z^r
  let g (z : ℝ) := z^r⁻¹
  let a := r * x^(r-1)
  let b := r⁻¹ * (f x)^(r⁻¹-1)
  have df : HasDerivAt f a x := Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have dg : HasDerivAt g b (f x) :=
    Real.hasDerivAt_rpow_const (Or.inl (Real.rpow_pos_of_pos hx r).ne')
  have inv : HasDerivAt (g ∘ f) 1 x := (hasDerivAt_id x).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hx] with z hz
    exact Real.rpow_rpow_inv hz.le hr.ne')
  have ab : b * a=1 := (dg.comp x df).unique inv
  let m (y : ℝ) := (f x + f y) / 2
  have dm : HasDerivAt m (a / 2) x := by
    simpa only [m, Pi.add_apply, zero_add] using ((hasDerivAt_const x (f x)).add df).div_const 2
  have same : m x = f x := by dsimp only [m];ring
  have dg' : HasDerivAt g b (m x) := same.symm ▸ dg
  have last := dg'.comp x dm
  change HasDerivAt (g ∘ m) (1 / 2) x
  convert last using 1; linarith only [ab]

private theorem cut_width_first_order {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (fun y => upperCut r x y - lowerCut r x y) =o[𝓝 x] fun y => y-x := by
  have low := half_slope hr hx.1
  have sub : HasDerivAt (fun y : ℝ => 1-y) (-1) x := (hasDerivAt_id x).const_sub 1
  have lower := half_slope hr (sub_pos.mpr hx.2)
  have up : HasDerivAt (upperCut r x) (1 / 2) x := by
    have k := (lower.comp x sub).const_sub 1
    rw [show -((1 / 2 : ℝ) * (-1))=1 / 2 by ring] at k
    exact k
  have atzero (t : ℝ) (pos : 0 < t) : lowerCut r t t = t := by
    unfold lowerCut
    rw [show (t^r + t^r) / 2 = t^r by ring, Real.rpow_rpow_inv pos.le hr.ne']
  have equal : upperCut r x x = lowerCut r x x := by
    rw [upperCut, atzero _ (sub_pos.mpr hx.2), atzero _ hx.1];ring
  simpa only [Pi.sub_apply, equal, sub_self, smul_zero, sub_zero] using (up.sub low).isLittleO

/-- As soon as the normalized physical lower/upper projected cuts satisfy
both mixed bounds, the two quantiles differ by a CONSTANT, not merely at the
median. No smoothness or Lipschitz assumption on either input quantile. Only
the middle body's quantile needs the local Lipschitz estimate along the cuts.
The multiplication by two is from the midpoint's spatial normalization. -/
theorem mixed_sublevel_quantiles_translate {r : ℝ} (hr : 0 < r) (X Y M : ℝ → ℝ)
    (cuts : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      2 * M (lowerCut r x y) ≤ X x + Y y ∧ X x + Y y ≤ 2 * M (upperCut r x y))
    (middle : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ L : ℝ, ∀ᶠ y in 𝓝 x,
      |M (upperCut r x y) - M (lowerCut r x y)| ≤ L * |upperCut r x y - lowerCut r x y|) :
    ∃ c : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, X x = Y x + c := by
  let D (x : ℝ) := X x - Y x
  have lowcomm (x y : ℝ) : lowerCut r y x = lowerCut r x y := by
    simp only [lowerCut, add_comm (y^r) (x^r)]
  have upcomm (x y : ℝ) : upperCut r y x = upperCut r x y := by
    simp only [upperCut, lowcomm (1-x) (1-y)]
  have zeroD x (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt D 0 x := by
    obtain ⟨L, hl⟩ := middle x hx
    have bound : (fun y => D y - D x) =O[𝓝 x] fun y => upperCut r x y - lowerCut r x y := by
      refine isBigO_iff.2 ⟨2 * L, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds hx, hl] with y hy lm
      have h1 := cuts x hx y hy
      have h2 := cuts y hy x hx
      rw [lowcomm x y, upcomm x y] at h2
      have pt := le_abs_self (M (upperCut r x y)-M (lowerCut r x y))
      simp only [Real.norm_eq_abs, D]
      apply abs_le.mpr
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, pt, lm]
    apply hasDerivAt_iff_isLittleO.mpr
    simpa only [smul_zero, sub_zero] using bound.trans_isLittleO (cut_width_first_order hr hx)
  obtain ⟨c, h⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (zeroD x hx).differentiableAt.differentiableWithinAt) (fun x hx => (zeroD x
      hx).deriv)
  exact ⟨c, fun x hx => sub_eq_iff_eq_add'.mp (h x hx)⟩

end C181Broader
