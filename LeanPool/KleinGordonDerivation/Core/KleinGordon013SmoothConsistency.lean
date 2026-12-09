/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon012GeneralConvergence
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Smooth consistency and C19 Hessian isotropy -/

@[expose] public section

namespace KleinGordonFormal

noncomputable section
open Set

/-!
This stage supplies the consistency half that a generic stability theorem
cannot supply by itself.  It uses Taylor's theorem for arbitrary smooth
one-dimensional restrictions, not a plane-wave ansatz.
-/

theorem taylor_eval_three (f : ℝ → ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hf : ContDiff ℝ 4 f) :
    taylorWithinEval f 3 (uIcc x y) x y =
      f x + (y - x) * iteratedDeriv 1 f x +
        (y - x)^2 / 2 * iteratedDeriv 2 f x +
        (y - x)^3 / 6 * iteratedDeriv 3 f x := by
  have hu : UniqueDiffOn ℝ (uIcc x y) := uniqueDiffOn_uIcc hxy
  have hxmem : x ∈ uIcc x y := left_mem_uIcc
  have hderiv0 :
      iteratedDerivWithin 0 f (uIcc x y) x = iteratedDeriv 0 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  have hderiv1 :
      iteratedDerivWithin 1 f (uIcc x y) x = iteratedDeriv 1 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  have hderiv2 :
      iteratedDerivWithin 2 f (uIcc x y) x = iteratedDeriv 2 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  have hderiv3 :
      iteratedDerivWithin 3 f (uIcc x y) x = iteratedDeriv 3 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ, hderiv0, hderiv1, hderiv2, hderiv3,
    iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Fourth-order centered-difference consistency for an arbitrary smooth
function.  The error constant is explicit and follows from Taylor's theorem. -/
theorem centered_second_error (f : ℝ → ℝ) (x h M : ℝ)
    (hf : ContDiff ℝ 4 f) (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) :
    |f (x + h) - 2 * f x + f (x - h) - h^2 * iteratedDeriv 2 f x| ≤
      M * h^4 / 12 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
    ring
  have hright : x ≠ x + h := by intro hbad; apply hh; linarith
  have hleft : x ≠ x - h := by intro hbad; apply hh; linarith
  rcases taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hright
      hf.contDiffOn with ⟨yr, _hyr, hr⟩
  rcases taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hleft
      hf.contDiffOn with ⟨yl, _hyl, hl⟩
  rw [taylor_eval_three f x (x + h) hright hf] at hr
  rw [taylor_eval_three f x (x - h) hleft hf] at hl
  norm_num at hr hl
  have hr' :
      f (x + h) -
        (f x + h * iteratedDeriv 1 f x + h^2 / 2 * iteratedDeriv 2 f x +
          h^3 / 6 * iteratedDeriv 3 f x) =
        iteratedDeriv 4 f yr * h^4 / 24 := by
    simpa [iteratedDeriv_one] using hr
  have hrBound :
      |f (x + h) -
        (f x + h * iteratedDeriv 1 f x + h^2 / 2 * iteratedDeriv 2 f x +
          h^3 / 6 * iteratedDeriv 3 f x)| ≤ M * h^4 / 24 := by
    rw [hr']
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ h^4)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM yr) (by positivity)) (by norm_num)
  have hlBound :
      |f (x - h) -
        (f x - h * iteratedDeriv 1 f x + h^2 / 2 * iteratedDeriv 2 f x -
          h^3 / 6 * iteratedDeriv 3 f x)| ≤ M * h^4 / 24 := by
    have hl' :
        f (x - h) -
          (f x - h * iteratedDeriv 1 f x + h^2 / 2 * iteratedDeriv 2 f x -
            h^3 / 6 * iteratedDeriv 3 f x) =
          iteratedDeriv 4 f yl * h^4 / 24 := by
      calc
        _ = f (x - h) -
            (f x + -(h * deriv f x) + h^2 / 2 * iteratedDeriv 2 f x +
              (-h)^3 / 6 * iteratedDeriv 3 f x) := by
                simp [iteratedDeriv_one]
                ring
        _ = iteratedDeriv 4 f yl * (-h)^4 / 24 := hl
        _ = iteratedDeriv 4 f yl * h^4 / 24 := by ring
    rw [hl']
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ h^4)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM yl) (by positivity)) (by norm_num)
  rw [show f (x + h) - 2 * f x + f (x - h) -
      h^2 * iteratedDeriv 2 f x =
      (f (x + h) -
        (f x + h * iteratedDeriv 1 f x + h^2 / 2 * iteratedDeriv 2 f x +
          h^3 / 6 * iteratedDeriv 3 f x)) +
      (f (x - h) -
        (f x - h * iteratedDeriv 1 f x + h^2 / 2 * iteratedDeriv 2 f x -
          h^3 / 6 * iteratedDeriv 3 f x)) by ring]
  calc
    _ ≤ |f (x + h) -
          (f x + h * iteratedDeriv 1 f x + h^2 / 2 * iteratedDeriv 2 f x +
            h^3 / 6 * iteratedDeriv 3 f x)| +
        |f (x - h) -
          (f x - h * iteratedDeriv 1 f x + h^2 / 2 * iteratedDeriv 2 f x -
            h^3 / 6 * iteratedDeriv 3 f x)| := abs_add_le _ _
    _ ≤ M * h^4 / 24 + M * h^4 / 24 := add_le_add hrBound hlBound
    _ = M * h^4 / 12 := by ring

/-- Embed an integer lattice site into continuum Cartesian coordinates. -/
def sitePoint (x : Site) : WaveVector :=
  ((x.1 : ℝ), (x.2.1 : ℝ), (x.2.2 : ℝ))

/-- Sample a continuum wave at an embedded lattice site. -/
def sampleWave (f : Wave) (t : ℝ) (x : Site) : ℝ :=
  f t (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2

/-- Time restriction of a continuum wave at one lattice site. -/
def timeLine (f : Wave) (x : Site) : ℝ → ℝ :=
  fun t => sampleWave f t x

/-- Spatial restriction of a continuum wave along one C19 bond. -/
def bondLine (f : Wave) (t : ℝ) (x : Site) (b : Bond) : ℝ → ℝ :=
  fun s => f t
    ((x.1 : ℝ) + s * (b.offset.1 : ℝ))
    ((x.2.1 : ℝ) + s * (b.offset.2.1 : ℝ))
    ((x.2.2 : ℝ) + s * (b.offset.2.2 : ℝ))

theorem bondLine_zero (f : Wave) (t : ℝ) (x : Site) (b : Bond) :
    bondLine f t x b 0 = sampleWave f t x := by
  simp [bondLine, sampleWave, sitePoint]

theorem bondLine_one (f : Wave) (t : ℝ) (x : Site) (b : Bond) :
    bondLine f t x b 1 = sampleWave f t (shift x b) := by
  simp [bondLine, sampleWave, sitePoint, shift]

theorem bondLine_neg_one (f : Wave) (t : ℝ) (x : Site) (b : Bond) :
    bondLine f t x b (-1) = sampleWave f t (shift x b.reverse) := by
  simp [bondLine, sampleWave, sitePoint, shift, Bond.reverse]

/-- Weighted sum of continuum second derivatives along positive C19 bonds. -/
def c19DirectionalLaplacian (f : Wave) (t : ℝ) (x : Site) : ℝ :=
  2 * (positiveBonds.map fun b =>
    (b.weight : ℝ) * iteratedDeriv 2 (bondLine f t x b) 0).sum

/-- Klein--Gordon force written in the C19 directional readout. -/
def c19DirectionalKGForce (f : Wave) (t : ℝ) (x : Site) : ℝ :=
  -(square chi0) * sampleWave f t x + c19DirectionalLaplacian f t x

/-- Predicate that a continuum wave solves the C19 directional KG equation. -/
def SolvesC19KleinGordon (f : Wave) : Prop :=
  ∀ t x, iteratedDeriv 2 (timeLine f x) t = c19DirectionalKGForce f t x

/-- Cartesian second derivative in the first spatial coordinate. -/
def secondX (f : Wave) (t : ℝ) (p : WaveVector) : ℝ :=
  second (fun a => f t a p.2.1 p.2.2) p.1

/-- Cartesian second derivative in the second spatial coordinate. -/
def secondY (f : Wave) (t : ℝ) (p : WaveVector) : ℝ :=
  second (fun a => f t p.1 a p.2.2) p.2.1

/-- Cartesian second derivative in the third spatial coordinate. -/
def secondZ (f : Wave) (t : ℝ) (p : WaveVector) : ℝ :=
  second (fun a => f t p.1 p.2.1 a) p.2.2

/-- Mixed spatial derivative in the first and second coordinates. -/
def mixedXY (f : Wave) (t : ℝ) (p : WaveVector) : ℝ :=
  deriv (fun y => deriv (fun x => f t x y p.2.2) p.1) p.2.1

/-- Mixed spatial derivative in the first and third coordinates. -/
def mixedXZ (f : Wave) (t : ℝ) (p : WaveVector) : ℝ :=
  deriv (fun z => deriv (fun x => f t x p.2.1 z) p.1) p.2.2

/-- Mixed spatial derivative in the second and third coordinates. -/
def mixedYZ (f : Wave) (t : ℝ) (p : WaveVector) : ℝ :=
  deriv (fun z => deriv (fun y => f t p.1 y z) p.2.1) p.2.2

/-- Hessian quadratic form evaluated along a C19 bond direction. -/
def bondHessianQuadratic (b : Bond) (xx yy zz xy xz yz : ℝ) : ℝ :=
  (b.offset.1 : ℝ)^2 * xx +
  (b.offset.2.1 : ℝ)^2 * yy +
  (b.offset.2.2 : ℝ)^2 * zz +
  2 * (b.offset.1 : ℝ) * (b.offset.2.1 : ℝ) * xy +
  2 * (b.offset.1 : ℝ) * (b.offset.2.2 : ℝ) * xz +
  2 * (b.offset.2.1 : ℝ) * (b.offset.2.2 : ℝ) * yz

/-- Pure C19 geometry: all mixed Hessian entries cancel and the diagonal
entries receive the common coefficient `speedSq = 12`. -/
theorem c19_hessian_isotropy (xx yy zz xy xz yz : ℝ) :
    2 * (positiveBonds.map fun b => (b.weight : ℝ) *
      bondHessianQuadratic b xx yy zz xy xz yz).sum =
      speedSq * (xx + yy + zz) := by
  norm_num [positiveBonds, bondHessianQuadratic, speedSq]
  ring

/-- The chain-rule relation between the second directional derivative and the
Cartesian Hessian along each positive C19 bond. -/
def C19HessianCompatible (f : Wave) : Prop :=
  ∀ t x b, b ∈ positiveBonds → iteratedDeriv 2 (bondLine f t x b) 0 =
    bondHessianQuadratic b
      (secondX f t (sitePoint x))
      (secondY f t (sitePoint x))
      (secondZ f t (sitePoint x))
      (mixedXY f t (sitePoint x))
      (mixedXZ f t (sitePoint x))
      (mixedYZ f t (sitePoint x))

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℝ} {g : ℝ → E} {u : E} {s : ℝ}

private theorem deriv_along (hF : Differentiable ℝ F) (hg : HasDerivAt g u s) :
    deriv (F ∘ g) s = fderiv ℝ F (g s) u :=
  ((hF (g s)).hasFDerivAt.comp_hasDerivAt s hg).deriv

private theorem deriv_fderiv_along (hF : ContDiff ℝ 2 F) (hg : HasDerivAt g u s) (v : E) :
    deriv (fun r => fderiv ℝ F (g r) v) s = fderiv ℝ (fderiv ℝ F) (g s) u v := by
  have hgrad : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hc := (hgrad (g s)).hasFDerivAt.comp_hasDerivAt s hg
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s hc).deriv

private theorem iteratedDeriv_two_along (hF : ContDiff ℝ 2 F) (hg : ∀ r, HasDerivAt g u r) :
    iteratedDeriv 2 (F ∘ g) s = fderiv ℝ (fderiv ℝ F) (g s) u u := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv (F ∘ g) = (fun r => fderiv ℝ F (g r) u) from
    funext fun r => deriv_along (hF.differentiable two_ne_zero) (hg r)]
  exact deriv_fderiv_along hF (hg s) u

private theorem iteratedDeriv_two_affine_line (hF : ContDiff ℝ 2 F) (p v : E) :
    iteratedDeriv 2 (F ∘ fun s : ℝ => p + s • v) 0 = fderiv ℝ (fderiv ℝ F) p v v := by
  have hline (r : ℝ) : HasDerivAt (fun a : ℝ => p + a • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add p
  simpa only [zero_smul, add_zero] using (iteratedDeriv_two_along (s := 0) hF hline)

end

private theorem hasDerivAt_coordinate_x (y z s : ℝ) :
    HasDerivAt (fun x : ℝ => (x, y, z) : ℝ → WaveVector) (1, 0, 0) s :=
  (hasDerivAt_id s).prodMk ((hasDerivAt_const s y).prodMk (hasDerivAt_const s z))

private theorem hasDerivAt_coordinate_y (x z s : ℝ) :
    HasDerivAt (fun y : ℝ => (x, y, z) : ℝ → WaveVector) (0, 1, 0) s :=
  (hasDerivAt_const s x).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))

private theorem hasDerivAt_coordinate_z (x y s : ℝ) :
    HasDerivAt (fun z : ℝ => (x, y, z) : ℝ → WaveVector) (0, 0, 1) s :=
  (hasDerivAt_const s x).prodMk ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))

private theorem mixed_deriv_xy {F : WaveVector → ℝ} (hF : ContDiff ℝ 2 F) (p : WaveVector) :
    deriv (fun y => deriv (fun x => F (x, y, p.2.2)) p.1) p.2.1 =
      fderiv ℝ (fderiv ℝ F) p (0, 1, 0) (1, 0, 0) := by
  rw [show (fun y => deriv (fun x => F (x, y, p.2.2)) p.1) =
      (fun y => fderiv ℝ F (p.1, y, p.2.2) (1, 0, 0)) from
    funext fun y =>
      deriv_along (hF.differentiable two_ne_zero) (hasDerivAt_coordinate_x y p.2.2 p.1)]
  exact deriv_fderiv_along hF (hasDerivAt_coordinate_y p.1 p.2.2 p.2.1) (1, 0, 0)

private theorem mixed_deriv_xz {F : WaveVector → ℝ} (hF : ContDiff ℝ 2 F) (p : WaveVector) :
    deriv (fun z => deriv (fun x => F (x, p.2.1, z)) p.1) p.2.2 =
      fderiv ℝ (fderiv ℝ F) p (0, 0, 1) (1, 0, 0) := by
  rw [show (fun z => deriv (fun x => F (x, p.2.1, z)) p.1) =
      (fun z => fderiv ℝ F (p.1, p.2.1, z) (1, 0, 0)) from
    funext fun z =>
      deriv_along (hF.differentiable two_ne_zero) (hasDerivAt_coordinate_x p.2.1 z p.1)]
  exact deriv_fderiv_along hF (hasDerivAt_coordinate_z p.1 p.2.1 p.2.2) (1, 0, 0)

private theorem mixed_deriv_yz {F : WaveVector → ℝ} (hF : ContDiff ℝ 2 F) (p : WaveVector) :
    deriv (fun z => deriv (fun y => F (p.1, y, z)) p.2.1) p.2.2 =
      fderiv ℝ (fderiv ℝ F) p (0, 0, 1) (0, 1, 0) := by
  rw [show (fun z => deriv (fun y => F (p.1, y, z)) p.2.1) =
      (fun z => fderiv ℝ F (p.1, p.2.1, z) (0, 1, 0)) from
    funext fun z =>
      deriv_along (hF.differentiable two_ne_zero) (hasDerivAt_coordinate_y p.1 z p.2.1)]
  exact deriv_fderiv_along hF (hasDerivAt_coordinate_z p.1 p.2.1 p.2.2) (0, 1, 0)

private theorem second_deriv_x {F : WaveVector → ℝ} (hF : ContDiff ℝ 2 F) (p : WaveVector) :
    deriv (deriv (fun x => F (x, p.2.1, p.2.2))) p.1 =
      fderiv ℝ (fderiv ℝ F) p (1, 0, 0) (1, 0, 0) := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] using
    (iteratedDeriv_two_along (s := p.1) hF (hasDerivAt_coordinate_x p.2.1 p.2.2))

private theorem second_deriv_y {F : WaveVector → ℝ} (hF : ContDiff ℝ 2 F) (p : WaveVector) :
    deriv (deriv (fun y => F (p.1, y, p.2.2))) p.2.1 =
      fderiv ℝ (fderiv ℝ F) p (0, 1, 0) (0, 1, 0) := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] using
    (iteratedDeriv_two_along (s := p.2.1) hF (hasDerivAt_coordinate_y p.1 p.2.2))

private theorem second_deriv_z {F : WaveVector → ℝ} (hF : ContDiff ℝ 2 F) (p : WaveVector) :
    deriv (deriv (fun z => F (p.1, p.2.1, z))) p.2.2 =
      fderiv ℝ (fderiv ℝ F) p (0, 0, 1) (0, 0, 1) := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] using
    (iteratedDeriv_two_along (s := p.2.2) hF (hasDerivAt_coordinate_z p.1 p.2.1))

private theorem symmetric_bilinear_apply_self
    (H : WaveVector →L[ℝ] WaveVector →L[ℝ] ℝ)
    (symmetric : ∀ u v, H u v = H v u) (x y z : ℝ) :
    H (x, y, z) (x, y, z) =
      x^2 * H (1, 0, 0) (1, 0, 0) +
      y^2 * H (0, 1, 0) (0, 1, 0) +
      z^2 * H (0, 0, 1) (0, 0, 1) +
      2 * x * y * H (0, 1, 0) (1, 0, 0) +
      2 * x * z * H (0, 0, 1) (1, 0, 0) +
      2 * y * z * H (0, 0, 1) (0, 1, 0) := by
  have hvector : (x, y, z) = x • (1, 0, 0) + y • (0, 1, 0) + z • (0, 0, 1) := by
    ext <;> simp [smul_eq_mul]
  rw [hvector]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [symmetric (1, 0, 0) (0, 1, 0), symmetric (1, 0, 0) (0, 0, 1),
    symmetric (0, 1, 0) (0, 0, 1)]
  ring

/-- Joint spatial `C²` regularity at each time implies the C19 bond Hessian identities. -/
theorem c19_hessian_compatible_of_contDiff (f : Wave)
    (smooth : ∀ t, ContDiff ℝ 2 (fun p : WaveVector => f t p.1 p.2.1 p.2.2)) :
    C19HessianCompatible f := by
  intro t x b _
  let F (p : WaveVector) := f t p.1 p.2.1 p.2.2
  let p := sitePoint x
  let v := sitePoint b.offset
  have hF : ContDiff ℝ 2 F := smooth t
  have hx : secondX f t p = fderiv ℝ (fderiv ℝ F) p (1, 0, 0) (1, 0, 0) :=
    second_deriv_x hF p
  have hy : secondY f t p = fderiv ℝ (fderiv ℝ F) p (0, 1, 0) (0, 1, 0) :=
    second_deriv_y hF p
  have hz : secondZ f t p = fderiv ℝ (fderiv ℝ F) p (0, 0, 1) (0, 0, 1) :=
    second_deriv_z hF p
  have hxy : mixedXY f t p = fderiv ℝ (fderiv ℝ F) p (0, 1, 0) (1, 0, 0) :=
    mixed_deriv_xy hF p
  have hxz : mixedXZ f t p = fderiv ℝ (fderiv ℝ F) p (0, 0, 1) (1, 0, 0) :=
    mixed_deriv_xz hF p
  have hyz : mixedYZ f t p = fderiv ℝ (fderiv ℝ F) p (0, 0, 1) (0, 1, 0) :=
    mixed_deriv_yz hF p
  change iteratedDeriv 2 (F ∘ fun s : ℝ => p + s • v) 0 =
    bondHessianQuadratic b (secondX f t p) (secondY f t p) (secondZ f t p)
      (mixedXY f t p) (mixedXZ f t p) (mixedYZ f t p)
  rw [iteratedDeriv_two_affine_line hF, hx, hy, hz, hxy, hxz, hyz]
  exact symmetric_bilinear_apply_self _ (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    v.1 v.2.1 v.2.2

/-- Predicate that the C19 directional Hessian sum equals the Cartesian Laplacian. -/
def C19IsotropicWave (f : Wave) : Prop :=
  ∀ t x, c19DirectionalLaplacian f t x =
    speedSq * laplacian f t (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2

theorem c19_hessian_compatible_isotropic (f : Wave)
    (hessian : C19HessianCompatible f) : C19IsotropicWave f := by
  intro t x
  unfold c19DirectionalLaplacian
  let quadratic (b : Bond) := bondHessianQuadratic b
    (secondX f t (sitePoint x)) (secondY f t (sitePoint x)) (secondZ f t (sitePoint x))
    (mixedXY f t (sitePoint x)) (mixedXZ f t (sitePoint x)) (mixedYZ f t (sitePoint x))
  have hterms : (positiveBonds.map fun b => (b.weight : ℝ) *
      iteratedDeriv 2 (bondLine f t x b) 0) =
      (positiveBonds.map fun b => (b.weight : ℝ) * quadratic b) :=
    List.map_congr_left fun b hb => congrArg ((b.weight : ℝ) * ·) (hessian t x b hb)
  rw [hterms]
  dsimp only [quadratic]
  rw [c19_hessian_isotropy]
  simp [laplacian, secondX, secondY, secondZ]

theorem standard_KG_and_c19_isotropy_solve_directional (f : Wave)
    (hKG : ∀ t x,
      kgOperator speedSq (square chi0) f t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
    (hiso : C19IsotropicWave f) : SolvesC19KleinGordon f := by
  intro t x
  have h := hKG t x
  have hi := hiso t x
  unfold kgOperator second at h
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  change deriv (deriv (fun a => f a
    (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2)) t = _
  rw [c19DirectionalKGForce, hi]
  change deriv (deriv (fun a => f a
    (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2)) t =
      -(square chi0) * f t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 +
      speedSq * laplacian f t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2
  linarith

theorem standard_KG_and_hessian_solve_directional (f : Wave)
    (hKG : ∀ t x,
      kgOperator speedSq (square chi0) f t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
    (hessian : C19HessianCompatible f) : SolvesC19KleinGordon f :=
  standard_KG_and_c19_isotropy_solve_directional f hKG
    (c19_hessian_compatible_isotropic f hessian)

theorem positive_c19_weight_sum :
    (positiveBonds.map fun b => (b.weight : ℝ)).sum = 12 := by
  norm_num [positiveBonds]

/-- Unit-step centered-difference defect along one C19 bond. -/
def bondCenteredError (f : Wave) (t : ℝ) (x : Site) (b : Bond) : ℝ :=
  sampleWave f t (shift x b) - 2 * sampleWave f t x +
    sampleWave f t (shift x b.reverse) -
    iteratedDeriv 2 (bondLine f t x b) 0

theorem bond_centered_error_bound (f : Wave) (t : ℝ) (x : Site)
    (b : Bond) (M : ℝ)
    (hsmooth : ContDiff ℝ 4 (bondLine f t x b))
    (hfourth : ∀ s, |iteratedDeriv 4 (bondLine f t x b) s| ≤ M) :
    |bondCenteredError f t x b| ≤ M / 12 := by
  have h := centered_second_error (bondLine f t x b) 0 1 M hsmooth hfourth
  simpa [bondCenteredError, bondLine_zero, bondLine_one, bondLine_neg_one] using h

theorem directed_bond_sum_as_positive_pairs (u : Site → ℝ) (x : Site) :
    (directedBonds.map fun b =>
      (b.weight : ℝ) * (u (shift x b) - u x)).sum =
    (positiveBonds.map fun b => (b.weight : ℝ) *
      (u (shift x b) - 2 * u x + u (shift x b.reverse))).sum := by
  simp [directedBonds, positiveBonds, Bond.reverse]
  ring

theorem scalarForce_directional_defect (f : Wave) (t : ℝ) (x : Site) :
    scalarForce chi0 (sampleWave f t) x - c19DirectionalKGForce f t x =
      2 * (positiveBonds.map fun b =>
        (b.weight : ℝ) * bondCenteredError f t x b).sum := by
  unfold scalarForce c19DirectionalKGForce c19DirectionalLaplacian
  rw [directed_bond_sum_as_positive_pairs]
  have hcoef : 2 * square chi0 / square chi0 = (2 : ℝ) := by
    norm_num [square, chi0]
  rw [hcoef]
  simp [bondCenteredError, positiveBonds]
  ring

private theorem weighted_error_sum_bound (bs : List Bond)
    (error : Bond → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (herror : ∀ b ∈ bs, |error b| ≤ M / 12) :
    |(bs.map fun b => (b.weight : ℝ) * error b).sum| ≤
      M / 12 * (bs.map fun b => (b.weight : ℝ)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hw : 0 ≤ (b.weight : ℝ) := by positivity
      have hM12 : 0 ≤ M / 12 := div_nonneg hM (by norm_num)
      have hb := herror b (by simp)
      have htail : ∀ d ∈ bs, |error d| ≤ M / 12 := by
        intro d hd
        exact herror d (by simp [hd])
      calc
        |(b.weight : ℝ) * error b +
            (bs.map fun d => (d.weight : ℝ) * error d).sum| ≤
            |(b.weight : ℝ) * error b| +
              |(bs.map fun d => (d.weight : ℝ) * error d).sum| :=
          abs_add_le _ _
        _ ≤ (b.weight : ℝ) * (M / 12) +
              M / 12 * (bs.map fun d => (d.weight : ℝ)).sum := by
          exact add_le_add
            (by
              rw [abs_mul, abs_of_nonneg hw]
              exact mul_le_mul_of_nonneg_left hb hw)
            (ih htail)
        _ = M / 12 * ((b.weight : ℝ) +
              (bs.map fun d => (d.weight : ℝ)).sum) := by ring

/-- The full native C19 spatial force differs from the smooth directional
Klein--Gordon force by at most `2 * M`, where `M` bounds every fourth
directional derivative.  The factor two is derived from the C19 weights. -/
theorem scalarForce_directional_error (f : Wave) (t : ℝ) (x : Site) (M : ℝ)
    (hM : 0 ≤ M)
    (hsmooth : ∀ b ∈ positiveBonds, ContDiff ℝ 4 (bondLine f t x b))
    (hfourth : ∀ b ∈ positiveBonds, ∀ s,
      |iteratedDeriv 4 (bondLine f t x b) s| ≤ M) :
    |scalarForce chi0 (sampleWave f t) x - c19DirectionalKGForce f t x| ≤
      2 * M := by
  rw [scalarForce_directional_defect]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum := weighted_error_sum_bound positiveBonds
    (bondCenteredError f t x) M hM (fun b hb =>
      bond_centered_error_bound f t x b M (hsmooth b hb) (hfourth b hb))
  rw [positive_c19_weight_sum] at hsum
  nlinarith

/-- Time-discrete lattice history obtained by sampling a continuum wave. -/
def sampledTrajectory (dt : ℝ) (f : Wave) (n : ℕ) (x : Site) : ℝ :=
  sampleWave f ((n : ℝ) * dt) x

theorem sampled_time_error (dt M : ℝ) (f : Wave) (n : ℕ) (x : Site)
    (hdt : dt ≠ 0) (hsmooth : ContDiff ℝ 4 (timeLine f x))
    (hfourth : ∀ s, |iteratedDeriv 4 (timeLine f x) s| ≤ M) :
    |(sampledTrajectory dt f (n + 2) x -
        2 * sampledTrajectory dt f (n + 1) x + sampledTrajectory dt f n x) /
        dt^2 -
      iteratedDeriv 2 (timeLine f x) (((n : ℝ) + 1) * dt)| ≤
      M * dt^2 / 12 := by
  let center := ((n : ℝ) + 1) * dt
  have h := centered_second_error (timeLine f x) center dt M hsmooth hfourth
  have hplus : ((n + 2 : ℕ) : ℝ) * dt = center + dt := by
    push_cast
    simp only [center]
    ring
  have hcenter : ((n + 1 : ℕ) : ℝ) * dt = center := by
    push_cast
    simp only [center]
  have hminus : (n : ℝ) * dt = center - dt := by
    simp only [center]
    ring
  rw [show sampledTrajectory dt f (n + 2) x = (timeLine f x) (center + dt) by
        simp only [sampledTrajectory, timeLine]
        rw [hplus],
      show sampledTrajectory dt f (n + 1) x = (timeLine f x) center by
        simp only [sampledTrajectory, timeLine]
        rw [hcenter],
      show sampledTrajectory dt f n x = (timeLine f x) (center - dt) by
        simp only [sampledTrajectory, timeLine]
        rw [hminus],
      show ((n : ℝ) + 1) * dt = center by rfl]
  have hsq : 0 < dt^2 := sq_pos_of_ne_zero hdt
  rw [show ((timeLine f x) (center + dt) - 2 * (timeLine f x) center +
        (timeLine f x) (center - dt)) / dt^2 -
      iteratedDeriv 2 (timeLine f x) center =
      ((timeLine f x) (center + dt) - 2 * (timeLine f x) center +
        (timeLine f x) (center - dt) -
        dt^2 * iteratedDeriv 2 (timeLine f x) center) / dt^2 by
          field_simp,
    abs_div, abs_of_pos hsq]
  apply (div_le_iff₀ hsq).2
  calc
    _ ≤ M * dt^4 / 12 := h
    _ = (M * dt^2 / 12) * dt^2 := by ring

/-- The centered residual of an arbitrary smooth C19 Klein--Gordon reference
trajectory is bounded explicitly.  No Fourier or plane-wave hypothesis is
used. -/
theorem smooth_reference_residual_bound (dt Mt Ms : ℝ) (f : Wave)
    (hdt : 0 < dt) (hMs : 0 ≤ Ms)
    (hsolve : SolvesC19KleinGordon f)
    (htsmooth : ∀ x, ContDiff ℝ 4 (timeLine f x))
    (htfourth : ∀ x s, |iteratedDeriv 4 (timeLine f x) s| ≤ Mt)
    (hssmooth : ∀ t x b, b ∈ positiveBonds →
      ContDiff ℝ 4 (bondLine f t x b))
    (hsfourth : ∀ t x b, b ∈ positiveBonds → ∀ s,
      |iteratedDeriv 4 (bondLine f t x b) s| ≤ Ms) :
    ∀ n, UniformBound (centeredResidual dt (sampledTrajectory dt f) n)
      (Mt * dt^2 / 12 + 2 * Ms) := by
  intro n x
  let center := ((n : ℝ) + 1) * dt
  have ht := sampled_time_error dt Mt f n x hdt.ne'
    (htsmooth x) (htfourth x)
  have hs := scalarForce_directional_error f center x Ms hMs
    (fun b hb => hssmooth center x b hb)
    (fun b hb => hsfourth center x b hb)
  have hkg := hsolve center x
  unfold centeredResidual
  have htime :
      ((n + 1 : ℕ) : ℝ) * dt = center := by
    push_cast
    simp only [center]
  change |(sampledTrajectory dt f (n + 2) x -
        2 * sampledTrajectory dt f (n + 1) x +
        sampledTrajectory dt f n x) / dt^2 -
      scalarForce chi0 (sampledTrajectory dt f (n + 1)) x| ≤ _
  rw [show sampledTrajectory dt f (n + 1) = sampleWave f center by
    funext y
    simp only [sampledTrajectory]
    rw [htime]]
  rw [show (sampledTrajectory dt f (n + 2) x -
        2 * sampleWave f center x + sampledTrajectory dt f n x) / dt^2 -
      scalarForce chi0 (sampleWave f center) x =
      ((sampledTrajectory dt f (n + 2) x -
          2 * sampleWave f center x + sampledTrajectory dt f n x) / dt^2 -
        iteratedDeriv 2 (timeLine f x) center) +
      (c19DirectionalKGForce f center x -
        scalarForce chi0 (sampleWave f center) x) by rw [hkg]; ring]
  calc
    _ ≤ |(sampledTrajectory dt f (n + 2) x -
          2 * sampleWave f center x + sampledTrajectory dt f n x) / dt^2 -
        iteratedDeriv 2 (timeLine f x) center| +
        |c19DirectionalKGForce f center x -
          scalarForce chi0 (sampleWave f center) x| := abs_add_le _ _
    _ ≤ Mt * dt^2 / 12 + 2 * Ms := by
      apply add_le_add
      · simpa [center, sampledTrajectory] using ht
      · simpa [abs_sub_comm] using hs

/-- General non-plane-wave finite-time convergence estimate for the exact
v40.5-derived scalar recurrence. -/
theorem smooth_c19_KG_general_convergence
    (dt E0 Mt Ms T : ℝ) (n : ℕ) (f : Wave)
    (lattice : ℕ → Site → ℝ)
    (hdt : 0 < dt) (hdt1 : dt ≤ 1)
    (hE0 : 0 ≤ E0) (hMt : 0 ≤ Mt) (hMs : 0 ≤ Ms)
    (horizon : (n : ℝ) * dt ≤ T)
    (hsolve : SolvesC19KleinGordon f)
    (htsmooth : ∀ x, ContDiff ℝ 4 (timeLine f x))
    (htfourth : ∀ x s, |iteratedDeriv 4 (timeLine f x) s| ≤ Mt)
    (hssmooth : ∀ t x b, b ∈ positiveBonds →
      ContDiff ℝ 4 (bondLine f t x b))
    (hsfourth : ∀ t x b, b ∈ positiveBonds → ∀ s,
      |iteratedDeriv 4 (bondLine f t x b) s| ≤ Ms)
    (hlattice : ∀ j x,
      lattice (j + 2) x = scalarNext chi0 dt
        (lattice j) (lattice (j + 1)) x)
    (hinitial : PhaseErrorBound (phaseFromLayers dt (sampledTrajectory dt f) 0)
      (phaseFromLayers dt lattice 0) E0) :
    PhaseErrorBound (phaseFromLayers dt (sampledTrajectory dt f) n)
      (phaseFromLayers dt lattice n)
      (Real.exp ((forceLipschitz + 1) * T) *
        (E0 + T * (Mt * dt^2 / 12 + 2 * Ms))) := by
  apply general_layer_finite_time_bound dt E0
    (Mt * dt^2 / 12 + 2 * Ms) T n
    (sampledTrajectory dt f) lattice hdt hdt1 hE0
  · positivity
  · exact horizon
  · exact hlattice
  · exact hinitial
  · exact smooth_reference_residual_bound dt Mt Ms f hdt hMs hsolve
      htsmooth htfourth hssmooth hsfourth

theorem smooth_standard_KG_general_convergence
    (dt E0 Mt Ms T : ℝ) (n : ℕ) (f : Wave)
    (lattice : ℕ → Site → ℝ)
    (hdt : 0 < dt) (hdt1 : dt ≤ 1)
    (hE0 : 0 ≤ E0) (hMt : 0 ≤ Mt) (hMs : 0 ≤ Ms)
    (horizon : (n : ℝ) * dt ≤ T)
    (hKG : ∀ t x,
      kgOperator speedSq (square chi0) f t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
    (hiso : C19IsotropicWave f)
    (htsmooth : ∀ x, ContDiff ℝ 4 (timeLine f x))
    (htfourth : ∀ x s, |iteratedDeriv 4 (timeLine f x) s| ≤ Mt)
    (hssmooth : ∀ t x b, b ∈ positiveBonds →
      ContDiff ℝ 4 (bondLine f t x b))
    (hsfourth : ∀ t x b, b ∈ positiveBonds → ∀ s,
      |iteratedDeriv 4 (bondLine f t x b) s| ≤ Ms)
    (hlattice : ∀ j x,
      lattice (j + 2) x = scalarNext chi0 dt
        (lattice j) (lattice (j + 1)) x)
    (hinitial : PhaseErrorBound (phaseFromLayers dt (sampledTrajectory dt f) 0)
      (phaseFromLayers dt lattice 0) E0) :
    PhaseErrorBound (phaseFromLayers dt (sampledTrajectory dt f) n)
      (phaseFromLayers dt lattice n)
      (Real.exp ((forceLipschitz + 1) * T) *
        (E0 + T * (Mt * dt^2 / 12 + 2 * Ms))) := by
  exact smooth_c19_KG_general_convergence dt E0 Mt Ms T n f lattice
    hdt hdt1 hE0 hMt hMs horizon
    (standard_KG_and_c19_isotropy_solve_directional f hKG hiso)
    htsmooth htfourth hssmooth hsfourth hlattice hinitial

end
end KleinGordonFormal
