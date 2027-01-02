/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfProfile

/-!
# Freezing the principal part of an elliptic operator
-/

@[expose] public section

/-!
Second-order scalar equations in real coordinates on the complex plane.
The off-diagonal entry is contracted with both mixed derivatives.
Only continuity of the coefficients at the centre is required.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology
open scoped ContDiff

/-- The three coefficients of a symmetric second-order symbol on the plane. -/
structure Symbol where
  /-- Coefficient of the second derivative in the real direction. -/
  xx : ℝ
  /-- Common coefficient of the two ordered mixed derivatives. -/
  xy : ℝ
  /-- Coefficient of the second derivative in the imaginary direction. -/
  yy : ℝ

/-- The symmetric matrix of the principal symbol is positive definite. -/
def Symbol.Positive (a : Symbol) : Prop := 0 < a.xx ∧ 0 < a.xx * a.yy - a.xy ^ 2

/-- Multiply all coefficients of the principal symbol by the same scalar. -/
def Symbol.scale (a : Symbol) (r : ℝ) : Symbol := ⟨r * a.xx, r * a.xy, r * a.yy⟩

/-- Real directional derivative at `z` in direction `x`. -/
def first (u : Plane) (z x : ℂ) : ℝ := fderiv ℝ u z x
/-- Second real derivative at `z` evaluated on the ordered directions `x` and `y`. -/
def second (u : Plane) (z x y : ℂ) : ℝ := fderiv ℝ (fderiv ℝ u) z x y

/-- Contract the coefficient matrix of the principal symbol with the Hessian. -/
def Symbol.apply (a : Symbol) (u : Plane) (z : ℂ) : ℝ :=
  a.xx * second u z 1 1 + a.xy * (second u z 1 Complex.I + second u z Complex.I 1) +
    a.yy * second u z Complex.I Complex.I

/-- A planar linear differential operator of order at most two with a potential term. -/
structure Operator where
  /-- Spatially varying coefficient of the second derivative in the real direction. -/
  xx : Plane
  /-- Spatially varying coefficient of each ordered mixed derivative. -/
  xy : Plane
  /-- Spatially varying coefficient of the second derivative in the imaginary direction. -/
  yy : Plane
  /-- Coefficient of the first derivative in the real direction. -/
  dx : Plane
  /-- Coefficient of the first derivative in the imaginary direction. -/
  dy : Plane
  /-- Potential multiplying the undifferentiated function. -/
  pot : Plane

/-- Freeze the coefficients of the second-order part at the point `z`. -/
def Operator.symbol (L : Operator) (z : ℂ) : Symbol := ⟨L.xx z, L.xy z, L.yy z⟩

/-- All coefficients of the operator are continuous at the origin. -/
structure Operator.Regular (L : Operator) : Prop where
  xx : ContinuousAt L.xx 0
  xy : ContinuousAt L.xy 0
  yy : ContinuousAt L.yy 0
  dx : ContinuousAt L.dx 0
  dy : ContinuousAt L.dy 0
  pot : ContinuousAt L.pot 0

/-- Apply the second-order operator, including the first-order and potential terms. -/
def Operator.apply (L : Operator) (u : Plane) (z : ℂ) : ℝ :=
  (L.symbol z).apply u z + (L.dx z * first u z 1 + L.dy z * first u z Complex.I) +
    L.pot z * u z

/-- The function solves the homogeneous equation on a neighborhood of zero. -/
def Operator.Solves (L : Operator) (u : Plane) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), L.apply u z = 0

variable {u p v : Plane} {k : ℕ} {F : Profile} {L : Operator}

lemma Operator.Solves.congr (h : L.Solves u) (e : u =ᶠ[𝓝 0] v) : L.Solves v := by
  have d := e.fderiv (𝕜 := ℝ)
  filter_upwards [h, e, d, d.fderiv (𝕜 := ℝ)] with z hz a b c
  unfold Operator.apply Symbol.apply first second at *
  rwa [a, b, c] at hz

lemma Division.slice (h : Division u k F) (r : ℝ) : ContDiff ℝ ∞ (F r) :=
  h.smooth.comp (show ContDiff ℝ ∞ (fun z : ℂ => (r, z)) by fun_prop)

lemma Division.d1 (h : Division u k F) (r : ℝ) (z x : ℂ) :
    r * first u (r • z) x = r ^ k * first (F r) z x := by
  have e : (fun z : ℂ => u (r • z)) = r ^ k • F r := funext (h.eqn r)
  have a := congrArg (fun w : Plane => fderiv ℝ w z x) e
  simp only [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at a
  exact a

lemma Division.d2 (h : Division u k F) (s : ContDiff ℝ ∞ u) (r : ℝ) (z x y : ℂ) :
    r ^ 2 * second u (r • z) x y = r ^ k * second (F r) z x y := by
  have e : (fun z : ℂ => u (r • z)) = r ^ k • F r := funext (h.eqn r)
  have a := congrArg (fun w : Plane => iteratedFDeriv ℝ 2 w z ![x, y]) e
  rw [iteratedFDeriv_comp_const_smul r (s.of_le (by simp)),
    iteratedFDeriv_const_smul_apply ((h.slice r).contDiffAt.of_le (by simp))] at a
  simpa [second, iteratedFDeriv_two_apply] using a

lemma Division.first_cont (h : Division u k F) (z x : ℂ) :
    Continuous (fun r => first (F r) z x) :=
  (Continuous.fderiv h.smooth continuous_const (by simp)).clm_apply continuous_const

lemma Division.second_cont (h : Division u k F) (z x y : ℂ) :
    Continuous (fun r => second (F r) z x y) := by
  have a : ContDiff ℝ ∞ (Function.uncurry (fun r => fderiv ℝ (F r))) := by
    have H : ContDiff ℝ ∞ (Function.uncurry (fun w : ℝ × ℂ => F w.1)) :=
      h.smooth.comp (show ContDiff ℝ ∞ (fun p : (ℝ × ℂ) × ℂ => (p.1.1, p.2)) by fun_prop)
    exact H.fderiv contDiff_snd (by simp)
  exact ((Continuous.fderiv a continuous_const (by simp)).clm_apply
    continuous_const).clm_apply continuous_const

/- Dividing the dilated equation by r^k leaves a factor r at first order
and r² at order zero. The same calculation works for k = 1. -/
/-- Rescaled operator on a profile, with low-order terms weighted by the scale and its square. -/
def Operator.dilated (L : Operator) (F : Profile) (z : ℂ) (r : ℝ) : ℝ :=
  (L.symbol (r • z)).apply (F r) z +
    r * (L.dx (r • z) * first (F r) z 1 + L.dy (r • z) * first (F r) z Complex.I) +
    r ^ 2 * L.pot (r • z) * F r z

lemma Operator.dilated_eq (L : Operator) (h : Division u k F) (s : ContDiff ℝ ∞ u)
    (z : ℂ) (r : ℝ) :
    r ^ k * L.dilated F z r = r ^ 2 * L.apply u (r • z) := by
  unfold Operator.dilated Operator.apply Symbol.apply
  rw [h.eqn r z]
  linear_combination
    -(L.symbol (r • z)).xx * h.d2 s r z 1 1 -
    (L.symbol (r • z)).xy * h.d2 s r z 1 Complex.I -
    (L.symbol (r • z)).xy * h.d2 s r z Complex.I 1 -
    (L.symbol (r • z)).yy * h.d2 s r z Complex.I Complex.I -
    r * L.dx (r • z) * h.d1 r z 1 - r * L.dy (r • z) * h.d1 r z Complex.I

lemma Operator.dilated_cont (a : L.Regular) (h : Division u k F) (z : ℂ) :
    ContinuousAt (L.dilated F z) 0 := by
  have g : ContinuousAt (fun r : ℝ => r • z) 0 := by fun_prop
  have c (w : Plane) (hw : ContinuousAt w 0) : ContinuousAt (fun r : ℝ => w (r • z)) 0 :=
    (show ContinuousAt w ((0 : ℝ) • z) by simpa using hw).comp (f := fun r : ℝ => r • z) g
  have d (x y : ℂ) := (h.second_cont z x y).continuousAt (x := 0)
  have b (x : ℂ) := (h.first_cont z x).continuousAt (x := 0)
  have f : Continuous (fun r => F r z) := h.smooth.continuous.comp
    (show Continuous (fun r : ℝ => (r, z)) by fun_prop)
  exact ((((c _ a.xx).mul (d 1 1)).add
    ((c _ a.xy).mul ((d 1 Complex.I).add (d Complex.I 1)))).add
    ((c _ a.yy).mul (d Complex.I Complex.I)) |>.add
    (continuousAt_id.mul (((c _ a.dx).mul (b 1)).add ((c _ a.dy).mul (b Complex.I))))).add
    (((continuousAt_id.pow 2).mul (c _ a.pot)).mul f.continuousAt)

/-- Freezing the principal part is a consequence of the actual differential
equation and finite-order ray limits. The limit need not be prescribed. -/
theorem freeze (a : L.Regular) (s : Smooth u) (sol : L.Solves u) (h : RayLimits u k p) :
    ContDiff ℝ ∞ p ∧ ∀ z, (L.symbol 0).apply p z = 0 := by
  obtain ⟨v, F, e, t, H, rfl⟩ := germ_division s h
  refine ⟨H.slice 0, ?_⟩
  intro z
  have T : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun r : ℝ => r • z) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have lim : Tendsto (L.dilated F z) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [T.eventually (sol.congr e), self_mem_nhdsWithin] with r hr hp
    have rp : 0 < r := hp
    apply mul_left_cancel₀ (pow_ne_zero k rp.ne')
    rw [L.dilated_eq H t, hr, mul_zero, mul_zero]
  have zero := tendsto_nhds_unique (L.dilated_cont a H z |>.continuousWithinAt.tendsto) lim
  simpa [Operator.dilated] using zero

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
