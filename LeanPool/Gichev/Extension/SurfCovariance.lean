/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfPiola

/-!
# Covariance of the Laplace–Beltrami operator in local coordinates
-/

@[expose] public section

/-!
Covariance of the Laplace--Beltrami operator under an oriented coordinate
change. The only metric transformation hypothesis is the ordinary
pullback formula for the three entries of the symmetric tensor.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real Coordinates
open scoped ContDiff

namespace MetricData

/-- At the point `z`, the metric matrix of `h` is obtained by pulling back `g` along `T`. -/
structure PullbackAt (g h : MetricData) (T : ℂ → ℂ) (z : ℂ) : Prop where
  e : h.E z = g.E (T z) * (a T z) ^ 2 + 2 * g.F (T z) * a T z * c T z + g.G (T z) * (c T z) ^ 2
  f : h.F z = g.E (T z) * a T z * b T z + g.F (T z) * (a T z * d T z + b T z * c T z) +
              g.G (T z) * c T z * d T z
  g' : h.G z = g.E (T z) * (b T z) ^ 2 + 2 * g.F (T z) * b T z * d T z + g.G (T z) * (d T z) ^ 2

/-- Near the origin, the metric `h` is the pullback of `g` by `T`. -/
def Pullback (g h : MetricData) (T : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), g.PullbackAt h T z

variable {g h : MetricData} {T : ℂ → ℂ} {z : ℂ} {u v : Plane}

lemma PullbackAt.det_eq (m : g.PullbackAt h T z) : h.det z = (J T z) ^ 2 * g.det (T z) := by
  rw [det, m.e, m.f, m.g', J, det]
  ring

lemma PullbackAt.vol_eq (m : g.PullbackAt h T z) (j : 0 < J T z) :
    h.vol z = J T z * g.vol (T z) := by
  rw [vol, m.det_eq, sqrt_mul (sq_nonneg _), Real.sqrt_sq j.le, vol]

private lemma first_row (A B C α β γ δ U V w : ℝ)
    (j : 0 < α * δ - γ * β) (n : 0 < w) :
    (A * β ^ 2 + 2 * B * β * δ + C * δ ^ 2) / ((α * δ - γ * β) * w) * (α * U + γ * V) +
    -(A * α * β + B * (α * δ + β * γ) + C * γ * δ) / ((α * δ - γ * β) * w) * (β * U + δ * V) =
    δ * (C / w * U + -B / w * V) - β * (-B / w * U + A / w * V) := by
  set t := α * δ - γ * β with ht
  have hn : t ≠ 0 := j.ne'
  field_simp
  rw [ht]
  ring

private lemma second_row (A B C α β γ δ U V w : ℝ)
    (j : 0 < α * δ - γ * β) (n : 0 < w) :
    -(A * α * β + B * (α * δ + β * γ) + C * γ * δ) / ((α * δ - γ * β) * w) * (α * U + γ * V) +
    (A * α ^ 2 + 2 * B * α * γ + C * γ ^ 2) / ((α * δ - γ * β) * w) * (β * U + δ * V) =
    α * (-B / w * U + A / w * V) - γ * (C / w * U + -B / w * V) := by
  set t := α * δ - γ * β with ht
  have hn : t ≠ 0 := j.ne'
  field_simp
  rw [ht]
  ring

/-- First component of the metric flux in the divergence formula. -/
def fluxX (g : MetricData) (u : Plane) := row g.A g.B u
/-- Second component of the metric flux in the divergence formula. -/
def fluxY (g : MetricData) (u : Plane) := row g.B g.C u

lemma PullbackAt.flux (m : g.PullbackAt h T z) (j : 0 < J T z) (n : 0 < g.vol (T z))
    (t : DifferentiableAt ℝ T z) (du : DifferentiableAt ℝ u (T z)) :
    h.fluxX (u ∘ T) z = P T (g.fluxX u) (g.fluxY u) z ∧
    h.fluxY (u ∘ T) z = Q T (g.fluxX u) (g.fluxY u) z := by
  unfold P Q fluxX fluxY row A B C
  rw [chainX t du, chainY t du, m.vol_eq j, m.e, m.f, m.g']
  exact ⟨first_row _ _ _ _ _ _ _ _ _ _ j n, second_row _ _ _ _ _ _ _ _ _ _ j n⟩

lemma diff_row {p q : Plane} (du : ContDiffAt ℝ 2 u z) (dp : ContDiffAt ℝ 1 p z)
    (dq : ContDiffAt ℝ 1 q z) : DifferentiableAt ℝ (row p q u) z :=
  ((dp.differentiableAt one_ne_zero).fun_mul (diff_first du 1)).fun_add
    ((dq.differentiableAt one_ne_zero).fun_mul (diff_first du Complex.I))

lemma Regular.flux (r : g.Regular) (s : ContDiffAt ℝ 2 u 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), 0 < g.vol z ∧ DifferentiableAt ℝ u z ∧
      DifferentiableAt ℝ (g.fluxX u) z ∧ DifferentiableAt ℝ (g.fluxY u) z := by
  filter_upwards [r.dvol.continuousAt.eventually (eventually_gt_nhds r.vol_pos),
    s.eventually (by simp), r.dA.eventually (by simp), r.dB.eventually (by simp),
    r.dC.eventually (by simp)] with z hz su sa sb sc
  exact ⟨hz, su.differentiableAt two_ne_zero, diff_row su sa sb, diff_row su sb sc⟩

theorem covariance (r : g.Regular) (m : g.Pullback h T)
    (s : SmoothMap T) (t : T 0 = 0) (o : 0 < jac T) (du : ContDiffAt ℝ 2 u 0) :
    h.laplace (u ∘ T) =ᶠ[𝓝 0] g.laplace u ∘ T := by
  have tt := (Filter.Eventually.self_of_nhds s.cont).tendsto
  rw [t] at tt
  have pos := J_pos s o
  have U := tt.eventually (r.flux du)
  have fluxes : ∀ᶠ z in 𝓝 (0 : ℂ),
      h.fluxX (u ∘ T) z = P T (g.fluxX u) (g.fluxY u) z ∧
      h.fluxY (u ∘ T) z = Q T (g.fluxX u) (g.fluxY u) z := by
    filter_upwards [s, m, pos, U] with z sz mz j u'
    exact mz.flux j u'.1 (sz.differentiableAt (by simp)) u'.2.1
  have ex : h.fluxX (u ∘ T) =ᶠ[𝓝 0] P T (g.fluxX u) (g.fluxY u) :=
    fluxes.mono fun _ h => h.1
  have ey : h.fluxY (u ∘ T) =ᶠ[𝓝 0] Q T (g.fluxX u) (g.fluxY u) :=
    fluxes.mono fun _ h => h.2
  filter_upwards [s, m, pos, U, ex.fderiv (𝕜 := ℝ), ey.fderiv (𝕜 := ℝ)] with z sz mz j u' x y
  have div : h.divergence (u ∘ T) z =
      J T z * g.divergence u (T z) := by
    refine Eq.trans ?_ (piola sz u'.2.2.1 u'.2.2.2)
    exact congrArg₂ (· + ·) (congrArg (fun A : ℂ →L[ℝ] ℝ => A 1) x)
      (congrArg (fun A : ℂ →L[ℝ] ℝ => A Complex.I) y)
  rw [laplace, div, mz.vol_eq j, mul_div_mul_left _ _ j.ne']
  rfl

lemma laplace_congr (g : MetricData) (e : u =ᶠ[𝓝 0] v) :
    g.laplace u =ᶠ[𝓝 0] g.laplace v := by
  have H (a b : Plane) : row a b u =ᶠ[𝓝 0] row a b v := by
    filter_upwards [e.fderiv (𝕜 := ℝ)] with z hz
    unfold row first
    rw [hz]
  filter_upwards [(H g.A g.B).fderiv (𝕜 := ℝ), (H g.B g.C).fderiv (𝕜 := ℝ)] with z x y
  unfold laplace divergence first
  rw [x, y]

end MetricData
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
