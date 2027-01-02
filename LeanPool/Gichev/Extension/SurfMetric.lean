/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfOrder
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A metric in local coordinates and its Laplace–Beltrami operator
-/

@[expose] public section

/-!
Coordinate formula for a Riemannian metric E dx² + 2F dx dy + G dy².
We start with the divergence expression for the Laplace--Beltrami operator,
including the volume density in both places.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real InnerProductSpace Laplacian
open scoped ContDiff

/-- A symmetric two-dimensional metric tensor specified by three coefficient functions. -/
structure MetricData where
  /-- Metric coefficient on the real coordinate vector paired with itself. -/
  E : Plane
  /-- Metric coefficient pairing the real and imaginary coordinate vectors. -/
  F : Plane
  /-- Metric coefficient on the imaginary coordinate vector paired with itself. -/
  G : Plane

namespace MetricData

/-- Determinant of the metric matrix in local coordinates. -/
def det (g : MetricData) (z : ℂ) := g.E z * g.G z - g.F z ^ 2
/-- Area density given by the square root of the metric determinant. -/
def vol (g : MetricData) (z : ℂ) := √(g.det z)
/-- First diagonal entry of the inverse metric multiplied by the area density. -/
def A (g : MetricData) (z : ℂ) := g.G z / g.vol z
/-- Mixed entry of the inverse metric multiplied by the area density. -/
def B (g : MetricData) (z : ℂ) := -g.F z / g.vol z
/-- Second diagonal entry of the inverse metric multiplied by the area density. -/
def C (g : MetricData) (z : ℂ) := g.E z / g.vol z

/-- Pair the row of coefficients `(a, b)` with the coordinate gradient of `u`. -/
def row (a b u : Plane) (z : ℂ) := a z * first u z 1 + b z * first u z Complex.I
/-- Coordinate divergence of the metric flux of `u`. -/
def divergence (g : MetricData) (u : Plane) (z : ℂ) :=
  first (row g.A g.B u) z 1 + first (row g.B g.C u) z Complex.I

/-- Laplace–Beltrami operator in divergence form, normalized by area density. -/
def laplace (g : MetricData) (u : Plane) (z : ℂ) := g.divergence u z / g.vol z

/-- At zero the metric has continuously differentiable entries and a positive definite matrix. -/
structure Regular (g : MetricData) : Prop where
  e : ContDiffAt ℝ 1 g.E 0
  f : ContDiffAt ℝ 1 g.F 0
  g' : ContDiffAt ℝ 1 g.G 0
  pos : 0 < g.E 0
  det : 0 < g.det 0

/-- The Laplace–Beltrami operator sends the germ to `-μ` times itself near the origin. -/
def Eigen (g : MetricData) (u : Plane) (μ : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), g.laplace u z + μ * u z = 0

/-- The function is twice continuously differentiable at zero and harmonic near zero. -/
def Harmonic (g : MetricData) (u : Plane) : Prop :=
  ContDiffAt ℝ 2 u 0 ∧ g.laplace u =ᶠ[𝓝 0] 0

/-- Expand the eigenvalue equation multiplied by the area density in local coordinates. -/
def operator (g : MetricData) (μ : ℝ) : Operator where
  xx := g.A
  xy := g.B
  yy := g.C
  dx := fun z => first g.A z 1 + first g.B z Complex.I
  dy := fun z => first g.B z 1 + first g.C z Complex.I
  pot := fun z => μ * g.vol z

variable {g : MetricData} {u a b : Plane} {z : ℂ} {μ ν : ℝ}

lemma Regular.dvol (h : g.Regular) : ContDiffAt ℝ 1 g.vol 0 := by
  have d : ContDiffAt ℝ 1 g.det 0 := (h.e.mul h.g').sub (h.f.pow 2)
  exact d.sqrt h.det.ne'

lemma Regular.vol_pos (h : g.Regular) : 0 < g.vol 0 := Real.sqrt_pos.mpr h.det
lemma Regular.dA (h : g.Regular) : ContDiffAt ℝ 1 g.A 0 := h.g'.div h.dvol h.vol_pos.ne'
lemma Regular.dB (h : g.Regular) : ContDiffAt ℝ 1 g.B 0 := h.f.neg.div h.dvol h.vol_pos.ne'
lemma Regular.dC (h : g.Regular) : ContDiffAt ℝ 1 g.C 0 := h.e.div h.dvol h.vol_pos.ne'

lemma Regular.op (h : g.Regular) (μ : ℝ) : (g.operator μ).Regular := by
  have d (a : Plane) (ha : ContDiffAt ℝ 1 a 0) (x : ℂ) :
      ContinuousAt (fun z => first a z x) 0 :=
    (ha.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  exact ⟨h.dA.continuousAt, h.dB.continuousAt, h.dC.continuousAt,
    (d _ h.dA 1).add (d _ h.dB Complex.I), (d _ h.dB 1).add (d _ h.dC Complex.I),
    continuousAt_const.mul h.dvol.continuousAt⟩

lemma Regular.positive (h : g.Regular) (μ : ℝ) : ((g.operator μ).symbol 0).Positive := by
  have p : 0 < g.E 0 * g.G 0 - g.F 0 ^ 2 := h.det
  have q : 0 < g.G 0 := pos_of_mul_pos_right
    (by nlinarith [sq_nonneg (g.F 0)] : 0 < g.E 0 * g.G 0) h.pos.le
  refine ⟨div_pos q h.vol_pos, ?_⟩
  change 0 < g.G 0 / g.vol 0 * (g.E 0 / g.vol 0) - (-g.F 0 / g.vol 0) ^ 2
  rw [div_mul_div_comm, div_pow, neg_sq, ← pow_two, ← sub_div, mul_comm (g.G 0)]
  exact div_pos h.det (pow_pos h.vol_pos _)

lemma Regular.common (h : g.Regular) (μ ν : ℝ) :
    (g.operator μ).Common (g.operator ν) := by
  refine ⟨_, h.positive μ, 1, 1, one_ne_zero, one_ne_zero, ?_, ?_⟩ <;>
    simp [operator, Operator.symbol, Symbol.scale]

lemma derivative_first (d : ContDiffAt ℝ 2 u z) (x y : ℂ) :
    first (fun t => first u t y) z x = second u z x y := by
  have h := (d.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt one_ne_zero
  unfold first second
  rw [fderiv_clm_apply h (differentiableAt_const y)]
  simp

lemma derivative_row (d : ContDiffAt ℝ 2 u z) (da : ContDiffAt ℝ 1 a z)
    (db : ContDiffAt ℝ 1 b z) (x : ℂ) :
    first (row a b u) z x =
      a z * second u z x 1 + first u z 1 * first a z x +
      (b z * second u z x Complex.I + first u z Complex.I * first b z x) := by
  have h := (d.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt one_ne_zero
  have ha := da.differentiableAt one_ne_zero
  have hb := db.differentiableAt one_ne_zero
  have D (y : ℂ) : DifferentiableAt ℝ (fun t => fderiv ℝ u t y) z :=
    h.clm_apply (differentiableAt_const y)
  rw [← derivative_first d, ← derivative_first d]
  unfold row first
  rw [fderiv_fun_add (ha.fun_mul (D 1)) (hb.fun_mul (D Complex.I)), fderiv_fun_mul ha (D 1),
    fderiv_fun_mul hb (D Complex.I)]
  simp

lemma Regular.expand (h : g.Regular) (d : ContDiffAt ℝ 2 u 0) (μ : ℝ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (g.operator μ).apply u z =
      g.vol z * (g.laplace u z + μ * u z) := by
  filter_upwards [h.dA.eventually (by simp), h.dB.eventually (by simp),
    h.dC.eventually (by simp), d.eventually (by simp),
    h.dvol.continuousAt.eventually_ne h.vol_pos.ne'] with z da db dc du n
  rw [laplace, mul_add, mul_div_cancel₀ _ n, divergence, derivative_row du da db,
    derivative_row du db dc]
  simp only [Operator.apply, Operator.symbol, Symbol.apply, operator]
  ring

lemma Eigen.solves (e : g.Eigen u μ) (r : g.Regular) (s : ContDiffAt ℝ 2 u 0) :
    (g.operator μ).Solves u := by
  filter_upwards [e, r.expand s μ] with z h a
  rw [a, h, mul_zero]

end MetricData
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
