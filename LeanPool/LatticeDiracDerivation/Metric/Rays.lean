/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Frozen
public import LeanPool.LatticeDiracDerivation.Metric.MassSplit
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Directional constraints on the optical interval -/

@[expose] public section
namespace LeanMetric.Rays
open Filter Topology
noncomputable section

/-- A is the squared lapse and B the isotropic spatial factor. On the
static geodesic shell p²/B − E²/A = −M, M is squared rest mass.
The projected Hamiltonian has p² = B(E²/A − M). -/
def jacobi (E2 M A B : ℝ) := B * (E2 / A - M)

theorem massShell (E2 M A B P : ℝ) (hb : B ≠ 0) :
    P / B - E2 / A = -M ↔ P = jacobi E2 M A B := by
  unfold jacobi
  rw [sub_eq_iff_eq_add,div_eq_iff hb]
  constructor <;> intro h <;> linarith

/-- One component of the momentum equation after changing parameter
by dσ = dλ/B. The other spatial components obey the same identity. -/
theorem projectedForce (E2 M A B P a b : ℝ) (ha : A ≠ 0) (hb : B ≠ 0)
    (shell : P = jacobi E2 M A B) :
    -B / 2 * (E2 * a / A ^ 2 - P * b / B ^ 2) = (b * (E2 / A - M) - B * E2 * a / A ^ 2) / 2 := by
  rw [shell]
  unfold jacobi
  field_simp
  ring

/-- At infinity the kinetic load is K>0 and the total squared energy
is K+M. The fractional momentum derivative depends on M/K. -/
theorem metricSlope {A B : ℝ → ℝ} {a b K M : ℝ}
    (hA : HasDerivAt A (-2 * a) 0) (hB : HasDerivAt B (2 * b) 0)
    (eA : A 0 = 1) (eB : B 0 = 1) (hk : 0 < K) :
    HasDerivAt (fun d => jacobi (K + M) M (A d) (B d) / K)
      (2 * (a + b + a * (M / K))) 0 := by
  have h := (hB.mul (((hasDerivAt_const (0:ℝ) (K+M)).div hA
    (by simp [eA])).sub_const M)).div_const K
  unfold jacobi
  convert h using 1
  simp only [Pi.div_apply,eA,eB]
  field_simp
  ring

/-- Unit exterior dent. The variables U and V are derivatives of F
at fixed absolute frequency on each separated branch. Here the temporal
matter load m equals F/2 = K/722. Each momentum response is F'/(2F).
This slope concerns the square root of the spatial symbol. -/
theorem exteriorBend (m k U V : ℝ) (pm : 0 < m) (pk : 0 < k) (diff : m ≠ k)
    (light : ((1 / 2) * (2 * k) - (1 / 2) * k - (1 / 2 + 0) * m) * U +
      fixedLoadTerm (1 / 2) 0 m k (2 * k) (-1) 0 1 0 = 0)
    (matter : ((1 / 2) * (2 * m) - (1 / 2) * k - (1 / 2 + 0) * m) * V +
      fixedLoadTerm (1 / 2) 0 m k (2 * m) (-1) 0 1 0 = 0) :
    U / (4 * k) = 0 ∧ V / (4 * m) = 1 + 361 / (722 * m) := by
  obtain ⟨u,v⟩ := exteriorSplit m k 1 U V diff light matter
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

/-- Direct route using the normalized continuum vacuum equations.
Allow an arbitrary differentiable frequency and momentum shell with
the specified first variations of the load and spatial factor. -/
theorem shellSlope {C R P : ℝ → ℝ} {K M E2 c m : ℝ}
    (hc : HasDerivAt C (-2 * c) 0) (hr : HasDerivAt R (-2 * m) 0)
    (hp : DifferentiableAt ℝ P 0) (base : C 0 = 1) (kin : P 0 = K) (hk : 0 < K)
    (rest : R 0 = M)
    (shell : ∀ᶠ d in 𝓝 (0 : ℝ), C d * P d + R d = E2) :
    E2 = K + M ∧ deriv P 0 / (2 * K) = c + m / K := by
  have at0 := shell.self_of_nhds
  rw [base,kin,rest,one_mul] at at0
  have eq := ((hc.mul hp.hasDerivAt).add hr).unique
    ((hasDerivAt_const (0:ℝ) E2).congr_of_eventuallyEq shell)
  rw [base,kin] at eq
  refine ⟨at0.symm,?_⟩
  field_simp
  linarith

/-- Two distinct massive energies fix both metric coefficients, regardless
of whether the radial clock was imposed. -/
theorem twoSpeeds {a b u v : ℝ} (diff : u ≠ v)
    (one : a + b + a * u = 1 + u) (two : a + b + a * v = 1 + v) :
    a = 1 ∧ b = 0 := by
  have h : (u-v)*(a-1) = 0 := by linear_combination one-two
  have := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr diff))
  subst a
  exact ⟨rfl,by linarith⟩

theorem noSharedBending {u v : ℝ} (diff : u ≠ v) :
    ¬ ∃ a b : ℝ, a + b = 0 ∧ a + b + a * u = 1 + u ∧ a + b + a * v = 1 + v := by
  rintro ⟨a,b,light,one,two⟩
  obtain ⟨rfl,rfl⟩ := twoSpeeds diff one two
  linarith

/-- One massive speed alone could have given a false positive. -/
theorem singleSpeedFit {u : ℝ} (hu : 0 < u) :
    ∃ a b : ℝ, a + b = 0 ∧ a + b + a * u = 1 + u := by
  refine ⟨(1+u)/u,-((1+u)/u),by ring,?_⟩
  rw [add_neg_cancel,zero_add,div_mul_cancel₀ _ hu.ne']

/-- Unit incoming slope in the longitudinal coordinate, zero incoming
transverse slope at z = -L. The correction is signed toward smaller b. -/
def offset (c μ b L z : ℝ) :=
  -(c * μ / b) * (Real.sqrt (b ^ 2 + z ^ 2) - Real.sqrt (b ^ 2 + L ^ 2) +
    (z + L) * L / Real.sqrt (b ^ 2 + L ^ 2))

/-- Transverse slope of the weak-field ray profile with initial slope zero at `z = -L`. -/
def heading (c μ b L z : ℝ) :=
  -(c * μ / b) * (z / Real.sqrt (b ^ 2 + z ^ 2) + L / Real.sqrt (b ^ 2 + L ^ 2))

theorem incoming (c μ b L : ℝ) :
    offset c μ b L (-L) = 0 ∧ heading c μ b L (-L) = 0 := by
  simp [offset,heading,neg_div]

theorem pathDerivative (c μ b L z : ℝ) (hb : 0 < b) :
    HasDerivAt (offset c μ b L) (heading c μ b L z) z ∧
    HasDerivAt (heading c μ b L) (-(c * μ * b) / (Real.sqrt (b ^ 2 + z ^ 2)) ^ 3) z := by
  have p : 0 < b^2+z^2 := by positivity
  have q : 0 < b^2+L^2 := by positivity
  have root := (((hasDerivAt_id' z).pow 2).const_add (b^2)).sqrt p.ne'
  constructor
  · have h := (((root.sub_const (Real.sqrt (b^2+L^2))).add
      (((hasDerivAt_id' z).add_const L).mul_const L |>.div_const
      (Real.sqrt (b^2+L^2)))).const_mul (-(c*μ/b)))
    unfold offset heading
    convert h using 1
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [(Real.sqrt_pos.mpr p).ne',(Real.sqrt_pos.mpr q).ne']
  · have h := (((hasDerivAt_id' z).div root (Real.sqrt_pos.mpr p).ne').add_const
      (L/Real.sqrt (b^2+L^2))).const_mul (-(c*μ/b))
    unfold heading
    convert h using 1
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [(Real.sqrt_pos.mpr p).ne']
    ring_nf
    rw [Real.sq_sqrt p.le]
    ring

/-- On the exterior the weak matter operator is H - s(DH+HD).
A monochromatic incident solution splits the source into a local change
and a radiating term. No assumption that H commutes with D. -/
theorem stationarySource {V : Type} [AddCommGroup V] [Module ℂ V]
    (H D : V →ₗ[ℂ] V) (U : V) (E : ℂ) (mode : H U = E • U) :
    D (H U) + H (D U) = (H (D U) - E • D U) + (2 * E) • D U := by
  rw [mode, map_smul, mul_smul, two_smul]
  abel

/-- The signed exit heading using the same inverse-radius integral as
the previous FlatClock calculation. -/
theorem exitHeading (c μ b L : ℝ) :
    heading c μ b L L = -(2 * c * μ / b) * (L / Real.sqrt (b ^ 2 + L ^ 2)) := by
  unfold heading
  ring

/-- Use z as the longitudinal coordinate. If P is the squared spatial
momentum, the projected Hamilton equations in this parameter give
dp_y/dz = P_y/(2 p_z) and dp_z/dz = P_z/(2 p_z). -/
theorem graphEquation {py pz : ℝ → ℝ} {z P Py Pz : ℝ}
    (forward : 0 < pz z) (shell : P = py z ^ 2 + pz z ^ 2)
    (hy : HasDerivAt py (Py / (2 * pz z)) z)
    (hz : HasDerivAt pz (Pz / (2 * pz z)) z) :
    HasDerivAt (fun x => py x / pz x)
      ((1 + (py z / pz z) ^ 2) * (Py - (py z / pz z) * Pz) / (2 * P)) z := by
  have pos : 0 < P := by rw [shell]; positivity
  convert hy.div hz forward.ne' using 1
  field_simp
  rw [shell]
  ring

/-- All path and slope variations inside the gradient multiply the
source strength. At zero strength only the straight path contributes.
W is the derivative of log(P) with respect to dent, divided by two. -/
theorem firstTurn {y slope W : ℝ → ℝ} {b c : ℝ} (z : ℝ) (hb : 0 < b)
    (hy : ContinuousAt y 0) (hs : ContinuousAt slope 0) (hw : ContinuousAt W 0)
    (initial : y 0 = b) (level : slope 0 = 0) (load : W 0 = c) :
    HasDerivAt (fun μ => μ * (-(1 + (slope μ) ^ 2) * W μ * (y μ - slope μ * z) /
        (Real.sqrt ((y μ) ^ 2 + z ^ 2)) ^ 3))
      (-(c * b) / (Real.sqrt (b ^ 2 + z ^ 2)) ^ 3) 0 := by
  let f := fun μ => -(1+(slope μ)^2)*W μ*(y μ-slope μ*z) /
        (Real.sqrt ((y μ)^2+z^2))^3
  have cf : ContinuousAt f 0 := by
    have hn : (Real.sqrt (y 0 ^ 2 + z ^ 2))^3 ≠ 0 := by rw [initial]; positivity
    unfold f
    fun_prop (disch := assumption)
  have e : HasDerivAt (fun μ => μ * f μ) (f 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (cf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    simp [smul_eq_mul,hn]
  simpa [f,initial,level,load] using e

/-- A common optical intercept and any one common mass correction would
still predict the same intercept at two massive energies. -/
theorem freeMassMismatch {u v : ℝ} (diff : u ≠ v) :
    ¬ ∃ I J : ℝ, I = 0 ∧ I + J * u = 1 + u ∧ I + J * v = 1 + v := by
  rintro ⟨I,J,h,e₁,e₂⟩
  apply noSharedBending diff
  exact ⟨J,I-J,by linarith,by linarith,by linarith⟩

/-- Uniqueness of the linearized path for the specified incoming ray.
Differentiability in source strength must be supplied by the ray model. -/
theorem uniqueFirstPath {y s : ℝ → ℝ} {b : ℝ} (c L : ℝ) (hb : 0 < b)
    (y₀ : y (-L) = 0) (s₀ : s (-L) = 0)
    (hy : ∀ z, HasDerivAt y (s z) z)
    (hs : ∀ z, HasDerivAt s (-(c * 1 * b) / (Real.sqrt (b ^ 2 + z ^ 2)) ^ 3) z) :
    ∀ z, y z = offset c 1 b L z ∧ s z = heading c 1 b L z := by
  have same (f g v : ℝ → ℝ) (fv : ∀ z, HasDerivAt f (v z) z)
      (gv : ∀ z, HasDerivAt g (v z) z) (init : f (-L) = g (-L)) (z : ℝ) :
      f z = g z := by
    have zero (x : ℝ) : HasDerivAt (fun u => f u - g u) 0 x := by
      have hx := (fv x).sub (gv x)
      rw [sub_self] at hx
      exact hx
    have e := is_const_of_deriv_eq_zero (fun x => (zero x).differentiableAt)
      (fun x => (zero x).deriv) z (-L)
    exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr init))
  obtain ⟨i,j⟩ := incoming c 1 b L
  have h := same s (heading c 1 b L) _ hs (fun z => (pathDerivative c 1 b L z hb).2)
    (s₀.trans j.symm)
  intro z
  refine ⟨same y (offset c 1 b L) s hy (fun u => ?_) (y₀.trans i.symm) z,h z⟩
  rw [h]
  exact (pathDerivative c 1 b L u hb).1

/-- Convert the coefficient obstruction into a test of actual signed
exit headings at a common nonzero impact and nontrivial flight length. -/
theorem threePaths {b L u v : ℝ} (hb : 0 < b) (hl : 0 < L) (diff : u ≠ v) :
    ¬ ∃ a h : ℝ,
      heading (a + h) 1 b L L = heading 0 1 b L L ∧
      heading (a + h + a * u) 1 b L L = heading (1 + u) 1 b L L ∧
      heading (a + h + a * v) 1 b L L = heading (1 + v) 1 b L L := by
  have recover {x y : ℝ} (e : heading x 1 b L L = heading y 1 b L L) : x = y := by
    rw [exitHeading,exitHeading] at e
    have pos : 0 < L/Real.sqrt (b^2+L^2) := by positivity
    have := mul_right_cancel₀ pos.ne' e
    field_simp at this
    linarith
  rintro ⟨a,h,c,p,q⟩
  exact noSharedBending diff ⟨a,h,recover c,recover p,recover q⟩

end
end LeanMetric.Rays
