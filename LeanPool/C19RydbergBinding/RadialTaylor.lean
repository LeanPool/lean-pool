/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialKinetic
public import LeanPool.C19RydbergBinding.RadialTails

/-! # Radial Taylor bounds for the exact C19 stencil -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein Filter
open scoped BigOperators Topology
noncomputable section

/-- First derivative of the continuum radial shape. -/
def radialSlope (k b t : ℝ) : ℝ := (b - k * (1 + b * t)) * Real.exp (-k * t)

/-- Second derivative of the continuum radial shape. -/
def radialCurvature (k b t : ℝ) : ℝ := (k ^ 2 * (1 + b * t) - 2 * k * b) * Real.exp (-k * t)

private theorem real_exp_quadratic_remainder (x : ℝ) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ |x|^3 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
  have collapse : (∑ m ∈ Finset.range 3, (x : ℂ) ^ m / m.factorial) =
      ((1 + x + x ^ 2 / 2 : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [collapse, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [show Real.exp x - 1 - x - x ^ 2 / 2 = Real.exp x - (1 + x + x ^ 2 / 2) by ring]
  exact h

/-- Exponential envelope constant for the radial Taylor remainder. -/
def radialTaylorConstant (k b : ℝ) : ℝ :=
  8 * (radialEnvelope k b * k ^ 3 * Real.exp 1+|b| * k ^ 2)

/-- The exact radial shapes have a uniform bond remainder. The
polynomial prefactor is absorbed by the same exponential budget
used for the whole packet. -/
theorem radial_bond_taylor_bound (s k b : ℝ) (hs : 0 ≤ s) (hk : 0 < k) (mesh : k * s ≤ 1 / 2)
    (i : CubicSite) (d : C19Neighbor) :
    |radialShape k b s (infiniteGeometry.neighbor i d) - radialShape k b s i-
        (s * radialSlope k b (s * latticeRadius i)) * radialIncrement i d-
        (s ^ 2 * radialCurvature k b (s * latticeRadius i) / 2) * (radialIncrement i d) ^ 2|
      ≤ radialTaylorConstant k b * s ^ 3 * Real.exp (-k * (s * latticeRadius i) / 2) := by
  let t := s * latticeRadius i
  let ν := radialIncrement i d
  let h := s * ν
  let x := -k * h
  let P := 1 + b * t
  let e := Real.exp (-k * t / 2)
  have ht : 0 ≤ t := mul_nonneg hs (lattice_radius_nonnegative i)
  have hop : |h| ≤ 2 * s := by
    dsimp [h]
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (radial_increment_abs_le_two i d) hs).trans_eq (mul_comm _ _)
  have hx : |x| ≤ 2 * k * s := by
    dsimp [x]
    rw [abs_mul, abs_neg, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left hop hk.le).trans_eq (by ring)
  have hx₁ : |x| ≤ 1 := hx.trans (by linarith only [mesh])
  have quad := (real_exp_quadratic_remainder x).trans (mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg _) hx 3) (Real.exp_le_exp.2 hx₁) (Real.exp_pos _).le (by
      positivity))
  have linear : |Real.exp x - 1 - x| ≤ (2 * k * s) ^ 2 := (Real.abs_exp_sub_one_sub_id_le
    hx₁).trans (by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have decay : Real.exp (-k * t) ≤ e := by
    change Real.exp (-k * t) ≤ Real.exp (-k * t / 2)
    apply Real.exp_le_exp.2
    nlinarith only [mul_nonneg hk.le ht]
  have amp : |P| * Real.exp (-k * t) ≤ radialEnvelope k b * e := by
    have cap := radial_shape_decay k b s hk hs i
    change |P * Real.exp (-k * t)| ≤ radialEnvelope k b * e at cap
    simpa only [abs_mul, abs_of_pos (Real.exp_pos (-k * t))] using cap
  have argument : s * latticeRadius (infiniteGeometry.neighbor i d) = t + h := by
    dsimp [t, h, ν, radialIncrement]
    ring
  have identity :
      radialShape k b s (infiniteGeometry.neighbor i d) - radialShape k b s i-
        s * radialSlope k b t * ν - s ^ 2 * radialCurvature k b t / 2 * ν ^ 2 =
      Real.exp (-k * t) * (P * (Real.exp x - 1 - x - x ^ 2 / 2) + b * h * (Real.exp x - 1 - x))
        := by
    rw [radialShape, argument]
    change (1 + b * (t + h)) * Real.exp (-k * (t + h)) - P * Real.exp (-k * t)-
      s * radialSlope k b t * ν - s ^ 2 * radialCurvature k b t / 2 * ν ^ 2 = _
    rw [show -k * (t + h) = -k * t + x by dsimp [x]; ring, Real.exp_add]
    unfold radialSlope radialCurvature
    dsimp [P, x, h]
    ring
  change |radialShape k b s (infiniteGeometry.neighbor i d) - radialShape k b s i-
    s * radialSlope k b t * ν - s ^ 2 * radialCurvature k b t / 2 * ν ^ 2| ≤ radialTaylorConstant
      k b * s ^ 3 * e
  rw [identity, abs_mul, abs_of_pos (Real.exp_pos _)]
  have left := mul_le_mul amp quad (abs_nonneg _)
    (show 0 ≤ radialEnvelope k b * e by unfold radialEnvelope; positivity)
  have right := mul_le_mul (mul_le_mul decay hop (abs_nonneg _) (Real.exp_pos _).le)
    linear (abs_nonneg _) (by positivity : 0 ≤ e * (2 * s))
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans ?_
  simp only [abs_mul]
  calc
    _ = (|P| * Real.exp (-k * t))*|Real.exp x - 1 - x - x ^ 2 / 2|+
        |b| * (Real.exp (-k * t)*|h|) * |Real.exp x - 1 - x| := by ring
    _ ≤ (radialEnvelope k b * e) * ((2 * k * s) ^ 3 * Real.exp 1)+
        |b| * ((e * (2 * s)) * (2 * k * s) ^ 2) := by
      rw [mul_assoc |b|]
      exact add_le_add left (mul_le_mul_of_nonneg_left right (abs_nonneg b))
    _ = _ := by unfold radialTaylorConstant; ring

theorem radial_shape_kinetic_consistency (s k b : ℝ) (hs : 0 ≤ s) (hk : 0 < k)
    (mesh : k * s ≤ 1 / 2) (i : CubicSite) (far : 4 ≤ latticeRadius i) :
    |2 * radialKineticDifference (radialShape k b s) i+
        24 * (s * radialSlope k b (s * latticeRadius i)) / latticeRadius i+
        12 * (s ^ 2 * radialCurvature k b (s * latticeRadius i))| ≤
      480*|s * radialSlope k b (s * latticeRadius i)| / (latticeRadius i) ^ 2+
      480*|s ^ 2 * radialCurvature k b (s * latticeRadius i)| / latticeRadius i+
      48 * (radialTaylorConstant k b * s ^ 3 * Real.exp (-k * (s * latticeRadius i) / 2)) :=
  radial_kinetic_taylor_bound (radialShape k b s) i far _
    (s ^ 2 * radialCurvature k b (s * latticeRadius i)) _
    (radial_bond_taylor_bound s k b hs hk mesh i)

/-- Kinetic consistency error for the bare C19 radial stencil. -/
def bareRadialResidual (s k b : ℝ) (i : CubicSite) : ℝ :=
  2 * radialKineticDifference (radialShape k b s) i+
    24 * (s * radialSlope k b (s * latticeRadius i)) / latticeRadius i+
    12 * (s ^ 2 * radialCurvature k b (s * latticeRadius i))

/-- The local continuum terms cancel for either admissible radial
shape. Only the two radial coefficient equations are used. -/
theorem continuum_radial_coulomb_cancellation (k b g t : ℝ) (ht : 0 < t)
    (mode : Radial.Admissible 12 g k b) :
    -24 / t * radialSlope k b t - 12 * radialCurvature k b t+
      (12 * k ^ 2 - g / t) * ((1 + b * t) * Real.exp (-k * t)) = 0 := by
  obtain ⟨constantCoeff, linearCoeff⟩ := (Radial.eigenmode_iff 12 g k b).1 mode.2.1
  have factor : (24 * (k - b) - g) + b * (48 * k - g) * t = 0 := by
    linear_combination constantCoeff + t * linearCoeff
  calc
    _ = ((24 * (k - b) - g) + b * (48 * k - g) * t) * Real.exp (-k * t) / t := by
      unfold radialSlope radialCurvature
      field_simp [ht.ne']
      ring
    _ = _ := by rw [factor, zero_mul, zero_div]

theorem radial_derivative_decay (s k b : ℝ) (hs : 0 ≤ s) (hk : 0 < k) (i : CubicSite) :
    |radialSlope k b (s * latticeRadius i)| ≤
        (|b|+k * radialEnvelope k b) * Real.exp (-k * (s * latticeRadius i) / 2) ∧
      |radialCurvature k b (s * latticeRadius i)| ≤
        (k ^ 2 * radialEnvelope k b + 2 * k*|b|) * Real.exp (-k * (s * latticeRadius i) / 2) := by
  let t := s * latticeRadius i
  let e := Real.exp (-k * t / 2)
  have ht : 0 ≤ t := mul_nonneg hs (lattice_radius_nonnegative i)
  have decay : Real.exp (-k * t) ≤ e := by
    change Real.exp (-k * t) ≤ Real.exp (-k * t / 2)
    apply Real.exp_le_exp.2
    nlinarith only [mul_nonneg hk.le ht]
  have shape := radial_shape_decay k b s hk hs i
  change |(1 + b * t) * Real.exp (-k * t)| ≤ radialEnvelope k b * e at shape
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at shape
  constructor
  · change |(b - k * (1 + b * t)) * Real.exp (-k * t)| ≤ (|b|+k * radialEnvelope k b) * e
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le).trans ?_
    rw [abs_mul, abs_of_pos hk]
    have h := add_le_add (mul_le_mul_of_nonneg_left decay (abs_nonneg b))
      (mul_le_mul_of_nonneg_left shape hk.le)
    exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))
  · change |(k ^ 2 * (1 + b * t) - 2 * k * b) * Real.exp (-k * t)| ≤
      (k ^ 2 * radialEnvelope k b + 2 * k*|b|) * e
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k), abs_of_nonneg (show 0 ≤ 2 * k by positivity)]
    have h := add_le_add (mul_le_mul_of_nonneg_left shape (sq_nonneg k))
      (mul_le_mul_of_nonneg_left decay (show 0 ≤ 2 * k*|b| by positivity))
    exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))

/-- Upper envelope for the first difference of a radial profile along a bond. -/
def radialBondEnvelope (k b : ℝ) : ℝ :=
  2 * (|b|+k * radialEnvelope k b) + 2 * (k ^ 2 * radialEnvelope k b + 2 * k*|b|) +
    radialTaylorConstant k b

/-- A native bond difference of the radial packet already gains one
power of resolution, even at the source. -/
theorem radial_shape_bond_difference (s k b : ℝ) (hs : 0 ≤ s) (hk : 0 < k)
    (fine : k * s ≤ 1 / 2) (small : s ≤ 1) (i : CubicSite) (d : C19Neighbor) :
    |radialShape k b s (infiniteGeometry.neighbor i d) - radialShape k b s i| ≤
      radialBondEnvelope k b * s * Real.exp (-k * (s * latticeRadius i) / 2) := by
  let t := s * latticeRadius i
  let e := Real.exp (-k * t / 2)
  let ν := radialIncrement i d
  let S := |b|+k * radialEnvelope k b
  let Q := k ^ 2 * radialEnvelope k b + 2 * k*|b|
  let L := s * radialSlope k b t * ν
  let H := s ^ 2 * radialCurvature k b t / 2 * ν ^ 2
  let diff := radialShape k b s (infiniteGeometry.neighbor i d) - radialShape k b s i
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  have hS : 0 ≤ S := by dsimp [S, radialEnvelope]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q, radialEnvelope]; positivity
  have hT : 0 ≤ radialTaylorConstant k b := by
    unfold radialTaylorConstant radialEnvelope
    positivity
  have pow2 : s ^ 2 ≤ s := by simpa only [pow_two] using mul_le_of_le_one_left hs small
  have pow3 : s ^ 3 ≤ s := by
    nlinarith only [mul_le_mul_of_nonneg_left pow2 hs, pow2]
  have ⟨h₁, h₂⟩ := radial_derivative_decay s k b hs hk i
  have hν : |ν| ≤ 2 := radial_increment_abs_le_two i d
  have hν₂ : ν ^ 2 ≤ 4 := by
    have p := pow_le_pow_left₀ (abs_nonneg _) hν 2
    rw [sq_abs] at p
    norm_num at p
    exact p
  have left : |L| ≤ 2 * S * s * e := by
    simp only [L, abs_mul, abs_of_nonneg hs]
    have p := mul_le_mul (mul_le_mul_of_nonneg_left h₁ hs) hν (abs_nonneg _) (by positivity)
    exact p.trans_eq (by dsimp [S, e, t]; ring)
  have right : |H| ≤ 2 * Q * s * e := by
    dsimp only [H]
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ν), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_mul, abs_of_nonneg (sq_nonneg s)]
    have p := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (sq_nonneg s))
      (by norm_num : (0 : ℝ) ≤ 2)) hν₂ (sq_nonneg ν) (by positivity : 0 ≤ s ^ 2 * (Q * e) / 2)
    refine p.trans ?_
    have h := mul_le_mul_of_nonneg_left pow2 (show 0 ≤ 2 * Q * e by positivity)
    convert h using 1 <;> simp only [Q, e, t] <;> ring
  have rest : |diff - L - H| ≤ radialTaylorConstant k b * s * e :=
    (radial_bond_taylor_bound s k b hs hk fine i d).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow3 hT) e0)
  have sum := (abs_add_le (diff - L - H) (L + H)).trans
    (add_le_add rest ((abs_add_le L H).trans (add_le_add left right)))
  rw [show diff - L - H + (L + H) = diff by ring] at sum
  exact sum.trans_eq (by unfold radialBondEnvelope; dsimp [S, Q]; ring)

/-- Constant in the global envelope for the bare radial kinetic error. -/
def kineticEnvelopeConstant (k b : ℝ) : ℝ :=
  1920 * (|b|+k * radialEnvelope k b) + 960 * (k ^ 2 * radialEnvelope k b + 2 * k*|b|) +
    48 * radialTaylorConstant k b

/-- Dividing the square of the bare kinetic residual by the
binding-scale factor leaves an envelope summable over all shells. -/
theorem bare_radial_residual_square_bound (s k b : ℝ) (hs : 0 < s) (hk : 0 < k)
    (mesh : k * s ≤ 1 / 2) (i : CubicSite) (far : 4 ≤ latticeRadius i) :
    (bareRadialResidual s k b i) ^ 2 / s ≤
      3 * (kineticEnvelopeConstant k b) ^ 2 * kineticSquareEnvelope s k i := by
  let R := latticeRadius i
  let e := Real.exp (-k * (s * R) / 2)
  let S := |b|+k * radialEnvelope k b
  let Q := k ^ 2 * radialEnvelope k b + 2 * k*|b|
  let A := kineticEnvelopeConstant k b
  have hR : 0 < R := by dsimp [R]; linarith
  have hR₁ : 0 < 1 + R := by linarith
  have rone : 1 / R ≤ 2 / (1 + R) := by
    rw [div_le_div_iff₀ hR hR₁]
    nlinarith only [far]
  have rtwo : 1 / R ^ 2 ≤ 4 / (1 + R) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / R) rone 2
    norm_num [div_pow] at h
    simpa only [one_div] using h
  have hS : 0 ≤ S := by dsimp [S, radialEnvelope]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q, radialEnvelope]; positivity
  have hT : 0 ≤ radialTaylorConstant k b := by
    unfold radialTaylorConstant radialEnvelope
    positivity
  have hA : 0 ≤ A := by change 0 ≤ 1920 * S + 960 * Q + 48 * radialTaylorConstant k b; positivity
  obtain ⟨left, right⟩ := radial_derivative_decay s k b hs.le hk i
  have slope : |s * radialSlope k b (s * R)| ≤ s * (S * e) := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left left hs.le
  have curve : |s ^ 2 * radialCurvature k b (s * R)| ≤ s ^ 2 * (Q * e) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left right (sq_nonneg s)
  let B₁ := s / (1 + R) ^ 2
  let B₂ := s ^ 2 / (1 + R)
  let B₃ := s ^ 3
  have first : 480*|s * radialSlope k b (s * R)| / R ^ 2 ≤ A * e * B₁ := by
    have bound := mul_le_mul (mul_le_mul_of_nonneg_left slope (by norm_num : (0 : ℝ) ≤ 480))
      rtwo (by positivity) (by positivity : 0 ≤ 480 * (s * (S * e)))
    have hcoeff : 1920 * S ≤ A := by dsimp [A, kineticEnvelopeConstant, S, Q] at *; linarith
    calc
      _ ≤ (480 * (s * (S * e))) * (4 / (1 + R) ^ 2) := by simpa only [div_eq_mul_inv,
        one_mul] using bound
      _ = (1920 * S) * (e * B₁) := by dsimp [B₁]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcoeff (by dsimp [B₁, e]; positivity : 0 ≤ e * B₁)
        simpa only [mul_assoc] using h
  have second : 480*|s ^ 2 * radialCurvature k b (s * R)| / R ≤ A * e * B₂ := by
    have bound := mul_le_mul (mul_le_mul_of_nonneg_left curve (by norm_num : (0 : ℝ) ≤ 480))
      rone (by positivity) (by positivity : 0 ≤ 480 * (s ^ 2 * (Q * e)))
    have hcoeff : 960 * Q ≤ A := by dsimp [A, kineticEnvelopeConstant, S, Q] at *; linarith
    calc
      _ ≤ (480 * (s ^ 2 * (Q * e))) * (2 / (1 + R)) := by simpa only [div_eq_mul_inv,
        one_mul] using bound
      _ = (960 * Q) * (e * B₂) := by dsimp [B₂]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcoeff (by dsimp [B₂, e]; positivity : 0 ≤ e * B₂)
        simpa only [mul_assoc] using h
  have third : 48 * (radialTaylorConstant k b * s ^ 3 * e) ≤ A * e * B₃ := by
    have hcoeff : 48 * radialTaylorConstant k b ≤ A := by
      change 48 * radialTaylorConstant k b ≤ 1920 * S + 960 * Q + 48 * radialTaylorConstant k b
      linarith only [hS, hQ]
    have h := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ e * B₃ by dsimp [e, B₃]; positivity)
    convert h using 1 <;> dsimp [B₃] <;> ring
  have op := (radial_shape_kinetic_consistency s k b hs.le hk mesh i far).trans
    (add_le_add (add_le_add first second) third)
  change |bareRadialResidual s k b i| ≤ A * e * B₁ + A * e * B₂ + A * e * B₃ at op
  have p := pow_le_pow_left₀ (abs_nonneg _) op 2
  rw [sq_abs] at p
  have square : (A * e * B₁ + A * e * B₂ + A * e * B₃) ^ 2 ≤ 3 * A ^ 2 * (e ^ 2 * B₁ ^ 2 + e ^ 2
    * B₂ ^ 2 + e ^ 2 * B₃ ^ 2) := by
    nlinarith only [sq_nonneg (A * e * B₁ - A * e * B₂), sq_nonneg (A * e * B₁ - A * e * B₃),
      sq_nonneg (A * e * B₂ - A * e * B₃)]
  have eEq : e ^ 2 = radialDecay (k * s) i := by
    dsimp [e, R, radialDecay]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have damp : e ^ 2 ≤ 1 := by
    rw [eEq]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (mul_nonneg hk.le hs.le)) (lattice_radius_nonnegative _))
  have b₁ : e ^ 2 * B₁ ^ 2 ≤ B₁ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) damp
  have scaled := mul_le_mul_of_nonneg_left b₁ (show 0 ≤ 3 * A ^ 2 by positivity)
  apply (div_le_iff₀ hs).2
  refine (p.trans square).trans ?_
  have sum : 3 * A ^ 2 * (e ^ 2 * B₁ ^ 2 + e ^ 2 * B₂ ^ 2 + e ^ 2 * B₃ ^ 2) ≤
      3 * A ^ 2 * (B₁ ^ 2 + e ^ 2 * B₂ ^ 2 + e ^ 2 * B₃ ^ 2) := by nlinarith only [scaled]
  refine sum.trans_eq ?_
  rw [eEq]
  dsimp [kineticSquareEnvelope, B₁, B₂, B₃, R]
  field_simp [hR₁.ne']
  ring

/-- Away from the fixed cusp patch, summing the bare radial kinetic
residual over all sites gives zero in the refined binding limit. -/
theorem bare_radial_residual_exterior_limit (s : ℕ → ℝ) (k b : ℝ) (hk : 0 < k)
    (mesh : Tendsto s atTop (𝓝 0)) (hs : ∀ n, 0 < s n) (small : ∀ n, k * s n ≤ 1 / 2) :
    (∀ n, Summable (fun i : CubicSite => if 4 ≤ latticeRadius i then
      (bareRadialResidual (s n) k b i) ^ 2 / (s n) else 0)) ∧
      Tendsto (fun n => ∑' i : CubicSite, if 4 ≤ latticeRadius i then
      (bareRadialResidual (s n) k b i) ^ 2 / (s n) else 0) atTop (𝓝 0) := by
  let A := 3 * (kineticEnvelopeConstant k b) ^ 2
  let U := ∑' i : CubicSite, 1 / (1 + latticeRadius i) ^ 4
  have limit : Tendsto (fun n => A * (s n * U + 26 * ((s n) ^ 3 + (s n) ^ 2 / k)+
      (1248 * Real.exp (1 / 2) / k ^ 3) * (s n) ^ 2)) atTop (𝓝 0) := by
    have h₁ := mesh.mul_const U
    have h₂ := ((mesh.pow 3).add ((mesh.pow 2).div_const k)).const_mul (26 : ℝ)
    have h₃ := (mesh.pow 2).const_mul (1248 * Real.exp (1 / 2) / k ^ 3)
    simpa using ((h₁.add h₂).add h₃).const_mul A
  have each (n : ℕ) (i : CubicSite) :
      0 ≤ if 4 ≤ latticeRadius i then (bareRadialResidual (s n) k b i) ^ 2 / s n else 0 := by
    split
    · exact div_nonneg (sq_nonneg _) (hs n).le
    · exact le_rfl
  suffices h : ∀ n, Summable (fun i : CubicSite => if 4 ≤ latticeRadius i then
      (bareRadialResidual (s n) k b i) ^ 2 / (s n) else 0) ∧
      (∑' i : CubicSite, if 4 ≤ latticeRadius i then
        (bareRadialResidual (s n) k b i) ^ 2 / (s n) else 0) ≤
      A * (s n * U + 26 * ((s n) ^ 3 + (s n) ^ 2 / k) + (1248 * Real.exp (1 / 2) / k ^ 3) * (s n)
        ^ 2) from
    ⟨fun n => (h n).1, squeeze_zero (fun n => tsum_nonneg (each n)) (fun n => (h n).2) limit⟩
  intro n
  have upper := kinetic_square_envelope_sum (s n) k (hs n) hk (by linarith [small n])
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have envelope (i : CubicSite) :
      (if 4 ≤ latticeRadius i then (bareRadialResidual (s n) k b i) ^ 2 / s n else 0) ≤
        A * kineticSquareEnvelope (s n) k i := by
    by_cases hi : 4 ≤ latticeRadius i
    · rw [ite_eq_left hi]
      exact bare_radial_residual_square_bound (s n) k b (hs n) hk (small n) i hi
    · rw [ite_eq_right hi]
      unfold kineticSquareEnvelope radialDecay
      positivity [lattice_radius_nonnegative i, (hs n).le]
  have sum := (upper.1.mul_left A).of_nonneg_of_le (each n) envelope
  refine ⟨sum, (sum.tsum_le_tsum envelope (upper.1.mul_left A)).trans ?_⟩
  rw [upper.1.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left upper.2 hA

end
end Rydberg.Quiet
