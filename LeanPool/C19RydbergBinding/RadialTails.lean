/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialSummation

/-! # Square summability and radial tail estimates -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein
open scoped BigOperators
noncomputable section

/-- Uniform constant in the exponential upper bound on a radial profile. -/
def radialEnvelope (k b : ℝ) : ℝ := 1 + 2*|b|/k

theorem radial_shape_decay (k b s : ℝ) (hk : 0 < k) (hs : 0 ≤ s) (i : CubicSite) :
    |radialShape k b s i| ≤ radialEnvelope k b * Real.exp (-k * (s * latticeRadius i) / 2) := by
  let t := s * latticeRadius i
  let u := k * t / 2
  have ht : 0 ≤ t := mul_nonneg hs (lattice_radius_nonnegative i)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have product : u * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp u]
  have scaled : t * Real.exp (-u) ≤ 2 / k := by
    apply (le_div_iff₀ hk).2
    dsimp [u] at product
    nlinarith only [product]
  have dry : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hu)
  have add := abs_add_le (1 : ℝ) (b * t)
  rw [abs_one, abs_mul, abs_of_nonneg ht] at add
  have h := mul_le_mul_of_nonneg_right add (Real.exp_pos (-u)).le
  have hp := mul_le_mul_of_nonneg_left scaled (abs_nonneg b)
  have gel : |1 + b * t| * Real.exp (-u) ≤ radialEnvelope k b := by
    calc
      _ ≤ _ := h
      _ = Real.exp (-u)+|b| * (t * Real.exp (-u)) := by ring
      _ ≤ 1+|b| * (2 / k) := add_le_add dry hp
      _ = _ := by unfold radialEnvelope; ring
  change |(1 + b * t) * Real.exp (-k * t)| ≤ radialEnvelope k b * Real.exp (-k * t / 2)
  have hexp : Real.exp (-k * t) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, hexp, show -k * t / 2 = -u by dsimp [u]; ring,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right gel (Real.exp_pos _).le

/-- Radial trial value with the cubic-lattice volume normalization. -/
def radialSampleValue (s k b : ℝ) (i : CubicSite) : ℂ :=
  ((s * Real.sqrt s) * radialShape k b s i : ℝ)

theorem radial_sample_value_sq_le (s k b : ℝ) (hs : 0 ≤ s) (hk : 0 < k) (i : CubicSite) :
    Complex.normSq (radialSampleValue s k b i) ≤
      s ^ 3 * (radialEnvelope k b) ^ 2 * radialDecay (k * s) i := by
  have shape := radial_shape_decay k b s hk hs i
  have power := pow_le_pow_left₀ (abs_nonneg _) shape 2
  rw [sq_abs, mul_pow, pow_two (Real.exp _), ← Real.exp_add] at power
  have re : -k * (s * latticeRadius i) / 2 + -k * (s * latticeRadius i) / 2 =
      -(k * s) * latticeRadius i := by ring
  rw [re] at power
  have hscale : (s * Real.sqrt s) ^ 2 = s ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hs]
    ring
  have h := mul_le_mul_of_nonneg_left power (pow_nonneg hs 3)
  change Complex.normSq (((s * Real.sqrt s) * radialShape k b s i : ℝ) : ℂ) ≤ _
  rw [Complex.normSq_ofReal, ← pow_two, mul_pow, hscale]
  simpa only [radialDecay, mul_assoc] using h

/-- Both radial coefficient shapes have honest square-summable
samples on the full lattice for every sufficiently fine mesh. -/
theorem radial_sample_value_summable (s k b : ℝ) (hs : 0 < s) (hk : 0 < k) (mesh : k * s ≤ 1) :
    Summable (fun i => Complex.normSq (radialSampleValue s k b i)) := by
  have h := (radial_decay_sum (k * s) (mul_pos hk hs) mesh).1
  exact (h.mul_left (s ^ 3 * (radialEnvelope k b) ^ 2)).of_nonneg_of_le
    (fun i => Complex.normSq_nonneg _) (radial_sample_value_sq_le s k b hs.le hk)

/-- Square-summable radial trial on all lattice sites. -/
def fullRadialSample (s k b : ℝ) (hs : 0 < s) (hk : 0 < k) (mesh : k * s ≤ 1) : L2 :=
  ⟨radialSampleValue s k b, (memℓp_gen_iff (p := 2) (by norm_num)).2 (by
    simpa only [Complex.normSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two] using
      radial_sample_value_summable s k b hs hk mesh)⟩

/-- The squared matter norm outside a resolved radius falls
exponentially, uniformly in the lattice sampling strength. -/
theorem radial_sample_tail (s k b L : ℝ) (hs : 0 < s) (hk : 0 < k) (mesh : k * s ≤ 1) :
    (∑' i : CubicSite, if L ≤ s * latticeRadius i then
      Complex.normSq (radialSampleValue s k b i) else 0) ≤
      (9984 * Real.exp (1 / 2) * (radialEnvelope k b) ^ 2 / k ^ 3) * Real.exp (-k * L / 2) := by
  let A := s ^ 3 * (radialEnvelope k b) ^ 2 * Real.exp (-k * L / 2)
  have hhalf : k * s / 2 ≤ 1 := by linarith
  obtain ⟨series, cap⟩ := radial_decay_sum (k * s / 2) (by positivity) hhalf
  have each (i : CubicSite) :
      (if L ≤ s * latticeRadius i then Complex.normSq (radialSampleValue s k b i) else 0)
        ≤ A * radialDecay (k * s / 2) i := by
    have A0 : 0 ≤ A := by dsimp [A]; positivity
    by_cases hi : L ≤ s * latticeRadius i
    · rw [ite_eq_left hi]
      have e : radialDecay (k * s) i ≤ Real.exp (-k * L / 2) * radialDecay (k * s / 2) i := by
        unfold radialDecay
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith only [mul_le_mul_of_nonneg_left hi hk.le]
      have weighted := mul_le_mul_of_nonneg_left e
        (show 0 ≤ s ^ 3 * (radialEnvelope k b) ^ 2 by positivity)
      exact (radial_sample_value_sq_le s k b hs.le hk i).trans
        (by simpa only [A, mul_assoc] using weighted)
    · rw [ite_eq_right hi]
      exact mul_nonneg A0 (Real.exp_pos _).le
  have upper := series.mul_left A
  have summable := upper.of_nonneg_of_le (fun i => by
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl) each
  refine (summable.tsum_le_tsum each upper).trans ?_
  rw [series.tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left cap (by dsimp [A]; positivity)).trans_eq ?_
  dsimp [A]
  field_simp [hs.ne', hk.ne']
  ring

/-- Part of the radial trial on or beyond a specified resolved radius. -/
def exteriorRadialSample (s k b L : ℝ) (hs : 0 < s) (hk : 0 < k) (mesh : k * s ≤ 1) : L2 :=
  ⟨fun i => if L ≤ s * latticeRadius i then radialSampleValue s k b i else 0, by
    apply (memℓp_gen_iff (p := 2) (by norm_num)).2
    have all := radial_sample_value_summable s k b hs hk mesh
    have masked := all.of_nonneg_of_le
      (fun i => Complex.normSq_nonneg (if L ≤ s * latticeRadius i then radialSampleValue s k b i
        else 0))
      (fun i => by split <;> simp [Complex.normSq_nonneg])
    simpa only [Complex.normSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two] using masked⟩

theorem exterior_radial_sample_norm (s k b L : ℝ) (hs : 0 < s) (hk : 0 < k) (mesh : k * s ≤ 1) :
    ‖exteriorRadialSample s k b L hs hk mesh‖ ^ 2 ≤
      (9984 * Real.exp (1 / 2) * (radialEnvelope k b) ^ 2 / k ^ 3) * Real.exp (-k * L / 2) := by
  rw [← mass_eq]
  have h (i : CubicSite) :
      Complex.normSq (exteriorRadialSample s k b L hs hk mesh i) =
        if L ≤ s * latticeRadius i then Complex.normSq (radialSampleValue s k b i) else 0 := by
    change Complex.normSq (if L ≤ s * latticeRadius i then radialSampleValue s k b i else 0) = _
    split <;> simp
  simp only [h]
  exact radial_sample_tail s k b L hs hk mesh

theorem stencil_op_norm_bound (u : L2) : ‖stencilOp u‖ ≤ 48 * ‖u‖ := by
  have normShift (d : C19Neighbor) : ‖shift d u‖ = ‖u‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (shift_normSq d u)
  have piece (d : C19Neighbor) :
      ‖c19Weight d • (u - shift d u)‖ ≤ c19Weight d * (2 * ‖u‖) := by
    have w : 0 ≤ c19Weight d := by exact (LeanDirac.c19_weight_positive _).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg w]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) w
    rw [normShift]
    ring
  unfold stencilOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun d _ => piece d)).trans_eq ?_)
  rw [← Finset.sum_mul, show (∑ d : C19Neighbor, c19Weight d) = 24 by
    norm_num [Fin.sum_univ_succ, c19Weight, LeanDirac.c19Weight]]
  ring

/-- A spatial truncation cannot hide a kinetic contribution in the
outer tail. The full C19 operator acts on the removed tail with a
uniform operator norm, including bonds through its cut surface. -/
theorem exterior_radial_stencil_norm (s k b L : ℝ) (hs : 0 < s) (hk : 0 < k) (mesh : k * s ≤ 1) :
    ‖stencilOp (exteriorRadialSample s k b L hs hk mesh)‖ ^ 2 ≤
      48 ^ 2 * ((9984 * Real.exp (1 / 2) * (radialEnvelope k b) ^ 2 / k ^ 3) * Real.exp (-k * L /
        2)) := by
  have op := pow_le_pow_left₀ (norm_nonneg _) (stencil_op_norm_bound
    (exteriorRadialSample s k b L hs hk mesh)) 2
  rw [mul_pow] at op
  exact op.trans (mul_le_mul_of_nonneg_left
    (exterior_radial_sample_norm s k b L hs hk mesh) (by norm_num))

end
end Rydberg.Quiet
